pub mod ivl;
mod ivl_ext;

use std::vec;

use ivl::{IVLCmd, IVLCmdKind};
use slang::ast::{Cmd, CmdKind, Expr, ExprKind, Name, Op, PrefixOp, Quantifier, Type, Var};
use slang_ui::prelude::{
    slang::{ast::Op::Imp, Span},
    smtlib::Bool,
    *,
};

use std::sync::atomic::{AtomicUsize, Ordering};

static FRESH_COUNTER: AtomicUsize = AtomicUsize::new(0);

pub struct App;

struct VerificationCondition {
    condition: Expr,
    span: Span,
    message: String,
}

use std::collections::{HashMap, HashSet};

struct Contract {
    params: Vec<Name>,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
    ret_ty: Option<Type>,
    variant: Option<Expr>,
    callees: HashSet<String>,
}

struct Env<'a> {
    contracts: &'a HashMap<String, Contract>,
    current: &'a str,
}

impl slang_ui::Hook for App {
    fn analyze(&self, cx: &slang_ui::Context, file: &slang::SourceFile) -> Result<()> {
        // get reference to z3 solver
        let mut solver = cx.solver()?;

        // Signature: a map between method name and its contract
        let sigs: HashMap<String, Contract> = file
            .methods()
            .into_iter()
            .map(|m| {
                (
                    m.name.ident.clone(),
                    Contract {
                        params: m.args.iter().map(|v| v.name.clone()).collect(),
                        requires: m.requires().cloned().collect(),
                        ensures: m.ensures().cloned().collect(),
                        ret_ty: m.return_ty.clone(),
                        variant: m.variant.clone(),
                        callees: {
                            let mut set = HashSet::new();
                            if let Some(b) = &m.body {
                                collect_calls(&b.cmd, &mut set);
                            }
                            set
                        }, //The methods called in the body
                    },
                )
            })
            .collect();

        // iterate all methods
        for m in file.methods() {
            // convert all the preconditions into smt
            let pres: Vec<smtlib::Bool<'_>> = m
                .requires()
                .map(|pre| Ok(pre.smt(cx.smt_st())?.as_bool()?))
                .collect::<Result<_>>()?;

            // get method body, convert to IVL
            let cmd = &m.body.clone().unwrap().cmd;
            let ensures: Vec<Expr> = m.ensures().cloned().collect();
            let env = Env { contracts: &sigs, current: &m.name.ident };
            let mut ivl = cmd_to_ivlcmd(cmd, &ensures, &env)?;
            // Core A: assert G
            for postcondition in m.ensures() {
                let assertion = IVLCmd::assert(postcondition, "Postcondition might not hold");

                ivl = ivl.seq(&assertion);
            }

            // compute verification condition
            // Core A: compute weakest precondition from our ivl
            let (_pre, vcs) = wp(&ivl, &Expr::bool(true), true)?;

            // convert each verification condition into SMT
            let mut obligations = Vec::new();

            for vc in vcs {
                let soblig = vc.condition.smt(cx.smt_st())?.as_bool()?;

                obligations.push((soblig, vc.span, vc.message));
            }


            // open a solver scope for this method
            // CORE A: assume F by asserting requires in the outer solver scope.
            solver.scope(|solver| {
                // assert all preconditions once per method
                for pre in pres {
                    solver.assert(pre)?; // Works as an assume F for methods
                                         // since it limits what cases our SMT considers
                }

                // CORE C: Check each verification condition separately.
                // VC: F |= wp[C](G), i.e. F && !wp[C](G) is unsat.
                for (soblig, span, msg) in obligations {
                    // open a solver scope for this obligation
                    solver.scope(|solver| {
                        // assert the negation of theobligation
                        solver.assert(!soblig)?;
                        // check sat of !obligation
                        match solver.check_sat()? {
                            smtlib::SatResult::Sat => {
                                cx.error(span, msg.to_string());
                            }
                            smtlib::SatResult::Unknown => {
                                cx.warning(span, format!("{msg}: unknown sat result"));
                            }
                            smtlib::SatResult::Unsat => (),
                        }

                        Ok(())
                    })?;
                }

                Ok(())
            })?;
        }

        Ok(())
    }
}

/// Encode a Cmd into IVL
fn cmd_to_ivlcmd(cmd: &Cmd, ensures: &[Expr], sigs: &Env) -> Result<IVLCmd> {
    match &cmd.kind {
        CmdKind::Assert { condition, message } => Ok(IVLCmd::assert(condition, message)),
        CmdKind::Assume { condition } => Ok(IVLCmd::assume(condition)),
        // CORE A: [[C1; C2]] = [[C1]]; [[C2]].
        CmdKind::Seq(first, second) => {
            let first_ivl = cmd_to_ivlcmd(first, ensures, sigs)?;
            let second_ivl = cmd_to_ivlcmd(second, ensures, sigs)?;

            Ok(IVLCmd::seq(&first_ivl, &second_ivl))
        }
        // CORE A: assert def(e); x := e.
        CmdKind::Assignment { name, expr } => {
            let mut cmds = div_asserts(expr); // Checks division and modulo by zero (well-defined)
            cmds.push(IVLCmd::assign(name, expr));
            Ok(IVLCmd::seqs(&cmds))
        }
        // CORE A / Core B: var x:T := e becomes x := e; an uninitialized declaration becomes havoc x.
        CmdKind::VarDefinition {
            name,
            ty,
            ty_span,
            expr,
        } => match expr {
            Some(value) => Ok(IVLCmd::assign(name, value)),

            None => Ok(IVLCmd::havoc(name, ty)),
        },

        // CORE A: Encode conditional control flow using nondeterministic choice.
        // Slides: (assume b; [[C1]]) [] (assume !b; [[C2]]).
        CmdKind::Match { body } => {
            let mut branches = Vec::new();
            let mut earlier_failed: Option<Expr> = None;

            // CORE A: Construct a branch for each guarded case.
            // Each guard must hold, and all previous guards must be false.
            for case in &body.cases {
                let guard = match &earlier_failed {
                    Some(prev) => infix(&case.condition, Op::And, prev, Type::Bool),
                    None => case.condition.clone(),
                };

                let branch = IVLCmd::seq(
                    &IVLCmd::assume(&guard),
                    &cmd_to_ivlcmd(&case.cmd, ensures, sigs)?,
                );
                branches.push(branch);

                // Accumulates the negation of all encountered guards,
                // ensuring that subsequent branches are mutually exclusive.
                let neg = not(&case.condition);
                earlier_failed = Some(match earlier_failed {
                    Some(prev) => infix(&prev, Op::And, &neg, Type::Bool),
                    None => neg,
                });
            }

            // Add a no-op (skip) branch if no guard holds,
            let has_unconditional_branch = body
                .cases
                .iter()
                .any(|case| matches!(&case.condition.kind, ExprKind::Bool(true)));

            if !has_unconditional_branch {
                let fallback = earlier_failed.unwrap_or(Expr::bool(true));
                branches.push(IVLCmd::assume(&fallback));
            }

            // [ ] : Combine all branches using nondeterministic choice.
            // The guards enforce ordered execution.
            Ok(IVLCmd::nondets(&branches))
        }

        // Extension 10: Early return 
        // return e -> assert def(e); result := e; assert G; assume false.
        CmdKind::Return { expr } => {
            let mut cmds = Vec::new();

            if let Some(value) = expr {
                let name = Name {
                    span: cmd.span,
                    ident: "result".to_string(),
                };
                cmds.extend(div_asserts(value)); // assert def(e) : well-defined
                cmds.push(IVLCmd::assign(&name, value)); // result := e
            }

            // assert G
            for post in ensures {
                cmds.push(IVLCmd::assert(post, "Postcondition might not hold"));
            }

            // assume false
            // Nothing after a return since Subsequent commands are unreachable on this path.
            cmds.push(IVLCmd::assume(&Expr::bool(false)));
            Ok(IVLCmd::seqs(&cmds))
        }

        // Core B: partial correctness of loops. Extension 8: total correctness of loops
        CmdKind::Loop {
            invariants,
            variant,
            body,
        } => {
            let mut modified = Vec::new();
            let mut cmds = Vec::new();

            // assert I : Check that the invariant holds before entering the loop.
            for inv in invariants {
                cmds.push(IVLCmd::assert(
                    inv,
                    "Loop invariant might not hold initially",
                ))
            }

            // havoc all modified x
            // Forget the values of modified variables while preserving information about unmodified variables (framing).
            for case in &body.cases {
                collect_modified(&case.cmd, &mut modified);
            }
            for (name, ty) in &modified {
                cmds.push(IVLCmd::havoc(name, ty));
            }

            // assume I
            for inv in invariants {
                cmds.push(IVLCmd::assume(inv))
            }

            let mut branches = Vec::new();
            let mut none_hold: Option<Expr> = None;

            // Iteration branches: Verify one arbitrary iteration for each possible guarded case.
            for (idx, case) in body.cases.iter().enumerate() {
                let guard = &case.condition;
                let mut b = vec![IVLCmd::assume(guard)]; // assume b

                let mut old_v: Option<Expr> = None;

                if let Some(expr) = variant {
                    let old = fresh_name("variant");
                    let old_expr = name_to_expr(&old, Type::Int);

                    b.push(IVLCmd::assign(&old, expr)); // v := V

                    // assert V >= 0
                    b.push(IVLCmd::assert(
                        &infix(expr, Op::Ge, &Expr::num(0), Type::Int),
                        "Loop variant might not be non-negative",
                    ));
                    old_v = Some(old_expr);
                }

                // [[C]]
                b.push(cmd_to_ivlcmd(&case.cmd, ensures, sigs)?);

                // assert I
                for inv in invariants {
                    b.push(IVLCmd::assert(
                        inv,
                        &format!("Loop invariant might not be preserved in case {}", idx + 1),
                    ));
                }

                // assert V < v: Check that the variant strictly decreases.
                // Only performed if a variant and its saved value exist.
                if let (Some(expr), Some(old_expr)) = (variant, old_v) {
                    b.push(IVLCmd::assert(
                        &infix(expr, Op::Lt, &old_expr, Type::Int),
                        "Loop variant might not decrease",
                    ));
                    old_v = Some(old_expr);
                }
                
                b.push(IVLCmd::unreachable()); // unreachable : assume false
                branches.push(IVLCmd::seqs(&b));

                // Accumulate the negation of all loop guards.
                let neg = not(guard);
                none_hold = Some(match none_hold {
                    Some(prev) => infix(&prev, Op::And, &neg, Type::Bool),
                    None => neg,
                });
            }
            // assume !b
            // Exit branch: assume !b1 && !b2 && ... && !bn.
            branches.push(IVLCmd::assume(&none_hold.unwrap_or(Expr::bool(true))));
            cmds.push(IVLCmd::nondets(&branches));
            Ok(IVLCmd::seqs(&cmds))
        }

        // Extension 1: bounded for-loops. Extension 4: unbounded for-loops
        CmdKind::For {
            name,
            range,
            invariants,
            variant: _,
            body,
        } => {
            let slang::ast::Range::FromTo(lower_bound, upper_bound) = range;

            // Extension 1: Bounded for-loops. (Unroll_for)
            // If both bounds are statically known and no invariants
            if let (Some(start), Some(end)) = (constant_int(lower_bound), constant_int(upper_bound))
            {
                if invariants.is_empty() {
                    return unroll_for(name, start, end, &body.cmd, ensures, sigs);
                }
            }

            // Extension 4: Invariant-based for-loop encoding.
            // lower := L; u := U;
            // assert I[i := l];
            // havoc modified; havoc lower;
            // assume I[i := l];
            // {
            //     assume lower < upper;
            //     i := lower;
            //     [[C]];
            //     lower := l + 1;
            //     assert I[i := l];
            //     assume false (unreachable)
            // }
            // []
            // { assume !(lower < upper) }
            let lower = fresh_name("lower");
            let upper = fresh_name("upper");

            let lower_expr = name_to_expr(&lower, Type::Int);
            let upper_expr = name_to_expr(&upper, Type::Int);

            let mut cmds = Vec::new();
            cmds.push(IVLCmd::assign(&lower, lower_bound)); // l := L
            cmds.push(IVLCmd::assign(&upper, upper_bound)); // u := U

            // Extension 4: Only use invariants explicitly provided by the programmer.
            // I[i := l]: Substitute the loop variable i with the internal loop counter l in all invariants.
            let loop_invariants: Vec<Expr> = invariants
                .iter()
                .map(|inv| substitute(inv, name, &lower_expr))
                .collect();

            // assert I[i := l]
            for inv in &loop_invariants {
                cmds.push(IVLCmd::assert(
                    inv,
                    "For-loop invariant might not hold initially",
                ));
            }
            // havoc all modifeid x; havoc l : Havoc loop targets, and the counter
            let mut modified = Vec::new();
            collect_modified(&body.cmd, &mut modified);
            for (modified_name, ty) in &modified {
                cmds.push(IVLCmd::havoc(modified_name, ty));
            }
            cmds.push(IVLCmd::havoc(&lower, &Type::Int));

            // assume I[i:=l]
            for inv in &loop_invariants {
                cmds.push(IVLCmd::assume(inv));
            }

            // Per iteration: i := lower; body; lower := lower + 1
            let guard = infix(&lower_expr, Op::Lt, &upper_expr, Type::Bool); 
            let assign_i = IVLCmd::assign(name, &lower_expr); // i := l
            let encoded_body = cmd_to_ivlcmd(&body.cmd, ensures, sigs)?; // [[C]]

            let increment = infix(&lower_expr, Op::Add, &Expr::num(1), Type::Int);
            let increment_lower = IVLCmd::assign(&lower, &increment); // l := l + 1

            
            let mut iteration_cmds = vec![
                IVLCmd::assume(&guard), // assume l < u
                assign_i,               // i := l
                encoded_body,           // [[C]]
                increment_lower,        // l := l + 1
            ];

            // assert I[i:=l]
            for inv in &loop_invariants {
                iteration_cmds.push(IVLCmd::assert(
                    inv,
                    "For-loop invariant might not be preserved",
                ));
            }

            iteration_cmds.push(IVLCmd::unreachable()); // unreachable : assume false

            let iteration_branch = IVLCmd::seqs(&iteration_cmds);
            let exit_branch = IVLCmd::assume(&not(&guard)); // Exit branch: assume !(l < u), equivalent to l >= u.

            cmds.push(IVLCmd::nondets(&[iteration_branch, exit_branch]));

            Ok(IVLCmd::seqs(&cmds))
        }

        // Extension 2: mutually recursive methods. Extension 7: total correctness for methods
        // assert F[x:=e]; optional termination checks; havoc ret; assume G[x,y:=e,ret]; z := ret.
        // We use direct argument substitution and a fresh return temporary.
        CmdKind::MethodCall { name, fun_name, args, .. } => {
            let Some(c) = sigs.contracts.get(&fun_name.ident) else {
                bail!("unknown method {}", fun_name.ident);
            };

            // simultaneous substitution of parameters by arguments ( F[x:=e] )
            let rename = |e: &Expr| {
                // Generate fresh names
                let fresh: Vec<Name> =
                    c.params.iter().map(|p| fresh_name(&p.ident)).collect();

                // Replace parameters with fresh names
                let step1 = c.params.iter().zip(&fresh).zip(args).fold(
                    e.clone(),
                    |acc, ((p, f), a)| substitute(&acc, p, &name_to_expr(f, a.ty.clone())),
                );
                // Replace fresh names with arguments
                fresh
                    .iter()
                    .zip(args)
                    .fold(step1, |acc, (f, a)| substitute(&acc, f, a))
            };

            let mut cmds = Vec::new();

            // assert F[x:=e]
            for pre in &c.requires {
                let mut cond = rename(pre);
                cond.span = cmd.span;
                cmds.push(IVLCmd::assert(&cond, "Precondition might not hold")); 
            }

            // Extension 7: variant must be >= 0 and strictly smaller for recursive calls
            let cur = &sigs.contracts[sigs.current];
            if let (Some(cur_var), Some(callee_var)) = (&cur.variant, &c.variant) {
                // Check whether the callee can reach the current method
                if reaches(sigs.contracts, &fun_name.ident, sigs.current) {
                    let next = rename(callee_var);

                    let mut nonneg = infix(&next, Op::Ge, &Expr::num(0), Type::Bool);
                    nonneg.span = cmd.span;

                    // assert V_callee[x:=e] >= 0
                    cmds.push(IVLCmd::assert(
                        &nonneg,
                        "Method variant might not be non-negative",
                    ));

                    let mut dec = infix(&next, Op::Lt, cur_var, Type::Bool);
                    dec.span = cmd.span;

                    // assert V_callee[x:=e] < V_current
                    cmds.push(IVLCmd::assert(&dec, "Method variant might not decrease")); 
                }
            }

            // result: use the callee's real return type 
            let ret_ty = c.ret_ty.clone().unwrap_or(Type::Int);
            let ret = fresh_name("ret");
            let ret_expr = name_to_expr(&ret, ret_ty.clone());
            cmds.push(IVLCmd::havoc(&ret, &ret_ty)); // havoc ret
            // This preserves the original argument values if z also occurs in the arguments.

            let result_name = Name {
                span: cmd.span,
                ident: "result".to_string(),
            };

            // assume G[x,y := e,ret]
            for post in &c.ensures {
                cmds.push(IVLCmd::assume(&substitute(
                    &rename(post),
                    &result_name,
                    &ret_expr,
                )));
            }

            // z := ret
            if let Some(x) = name {
                cmds.push(IVLCmd::assign(x, &ret_expr));
            }

            Ok(IVLCmd::seqs(&cmds))
        }
        c => bail!("not yet implemented: cmd_to_ivlcmd {c:?}"),
    }
}

// CORE B / Extension 4: Collect variables modified within a command.
fn collect_modified(cmd: &Cmd, out: &mut Vec<(Name, Type)>) {
    match &cmd.kind {
        CmdKind::Assignment { name, expr } => {
            if !out.iter().any(|(n, _)| n.ident == name.ident) {
                out.push((name.clone(), expr.ty.clone()));
            }
        }

        CmdKind::VarDefinition { name, ty, .. } => {
            if !out.iter().any(|(n, _)| n.ident == name.ident) {
                out.push((name.clone(), ty.clone()));
            }
        }

        CmdKind::Seq(a, b) => {
            collect_modified(a, out);
            collect_modified(b, out);
        }

        CmdKind::Match { body } | CmdKind::Loop { body, .. } => {
            for case in &body.cases {
                collect_modified(&case.cmd, out);
            }
        }

        CmdKind::For { name, body, .. } => {
            if !out.iter().any(|(n, _)| n.ident == name.ident) {
                out.push((name.clone(), Type::Int));
            }

            collect_modified(&body.cmd, out);
        }

        _ => {}
    }
}


// Extension 7: Collect all methods called within a method body.
fn collect_calls(cmd: &Cmd, out: &mut HashSet<String>) {
    match &cmd.kind {
        CmdKind::MethodCall { fun_name, .. } => {
            out.insert(fun_name.ident.clone());
        }
        CmdKind::Seq(a, b) => {
            collect_calls(a, out);
            collect_calls(b, out);
        }
        CmdKind::Match { body } | CmdKind::Loop { body, .. } => {
            for case in &body.cases {
                collect_calls(&case.cmd, out);
            }
        }
        CmdKind::For { body, .. } => collect_calls(&body.cmd, out),
        _ => {}
    }
}


// Extension 7: Check whether one method can reach another method
fn reaches(contracts: &HashMap<String, Contract>, from: &str, to: &str) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![from.to_string()];
    while let Some(m) = stack.pop() {
        if m == to {
            return true;
        }
        if !seen.insert(m.clone()) {
            continue;
        }
        if let Some(c) = contracts.get(&m) {
            stack.extend(c.callees.iter().cloned());
        }
    }
    false
}

// Extension 1: Attempt to statically evaluate an integer expression.
fn constant_int(expr: &Expr) -> Option<i64> {
    match &expr.kind {
        ExprKind::Num(value) => Some(*value),

        ExprKind::Infix(left, Op::Add, right) => {
            constant_int(left)?.checked_add(constant_int(right)?)
        }

        ExprKind::Infix(left, Op::Sub, right) => {
            constant_int(left)?.checked_sub(constant_int(right)?)
        }

        ExprKind::Infix(left, Op::Mul, right) => {
            constant_int(left)?.checked_mul(constant_int(right)?)
        }

        _ => None,
    }
}

// Construct a typed binary expression: (left op right).
fn infix(left: &Expr, op: Op, right: &Expr, ty: Type) -> Expr {
    let mut result = left.clone();

    result.kind = ExprKind::Infix(Box::new(left.clone()), op, Box::new(right.clone()));

    result.ty = ty;
    result
}

// Perform syntactic substitution: G[x := e].
fn substitute(post: &Expr, name: &Name, value: &Expr) -> Expr {
    match &post.kind {
        ExprKind::Result if name.ident == "result" => value.clone(),
        ExprKind::Ident(id) if id == &name.ident => value.clone(),

        ExprKind::Infix(left, op, right) => infix(
            &substitute(left, name, value),
            op.clone(),
            &substitute(right, name, value),
            post.ty.clone(),
        ),

        ExprKind::Prefix(op, inner) => {
            let mut result = post.clone();

            result.kind = ExprKind::Prefix(op.clone(), Box::new(substitute(inner, name, value)));

            result
        }
        ExprKind::Quantifier(quantifier, vars, inner) => {
            if vars.iter().any(|v| v.name.ident == name.ident) {
                return post.clone();
            }

            let mut result = post.clone();

            result.kind = ExprKind::Quantifier(
                quantifier.clone(),
                vars.clone(),
                Box::new(substitute(inner, name, value)),
            );

            result
        }

        _ => post.clone(),
    }
}

// Extension 1: Unroll a statically bounded for-loop into IVL commands.
fn unroll_for(
    name: &Name,
    start: i64,
    end: i64,
    body: &Cmd,
    ensures: &[Expr],
    sigs: &Env,
) -> Result<IVLCmd> {
    let mut cmds = Vec::new();

    for i in start..end {
        cmds.push(IVLCmd::assign(name, &Expr::num(i)));
        cmds.push(cmd_to_ivlcmd(body, ensures, sigs)?);
    }

    Ok(IVLCmd::seqs(&cmds))
}

// We achieve universal coverage implicitly through the SMT solver instead of explicitly constructing a universal quantifier
fn forall(name: &Name, ty: &Type, post: &Expr) -> Expr {
    let variable = Var {
        name: name.clone(),
        ty: ty.clone(),
        span: name.span,
    };

    let mut result = post.clone();

    result.kind = ExprKind::Quantifier(Quantifier::Forall, vec![variable], Box::new(post.clone()));

    result.ty = Type::Bool;
    result
}

// CORE A / Extension 10: Generate well-definedness assertions. (Ensures no devision and modulo by zero)
fn div_asserts(expr: &Expr) -> Vec<IVLCmd> {
    let mut out = Vec::new();
    match &expr.kind {
        ExprKind::Infix(left, op, right) => {
            out.extend(div_asserts(left));
            out.extend(div_asserts(right));

            match op {
                Op::Div | Op::Mod => {
                    let zero = Expr::num(0);
                    let nonzero = infix(right, Op::Ne, &zero, Type::Bool);
                    out.push(IVLCmd::assert(&nonzero, "Possible division or mod by zero"));
                }
                _ => {}
            }
        }
        ExprKind::Prefix(_, inner) => out.extend(div_asserts(inner)),
        _ => {}
    }
    return out;
}

// Construct the logical negation of an expression: !b.
fn not(expr: &Expr) -> Expr {
    let mut result = expr.clone();
    result.kind = ExprKind::Prefix(PrefixOp::Not, Box::new(expr.clone()));
    result.ty = Type::Bool;
    result
}

// Generate a fresh identifier using a global atomic counter.
fn fresh_ident(base: &str) -> String {
    let n = FRESH_COUNTER.fetch_add(1, Ordering::SeqCst);
    return format!("{base}_fresh_{n}");
}

// Construct a fresh AST Name with a generated identifier
fn fresh_name(base: &str) -> Name {
    Name {
        span: Span::default(),
        ident: fresh_ident(base),
    }
}

// Convert a Name into a typed identifier expression.
fn name_to_expr(name: &Name, ty: Type) -> Expr {
    let mut expr = Expr::bool(true);
    expr.kind = ExprKind::Ident(name.ident.clone());
    expr.ty = ty;
    expr
}

// Compute the weakest precondition of IVL program and collect individual verification conditions (VCs).
fn wp(
    ivl: &IVLCmd,
    post: &Expr,
    check_asserts: bool,
) -> Result<(Expr, Vec<VerificationCondition>)> {
    match &ivl.kind {
        // wp[assert H](F) = H AND F
        IVLCmdKind::Assert { condition, message } => {
            if !check_asserts {
                return Ok((post.clone(), Vec::new()));
            }
            let pre = infix(condition, Op::And, post, Type::Bool);

            // CORE C: Generate a separate VC for each assertion.
            let vc = VerificationCondition {
                condition: condition.clone(),
                span: condition.span,
                message: message.clone(),
            };

            Ok((pre, vec![vc]))
        }

        // wp[assume H](F) = H -> F
        IVLCmdKind::Assume { condition } => {
            let pre = infix(condition, Op::Imp, post, Type::Bool);

            Ok((pre, Vec::new()))
        }

        // wp[C1;C2](G) = wp[C1](wp[C2](G))
        IVLCmdKind::Seq(first, second) => {
            let (middle, mut second_vcs) = wp(second, post, check_asserts)?;
            let (pre, mut first_vcs) = wp(first, &middle, check_asserts)?;

            // CORE C: Propagate VCs from C2 backwards through C1,
            if check_asserts {
                for vc in &mut second_vcs {
                    let (condition, _) = wp(first, &vc.condition, false)?;
                    vc.condition = condition;
                }
            }

            first_vcs.append(&mut second_vcs);
            Ok((pre, first_vcs))
        }

        // wp[x := a](G) = G[x := a]
        IVLCmdKind::Assignment { name, expr } => {
            let pre = substitute(post, name, expr);
            Ok((pre, Vec::new()))
        }

        // slides: wp[havoc x](G) = Forall x. G
        // Ours: wp[havoc x](G = G[x := x_fresh]
        // Use a fresh unconstrained symbol instead of explicit quantification, since validity is checked through UNSAT.
        IVLCmdKind::Havoc { name, ty } => {
            let fresh = fresh_name(&name.ident);
            let fresh_expr = name_to_expr(&fresh, ty.clone());
            let pre = substitute(post, name, &fresh_expr);

            Ok((pre, Vec::new()))
        }

        // wp[C1 [] C2](G) = wp[C1](G) And wp[C2](G)
        IVLCmdKind::NonDet(first, second) => {
            let (first_pre, mut first_vcs) = wp(first, post, check_asserts)?;
            let (second_pre, mut second_vcs) = wp(second, post, check_asserts)?;

            let pre = infix(&first_pre, Op::And, &second_pre, Type::Bool);

            // CORE C: Collect VCs from both branches.
            first_vcs.append(&mut second_vcs);

            Ok((pre, first_vcs))
        }

        c => bail!("not yet implemented: wp of {:?}", c),
    }
}
