// VERIFIER FEATURE GUIDE
// Core A: analyze, cmd_to_ivlcmd, wp, substitute, div_asserts.
// Core B: Loop, collect_modified, wp(Havoc).
// Core C: VerificationCondition, analyze (SMT scopes), wp (split VCs).
// Ext 1: For, constant_int, unroll_for.
// Ext 2: Contract, Env, analyze, MethodCall, substitute.
// Ext 4: For (symbolic bounds / invariant encoding).
// Ext 7: Contract.variant, MethodCall, collect_calls, reaches.
// Ext 8: Loop (variant checks).
// Ext 10: Return, propagation of ensures through command encoding.
// Notation: F = requires, G = ensures, I = invariant, V = variant,
// C = body, [[C]] = IVL encoding, [] = nondeterministic choice.
// References: exam summary pp. 1-5, 6, 9-10; lectures Weeks 5-7.
// LIMITATION comments describe existing behavior, not implemented fixes.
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

// CORE C: One proof obligation per assertion, with its source span and
// message so a failing formula can be mapped back to the original program.
struct VerificationCondition {
    condition: Expr,
    span: Span,
    message: String,
}

use std::collections::{HashMap, HashSet};

// EXT 2 + EXT 7: Store method signatures independently of their bodies.
// Requires/ensures support modular calls; variant and callees support
// termination checks on recursive call-graph edges.
struct Contract {
    params: Vec<Name>,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
    ret_ty: Option<Type>,
    variant: Option<Expr>,
    callees: HashSet<String>,
}

// EXT 2 + EXT 7: Pass all contracts and the current caller into the encoder.
struct Env<'a> {
    contracts: &'a HashMap<String, Contract>,
    current: &'a str,
}

impl slang_ui::Hook for App {
    fn analyze(&self, cx: &slang_ui::Context, file: &slang::SourceFile) -> Result<()> {
        // get reference to z3 solver
        let mut solver = cx.solver()?;

        // EXT 2: Collect ALL contracts before checking any body. This permits
        // forward calls and mutual recursion without inlining method bodies.
        // EXT 7: Also collect outgoing call-graph edges and variant expressions.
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
                        },
                    },
                )
            })
            .collect();

        // iterate all methods
        // CORE A / EXT 2: Verify each method separately.
        // Slides: var x; var y; assume F; [[C]]; assert G.
        // Our encoding uses symbolic variables and SMT assumptions for F,
        // not explicit IVL declarations for parameters and result.
        for m in file.methods() {
            // convert all the preconditions into smt
            let pres: Vec<smtlib::Bool<'_>> = m
                .requires()
                .map(|pre| Ok(pre.smt(cx.smt_st())?.as_bool()?))
                .collect::<Result<_>>()?;

            // get method body, convert to IVL
            // EXT 2 LIMITATION: Abstract methods should have no body obligation.
            // This unwrap instead panics if an abstract method reaches this code.
            // EXT 7 LIMITATION: No initial variant snapshot v := V or entry check
            // assert v >= 0 is inserted here, unlike the slide encoding.
            let cmd = &m.body.clone().unwrap().cmd;
            let ensures: Vec<Expr> = m.ensures().cloned().collect();
            let env = Env { contracts: &sigs, current: &m.name.ident };
            // CORE A: [[C]]. EXT 10: Pass G into the encoder so early returns
            // can check postconditions at their actual return sites.
            let mut ivl = cmd_to_ivlcmd(cmd, &ensures, &env)?;
            // CORE A / EXT 2: assert G at normal method exit (one assert per ensures).
            for postcondition in m.ensures() {
                let assertion = IVLCmd::assert(postcondition, "Postcondition might not hold");

                ivl = ivl.seq(&assertion);
            }

            // compute verification condition
            // CORE A + C: Compute wp and individual assertion obligations.
            // Since G is already encoded as assertions, the final wp target is true.
            // Only the split VCs are checked by the solver, not the combined _pre.
            let (_pre, vcs) = wp(&ivl, &Expr::bool(true), true)?;

            // convert each verification condition into SMT
            // CORE C: Translate each split VC to SMT, preserving its diagnostic data.
            let mut obligations = Vec::new();

            for vc in vcs {
                let soblig = vc.condition.smt(cx.smt_st())?.as_bool()?;

                obligations.push((soblig, vc.span, vc.message));
            }

            // open a solver scope for this method
            // CORE A: assume F by asserting requires in the outer solver scope.
            // CORE C: Isolate each method and each assertion using solver scopes.
            solver.scope(|solver| {
                // assert all preconditions once per method
                for pre in pres {
                    solver.assert(pre)?;
                }

                // CORE C: For each VC H, check satisfiability of F && !H
                // (with any existing solver background theory). SAT means a counterexample
                // exists; UNSAT proves the obligation; UNKNOWN is reported as a warning.
                // Unlike the lecture example, no counterexample model is extracted here.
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
        // CORE A: assert def(e); x := e. Our def check covers division/modulo
        // in supported expression trees, rather than all expression forms/sites.
        CmdKind::Assignment { name, expr } => {
            let mut cmds = div_asserts(expr);
            cmds.push(IVLCmd::assign(name, expr));
            Ok(IVLCmd::seqs(&cmds))
        }
        // CORE A / B: var x:T := e becomes x := e; an uninitialized
        // declaration becomes havoc x. No separate IVL declaration is emitted.
        // LIMITATION: initialized declarations do not call div_asserts here.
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
        // Our match generalizes this to ordered guards: case i is enabled only
        // if its own guard holds and all earlier guards are false.
        CmdKind::Match { body } => {
            // Build the alternative IVL paths; wp later checks all choices.
            let mut branches = Vec::new();
            let mut earlier_failed: Option<Expr> = None;

            // CORE B: Determine the variables modified by any loop branch.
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

                let neg = not(&case.condition);
                earlier_failed = Some(match earlier_failed {
                    Some(prev) => infix(&prev, Op::And, &neg, Type::Bool),
                    None => neg,
                });
            }

            // CORE A: Add a no-op path when no guard holds, unless an unconditional
            // case already makes the match exhaustive.
            let has_unconditional_branch = body
                .cases
                .iter()
                .any(|case| matches!(&case.condition.kind, ExprKind::Bool(true)));

            if !has_unconditional_branch {
                let fallback = earlier_failed.unwrap_or(Expr::bool(true));
                branches.push(IVLCmd::assume(&fallback));
            }

            Ok(IVLCmd::nondets(&branches))
        }

        // EXT 10: Early return (own encoding; exam summary p. 10 has no rule).
        // return e -> result := e; assert G; assume false.
        // A void return omits the assignment. The false assumption cuts off
        // subsequent commands, but does not remove the return-site obligations.
        CmdKind::Return { expr } => {
            let mut cmds = Vec::new();

            if let Some(value) = expr {
                let name = Name {
                    span: cmd.span,
                    ident: "result".to_string(),
                };
                cmds.extend(div_asserts(value));
                cmds.push(IVLCmd::assign(&name, value));
            }

            // EXT 10: Check G before cutting off the path; otherwise early return
            // would bypass the normal postcondition assertions appended in analyze.
            for post in ensures {
                cmds.push(IVLCmd::assert(post, "Postcondition might not hold"));
            }

            // Nothing after a return is executed
            cmds.push(IVLCmd::assume(&Expr::bool(false)));
            Ok(IVLCmd::seqs(&cmds))
        }

        // CORE B + EXT 8: Invariant-based loop abstraction (exam pp. 3, 9).
        // Slides: assert I; havoc modified; assume I;
        //   (assume b; [[C]]; assert I; assume false) [] (assume !b).
        // Our encoding generalizes this to one branch per guarded loop case.
        // With a variant, each branch also checks non-negativity and decrease.
        CmdKind::Loop {
            invariants,
            variant,
            body,
        } => {
            let mut modified = Vec::new();
            let mut cmds = Vec::new();
            // CORE B: assert I in the initial state, before forgetting values.
            for inv in invariants {
                cmds.push(IVLCmd::assert(
                    inv,
                    "Loop invariant might not hold initially",
                ))
            }
            // CORE B: Determine the variables modified by any loop branch.
            for case in &body.cases {
                collect_modified(&case.cmd, &mut modified);
            }
            // CORE B: havoc modified variables; preserve facts about untouched ones.
            for (name, ty) in &modified {
                cmds.push(IVLCmd::havoc(name, ty));
            }
            // CORE B: assume I after havoc; this represents an arbitrary loop head.
            for inv in invariants {
                cmds.push(IVLCmd::assume(inv))
            }

            // Build the alternative IVL paths; wp later checks all choices.
            let mut branches = Vec::new();
            let mut none_hold: Option<Expr> = None;

            for (idx, case) in body.cases.iter().enumerate() {
                let guard = &case.condition;
                // CORE B: assume b_i; only verify this iteration when its guard holds.
                // Unlike Match, loop guards are not made mutually exclusive here.
                let mut b = vec![IVLCmd::assume(guard)];

                let mut old_v: Option<Expr> = None;

                // EXT 8: v := V; assert V >= 0 (equivalent to assert v >= 0
                // immediately after saving V). The snapshot is fresh for each branch.
                // The check is inside the enabled branch, not on the exit path.
                if let Some(expr) = variant {
                    let old = fresh_name("variant");
                    let old_expr = name_to_expr(&old, Type::Int);

                    b.push(IVLCmd::assign(&old, expr));
                    b.push(IVLCmd::assert(
                        &infix(expr, Op::Ge, &Expr::num(0), Type::Int),
                        "Loop variant might not be non-negative",
                    ));
                    old_v = Some(old_expr);
                }

                // CORE B / EXT 8: [[C]], one arbitrary enabled iteration.
                b.push(cmd_to_ivlcmd(&case.cmd, ensures, sigs)?);

                // CORE B: assert I after the iteration to prove invariant preservation.
                for inv in invariants {
                    b.push(IVLCmd::assert(
                        inv,
                        &format!("Loop invariant might not be preserved in case {}", idx + 1),
                    ));
                }

                // EXT 8: assert V < v, comparing the updated variant with its saved
                // pre-iteration value. Unlike slides, this follows assert I rather than
                // preceding it. Both obligations are checked separately by our split wp.
                // No variant means only partial correctness is checked here.
                if let (Some(expr), Some(old_expr)) = (variant, old_v) {
                    b.push(IVLCmd::assert(
                        &infix(expr, Op::Lt, &old_expr, Type::Int),
                        "Loop variant might not decrease",
                    ));
                    old_v = Some(old_expr);
                }

                // CORE B: End the invariant-check branch (intended assume false).
                // It must not be used to establish the postcondition after the loop.
                b.push(IVLCmd::unreachable());
                branches.push(IVLCmd::seqs(&b));

                let neg = not(guard);
                none_hold = Some(match none_hold {
                    Some(prev) => infix(&prev, Op::And, &neg, Type::Bool),
                    None => neg,
                });
            }
            // CORE B: Exit branch assumes !b1 && ... && !bn. Together with I,
            // this is the information available after the loop.
            branches.push(IVLCmd::assume(&none_hold.unwrap_or(Expr::bool(true))));
            cmds.push(IVLCmd::nondets(&branches));
            Ok(IVLCmd::seqs(&cmds))
        }
        // EXT 1 + EXT 4: Choose between finite unrolling and invariant-based
        // encoding. The exam summary gives no slide encoding for these features.
        // The explicit for-loop variant field is ignored by this implementation.
        CmdKind::For {
            name,
            range,
            invariants,
            variant: _,
            body,
        } => {
            let slang::ast::Range::FromTo(lower_bound, upper_bound) = range;

            // Bounded For-loops
            // EXT 1: If both bounds are compile-time integers and no invariants
            // are supplied, unroll [start, end). Otherwise use the Ext 4 encoding.
            if let (Some(start), Some(end)) = (constant_int(lower_bound), constant_int(upper_bound))
            {
                if invariants.is_empty() {
                    return unroll_for(name, start, end, &body.cmd, ensures, sigs);
                }
            }

            // Unbounded For-loops
            //
            //   lower := L; upper := U;
            //   assert I;
            //   havoc modified; havoc lower;
            //   assume I;
            //   (  assume lower < upper;
            //      i := lower; body; lower := lower + 1;
            //      assert I; unreachable
            //   [] assume !(lower < upper) )
            // EXT 4: Use fresh internal counter and upper bound, evaluated once.
            // This adapts Core B to a for-loop without unrolling symbolic ranges.
            let lower = fresh_name("lower");
            let upper = fresh_name("upper");

            let lower_expr = name_to_expr(&lower, Type::Int);
            let upper_expr = name_to_expr(&upper, Type::Int);

            let mut cmds = Vec::new();
            cmds.push(IVLCmd::assign(&lower, lower_bound));
            cmds.push(IVLCmd::assign(&upper, upper_bound));

            // EXT 4: Replace the source loop index i in I with the internal counter.
            let loop_invariants: Vec<Expr> = invariants
                .iter()
                .map(|inv| substitute(inv, name, &lower_expr))
                .collect();

            // EXT 4 / CORE B: Assert the invariant initially, before havoc.
            for inv in &loop_invariants {
                cmds.push(IVLCmd::assert(
                    inv,
                    "For-loop invariant might not hold initially",
                ));
            }

            // Havoc loop targets, and the counter
            let mut modified = Vec::new();
            collect_modified(&body.cmd, &mut modified);
            for (modified_name, ty) in &modified {
                cmds.push(IVLCmd::havoc(modified_name, ty));
            }
            // EXT 4: Havoc the internal counter as well as body-modified variables.
            // LIMITATION: No implicit counter-range invariant is added; only user
            // invariants constrain the arbitrary counter. This can lose precision.
            cmds.push(IVLCmd::havoc(&lower, &Type::Int));

            // EXT 4 / CORE B: Assume I after havoc to describe an arbitrary iteration.
            for inv in &loop_invariants {
                cmds.push(IVLCmd::assume(inv));
            }

            // One iteration: i := lower; body; lower := lower + 1
            // EXT 4: b = lower < upper; copy counter to source index, execute
            // body, increment counter, then check I at the next counter value.
            let guard = infix(&lower_expr, Op::Lt, &upper_expr, Type::Bool);
            let assign_i = IVLCmd::assign(name, &lower_expr);
            let encoded_body = cmd_to_ivlcmd(&body.cmd, ensures, sigs)?;

            let increment = infix(&lower_expr, Op::Add, &Expr::num(1), Type::Int);
            let increment_lower = IVLCmd::assign(&lower, &increment);

            let mut iteration_cmds = vec![
                IVLCmd::assume(&guard),
                assign_i,
                encoded_body,
                increment_lower,
            ];

            // EXT 4 / CORE B: Assert I after incrementing the internal counter.
            for inv in &loop_invariants {
                iteration_cmds.push(IVLCmd::assert(
                    inv,
                    "For-loop invariant might not be preserved",
                ));
            }
            // EXT 4 / CORE B: Cut off the iteration-check branch; only the
            // exit branch (lower >= upper) reaches the following commands.
            iteration_cmds.push(IVLCmd::unreachable());

            let iteration_branch = IVLCmd::seqs(&iteration_cmds);
            let exit_branch = IVLCmd::assume(&not(&guard));

            cmds.push(IVLCmd::nondets(&[iteration_branch, exit_branch]));

            Ok(IVLCmd::seqs(&cmds))
        }
        // EXT 2 + EXT 7: Modular method call encoding.
        // Slides: p := e; assert F[x:=p]; havoc z; assume G[x,y:=p,z].
        // Ours: assert F[x:=e]; optional termination checks; havoc ret;
        //       assume G[x,y:=e,ret]; z := ret.
        // We use direct argument substitution and a fresh return temporary.
        CmdKind::MethodCall { name, fun_name, args, .. } => {
            let Some(c) = sigs.contracts.get(&fun_name.ident) else {
                bail!("unknown method {}", fun_name.ident);
            };

            // simultaneous substitution of parameters by arguments
            // EXT 2: Simultaneous parameter substitution via fresh placeholders.
            // First x -> p, then p -> e. These are AST substitutions, not IVL
            // assignments p := e. The temporary return avoids changing argument
            // variables before the postcondition is assumed.
            let rename = |e: &Expr| {
                let fresh: Vec<Name> =
                    c.params.iter().map(|p| fresh_name(&p.ident)).collect();
                let step1 = c.params.iter().zip(&fresh).zip(args).fold(
                    e.clone(),
                    |acc, ((p, f), a)| substitute(&acc, p, &name_to_expr(f, a.ty.clone())),
                );
                fresh
                    .iter()
                    .zip(args)
                    .fold(step1, |acc, (f, a)| substitute(&acc, f, a))
            };

            let mut cmds = Vec::new();

            // preconditions: error must point at the CALL, not at the `requires` line
            // EXT 2: assert F[x:=e]. CORE C: attach the call-site span so
            // precondition failures point to the caller, not the declaration.
            for pre in &c.requires {
                let mut cond = rename(pre);
                cond.span = cmd.span;
                cmds.push(IVLCmd::assert(&cond, "Precondition might not hold"));
            }

            // Ext 7: variant must be >= 0 and strictly smaller for recursive calls
            // EXT 7: Check recursive edges only when both variants exist.
            // Slides: save initial v := V at method entry, assert v >= 0,
            // then assert Vcallee(e) < v before recursive calls.
            // Ours: assert Vcallee(e) >= 0; assert Vcallee(e) < Vcurrent.
            // LIMITATION: No saved initial caller value; comparison can be unsound
            // if variables in the caller variant change (read-only inputs avoid that
            // particular issue). Missing variants silently skip checks. Calls to
            // nonterminating methods/loops are not ruled out by this check alone.
            let cur = &sigs.contracts[sigs.current];
            if let (Some(cur_var), Some(callee_var)) = (&cur.variant, &c.variant) {
                if reaches(sigs.contracts, &fun_name.ident, sigs.current) {
                    // EXT 7: Instantiate the callee variant with actual call arguments.
                    let next = rename(callee_var);

                    // EXT 7: Check the callee variant is non-negative at the call site,
                    // rather than checking the current method variant at method entry.
                    let mut nonneg = infix(&next, Op::Ge, &Expr::num(0), Type::Bool);
                    nonneg.span = cmd.span;
                    cmds.push(IVLCmd::assert(
                        &nonneg,
                        "Method variant might not be non-negative",
                    ));

                    // EXT 7: Strict decrease across a recursive edge. The RHS is the
                    // current caller expression, not a saved entry snapshot.
                    let mut dec = infix(&next, Op::Lt, cur_var, Type::Bool);
                    dec.span = cmd.span;
                    cmds.push(IVLCmd::assert(&dec, "Method variant might not decrease"));
                }
            }

            // result: use the callee's real return type (Bool methods exist)
            // EXT 2: havoc ret, a fresh variable of the callee return type.
            // Unlike havoc z in slides, this preserves the old destination value
            // until the contract has been instantiated and assumed.
            let ret_ty = c.ret_ty.clone().unwrap_or(Type::Int);
            let ret = fresh_name("ret");
            let ret_expr = name_to_expr(&ret, ret_ty.clone());
            cmds.push(IVLCmd::havoc(&ret, &ret_ty));

            let result_name = Name {
                span: cmd.span,
                ident: "result".to_string(),
            };
            // EXT 2: assume G[x,y:=e,ret], using result as the formal output.
            for post in &c.ensures {
                cmds.push(IVLCmd::assume(&substitute(
                    &rename(post),
                    &result_name,
                    &ret_expr,
                )));
            }

            // EXT 2: z := ret, only when the call has an assignment target.
            if let Some(x) = name {
                cmds.push(IVLCmd::assign(x, &ret_expr));
            }

            Ok(IVLCmd::seqs(&cmds))
        }
        c => bail!("not yet implemented: cmd_to_ivlcmd {c:?}"),
    }
}

// CORE B / EXT 4: Syntactically collect modified variables for havoc.
// Traverse assignments, declarations, sequences and nested control flow.
// LIMITATION: MethodCall targets are not collected, so a call assigning
// a variable inside a loop can leave stale facts about that variable.
fn collect_modified(cmd: &Cmd, out: &mut Vec<(Name, Type)>) {
    match &cmd.kind {
        // CORE A: assert def(e); x := e. Our def check covers division/modulo
        // in supported expression trees, rather than all expression forms/sites.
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
            // CORE B: Determine the variables modified by any loop branch.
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

// EXT 7: Build outgoing call-graph edges by traversing the source AST.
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
            // CORE B: Determine the variables modified by any loop branch.
            for case in &body.cases {
                collect_calls(&case.cmd, out);
            }
        }
        CmdKind::For { body, .. } => collect_calls(&body.cmd, out),
        _ => {}
    }
}

// EXT 7: Graph reachability (DFS with a visited set). A call A -> B
// is recursive when B can reach A, including direct self-recursion.
// This extends the basic self-recursive example in the slides.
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

// EXT 1: Evaluate literal integer bounds and constant +, -, * trees.
// Checked arithmetic avoids Rust overflow; unsupported bounds use Ext 4.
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

fn infix(left: &Expr, op: Op, right: &Expr, ty: Type) -> Expr {
    let mut result = left.clone();

    result.kind = ExprKind::Infix(Box::new(left.clone()), op, Box::new(right.clone()));

    result.ty = ty;
    result
}

// CORE A / B / EXT 2 / 4 / 7: Implement G[x:=e] on expression ASTs.
// Handles identifiers, result, infix/prefix and quantifier bodies.
// LIMITATION: Bound-variable shadowing is checked, but binders are not
// alpha-renamed to prevent capture of free variables in the replacement.
// Other expression kinds are returned unchanged.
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

// EXT 1: for i in L..U -> (i:=L; [[C]]); ...; (i:=U-1; [[C]]).
// The upper bound is exclusive. No invariant is needed because all
// iterations are explicitly encoded. Empty ranges emit an empty sequence.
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

// CORE B: Helper for the theoretical wp[havoc x](G) = forall x:T. G.
// Not used by the current havoc implementation, which uses fresh symbols.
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

// CORE A: Partial well-definedness check def(e). Recursively inspect
// infix/prefix expressions and assert divisor != 0 for division/modulo.
// Called for assignments and return expressions only in this file.
// Slides require def(e) before every command containing an expression.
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

fn not(expr: &Expr) -> Expr {
    let mut result = expr.clone();
    result.kind = ExprKind::Prefix(PrefixOp::Not, Box::new(expr.clone()));
    result.ty = Type::Bool;
    result
}

// CORE B / EXT 2 / 4 / 8: Generate unique internal names for havoc,
// substitution placeholders, return values, bounds and variant snapshots.
fn fresh_ident(base: &str) -> String {
    let n = FRESH_COUNTER.fetch_add(1, Ordering::SeqCst);
    return format!("{base}_fresh_{n}");
}

fn fresh_name(base: &str) -> Name {
    Name {
        span: Span::default(),
        ident: fresh_ident(base),
    }
}

fn name_to_expr(name: &Name, ty: Type) -> Expr {
    let mut expr = Expr::bool(true);
    expr.kind = ExprKind::Ident(name.ident.clone());
    expr.ty = ty;
    expr
}

/// Compute the weakest precondition of IVL program
// CORE A + B + C: Backward predicate transformer. Returns both a
// combined wp and a list of assertion-specific verification conditions.
// The solver checks the latter; check_asserts=false is used when
// propagating an existing VC backwards through a preceding command.
fn wp(
    ivl: &IVLCmd,
    post: &Expr,
    check_asserts: bool,
) -> Result<(Expr, Vec<VerificationCondition>)> {
    match &ivl.kind {
        // wp[assert H](F) = H AND F
        IVLCmdKind::Assert { condition, message } => {
            // CORE C DIFFERENCE: Earlier assertions are ignored when propagating
            // later VCs. Slides suggest assert H; assume H to avoid masked errors.
            // Our code does not add that assumption, so it may report additional
            // failures on paths that would already have aborted at an earlier assert.
            if !check_asserts {
                return Ok((post.clone(), Vec::new()));
            }
            let pre = infix(condition, Op::And, post, Type::Bool);

            // CORE C: swp[assert H](S) = S union {H}; record this assertion
            // separately, with its original span and diagnostic message.
            let vc = VerificationCondition {
                condition: condition.clone(),
                span: condition.span,
                message: message.clone(),
            };

            Ok((pre, vec![vc]))
        }

        // wp[assume H](F) = H -> F
        IVLCmdKind::Assume { condition } => {
            // CORE A / C: assume H restricts paths: H => G. In particular,
            // assume false makes later obligations trivially true on this path.
            let pre = infix(condition, Op::Imp, post, Type::Bool);

            Ok((pre, Vec::new()))
        }
        // wp[C1;C2](G) = wp[C1](wp[C2](G))
        IVLCmdKind::Seq(first, second) => {
            let (middle, mut second_vcs) = wp(second, post, check_asserts)?;
            let (pre, mut first_vcs) = wp(first, &middle, check_asserts)?;

            if check_asserts {
                // CORE C: Transform each obligation from C2 backwards through C1
                // without generating duplicate obligations from C1. Earlier asserts
                // are ignored in this propagation, as described above.
                for vc in &mut second_vcs {
                    let (condition, _) = wp(first, &vc.condition, false)?;
                    vc.condition = condition;
                }
            }

            // CORE C: Combine the assertion obligations from both subcomputations.
            first_vcs.append(&mut second_vcs);
            Ok((pre, first_vcs))
        }

        // wp[x := a](G) = G[x := a]
        IVLCmdKind::Assignment { name, expr } => {
            let pre = substitute(post, name, expr);
            Ok((pre, Vec::new()))
        }

        // wp[havoc x](G) = Forall x. G
        IVLCmdKind::Havoc { name, ty } => {
            // CORE B: Instead of constructing an explicit forall, replace x with
            // a fresh unconstrained symbol. Checking validity via UNSAT of the
            // negated VC gives universal coverage of that symbol, provided it is fresh.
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
            // CORE C: Combine the assertion obligations from both subcomputations.
            first_vcs.append(&mut second_vcs);

            Ok((pre, first_vcs))
        }

        c => bail!("not yet implemented: wp of {:?}", c),
    }
}
