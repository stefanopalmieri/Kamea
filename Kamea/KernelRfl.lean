import Lean.Elab.Tactic

/-!
# `kernel_rfl`: reflexivity checked by the kernel alone

Some files prove a run of an interpreter by one
symbolic reduction: a statement `iterE n s = t` with free variables,
true by computation. Written as the term `rfl`, such a proof is
checked twice. The elaborator first decides that the two sides are
definitionally equal, and then the kernel decides it again when the
theorem is added. The elaborator's check is the slow one, by a large
factor.

`kernel_rfl` closes a goal `a = b` with the term `Eq.refl b` after
asking the kernel's own definitional-equality checker
(`Lean.Kernel.isDefEq`) whether `a` and `b` agree. It does not ask
the elaborator. If the kernel says no, the tactic fails there. The
kernel then type-checks the finished declaration as it does every
declaration, so inside a theorem the comparison is made twice, both
times by the kernel. Nothing is assumed: a theorem proved this way
depends on no axiom the statement does not already need.

The tactic's own check is there so that the tactic is sound wherever
it runs. With the comparison left to the declaration alone, a false
equation was accepted in two situations: under
`set_option debug.skipKernelTC true`, which turns the declaration
check off, and in a term that is never added as a declaration
(`#check (by kernel_rfl : 1 = 2)`). Neither occurs in this
repository. Both now fail in the tactic.

## What it costs

Measured on one machine, six cores, 2026-12-17, each file compiled
alone with its imports already built (`lake env lean`):
`Meta4KitA.lean` in finite-magma-independence, 24 lemmas, 15 seconds with the declaration check
alone and 31 seconds with the tactic's check added. The same file
with the term `rfl` took 104 minutes in a build of the whole tree;
that figure was not measured alone.

## What is not here

No theorem. This file adds one tactic and nothing to the trusted
base: the elaborator was never part of it.
-/

namespace Kamea

open Lean Elab Tactic Meta in
/-- Close an equation `a = b` with `Eq.refl b` when the kernel's
    definitional-equality checker identifies `a` and `b` in the
    goal's local context. Fails if the goal is not an equation, if it
    contains a metavariable, or if the kernel does not identify the
    two sides. The elaborator's unifier is not consulted. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := t.consumeMData.eq?
    | throwError "kernel_rfl: the goal is not an equation{indentExpr t}"
  if t.hasExprMVar then
    throwError "kernel_rfl: the goal contains metavariables{indentExpr t}"
  let ok ← g.withContext do
    ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs)
  unless ok do
    throwError "kernel_rfl: the kernel does not identify the two sides of{indentExpr t}"
  g.assign (← mkEqRefl rhs)
  replaceMainGoal []

end Kamea
