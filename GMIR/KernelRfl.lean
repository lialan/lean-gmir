import Lean

/-! `kernel_rfl` closes `a = b` with `Eq.refl a` and leaves the comparison to
the kernel. The kernel must compare the two sides of a claim in all cases, also
after `rfl`. The elaborator compares them first with a recursion limit and a
cache of its own, which is the larger part of the time for a wide vector. A
false equation gives an error when the theorem is added. -/

namespace GMIR
open Lean Meta Elab Tactic

elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let type ← whnfR (← instantiateMVars (← goal.getType))
  let some (_, a, _) := type.eq? | throwError "kernel_rfl needs an equation"
  if type.hasExprMVar then throwError "kernel_rfl needs a closed equation"
  goal.assign (mkExpectedPropHint (← mkEqRefl a) type)
  replaceMainGoal []

/-- `kernel_rfl` with an answer at once. The kernel compares the two sides here, so a false equation fails in this step and
`first` can select the next form. The kernel compares them again when the theorem is added. -/
elab "kernel_rfl_or_fail" : tactic => do
  let goal ← getMainGoal
  let type ← whnfR (← instantiateMVars (← goal.getType))
  let some (_, a, b) := type.eq? | throwError "kernel_rfl_or_fail needs an equation"
  if type.hasExprMVar || type.hasFVar then throwError "kernel_rfl_or_fail needs a closed equation"
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b) do throwError "the two sides are different"
  goal.assign (mkExpectedPropHint (← mkEqRefl a) type)
  replaceMainGoal []

end GMIR
