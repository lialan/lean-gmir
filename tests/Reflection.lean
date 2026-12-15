import Std.Tactic.BVDecide
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- Run via integration/reflection.sh. The replay process replaces only the tactic.
open Lean

theorem reflected (a b : BitVec 1) (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  bv_decide?

theorem direct (a b : BitVec 1) (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  revert a b
  decide +kernel

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← collectAxioms ``reflected).filter fun ax => !allowed.contains ax
  let #[ax] := extra | throwError "expected one reflection assumption, got {extra}"
  let type := (← getConstInfo ax).type
  unless type.isAppOf ``Eq && (type.getArg! 1).isAppOf ``Std.Tactic.BVDecide.Reflect.verifyBVExpr do
    throwError "unexpected assumption {type}"
  let strict ← collectAxioms ``direct
  unless strict.all allowed.contains do throwError "unexpected direct axioms {strict}"
  logInfo m!"rejected {ax} : {type}, direct proof axioms {strict}"
