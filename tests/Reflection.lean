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

-- Check the pinned parsed certificate independently of kernel reduction.
open Std.Tactic.BVDecide Std.Sat
def steps : Array LRAT.IntAction := #[
  .addRup 19 #[-4] #[18, 15],
  .addRup 20 #[-9] #[18, 16],
  .addRup 21 #[-6] #[20, 11, 4, 5, 10],
  .addRup 22 #[-5] #[21, 20, 13],
  .addRup 23 #[3] #[21, 22, 7, 6],
  .addRup 24 #[2] #[23, 21, 9],
  .addEmpty 25 #[24, 23, 19, 3]]

run_cmd do
  let .ok parsed := LRAT.parseLRATProof reflected._cert_def_1_1.toUTF8
    | throwError "invalid LRAT"
  -- bv_decide? trims deletion records that bv_check keeps.
  let additions := parsed.filter fun a => !(a matches .del _)
  unless additions == steps do throwError "changed LRAT steps"
  let cnf := AIG.toCNF reflected._expr_def_1_1.bitblast.relabelNat
  unless LRAT.check parsed cnf && LRAT.check steps cnf do throwError "rejected valid steps"
  if LRAT.check steps.pop cnf then throwError "accepted missing contradiction"
