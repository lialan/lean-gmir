import Std.Tactic.BVDecide
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- These declarations are negative controls. Never import this file into GMIR.
namespace TrustProbe
open Lean

theorem nativeMask (x y : BitVec 32) (h : y &&& 0xffffffff = 0) : x ^^^ y = x := by
  bv_decide

axiom unchecked : False
theorem viaUnchecked : False := unchecked

run_cmd do
  for name in [``nativeMask, ``viaUnchecked, ``sorryAx] do
    let axioms ← collectAxioms name
    unless axioms.any fun ax => ![``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "expected an untrusted dependency in {name}"
    logInfo m!"rejected {name} {axioms}"

end TrustProbe
