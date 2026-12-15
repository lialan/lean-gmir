import GMIR.Flagged
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.AArch64

def zextNNeg : Value 32 → Value 64
  | .poison => .poison
  | .val x => if x.msb then .poison else resizeVal false (.val x)

/-- The bstr_i rewrite keeps the same PHI read. It removes the private
    zero extension and drops both poison-generating flags. -/
theorem shiftAmount (x : Value 64) (n : Value 32) :
    Refines (shlNUW x (zextNNeg n)) (shift (· <<< ·) x n) := by
  cases n with
  | poison => cases x <;> trivial
  | val y =>
    simp only [zextNNeg]
    split
    · cases x <;> trivial
    · have eq : shift (· <<< ·) x (resizeVal false (.val y) : Value 64) =
          shift (· <<< ·) x (.val y) := by
        cases x <;> simp [shift, resizeVal, BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide)]
      rw [← eq]
      exact dropNUW _ _

open Lean in
run_cmd do
  for ax in ← collectAxioms ``shiftAmount do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "untrusted axiom {ax}"

end GMIR.AArch64
