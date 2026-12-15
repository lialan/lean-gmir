import GMIR.Region
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.EGraph
variable {w v k : Nat}

/-- Even a retained observer of the extension can keep its original choice. -/
theorem narrow (a : Value w) (fill : BitVec v) (hw : w < v) (hk : k ≤ w) :
    (resizeVal false (anyext a fill) : Value k) = resizeVal false a := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [anyext, resizeVal, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < w by omega, show i < v by omega]

theorem same (a : Value w) (fill : BitVec v) (hw : w < v) :
    (resizeVal false (anyext a fill) : Value w) = a := by
  rw [narrow a fill hw (Nat.le_refl w)]
  cases a <;> simp [resizeVal]

theorem definedFreeze (a fill : BitVec w) : freeze (.val a) fill = .val a := rfl

private theorem shiftAmount {n : Nat} (h : n < w) :
    (BitVec.ofNat w n).toNat = n := by
  exact Nat.mod_eq_of_lt (Nat.lt_trans h Nat.lt_two_pow_self)

theorem unsignedField (a : Value w) (l k : Nat) (hk : 0 < k) (bound : l + k ≤ w) :
    bitField false l k a =
      band (shift (· >>> ·) a (.val (BitVec.ofNat w l)))
        (.val ((BitVec.allOnes k).setWidth w)) := by
  have hl : l < w := by omega
  cases a with
  | poison => rfl
  | val x =>
    simp [bitField, band, strict, shift, shiftAmount hl, hl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, Bool.and_comm]

theorem signedField (a : Value w) (l k : Nat) (hk : 0 < k) (bound : l + k ≤ w) :
    bitField true l k a =
      shift BitVec.sshiftRight
        (shift (· <<< ·) a (.val (BitVec.ofNat w (w - l - k))))
        (.val (BitVec.ofNat w (w - k))) := by
  have left : w - l - k < w := by omega
  have right : w - k < w := by omega
  cases a with
  | poison => rfl
  | val x =>
    simp [bitField, shift, shiftAmount left, shiftAmount right, left, right]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
    by_cases h : i < k
    · simp [hi, Nat.not_le.mpr hi, h, show l + i < w by omega,
        show w - k + i < w by omega,
        show ¬w - k + i < w - l - k by omega,
        show w - k + i - (w - l - k) = l + i by omega]
    · simp [hi, Nat.not_le.mpr hi, h, show l + (k - 1) < w by omega,
        show ¬w - k + i < w by omega, BitVec.msb_eq_getLsbD_last,
        show w - 1 < w by omega, show k - 1 < k by omega, show ¬w - 1 < w - l - k by omega,
        show w - 1 - (w - l - k) = l + (k - 1) by omega]

-- Widening the truncation can expose an arbitrary choice. Dropping a
-- freeze on poison can introduce poison where every choice was defined.
example : (resizeVal false (anyext (.val 0#1) 2#3) : Value 2) ≠ resizeVal false (.val 0#1) := by decide
example : ¬ Refines (freeze .poison 0#1) .poison := by simp [Refines, freeze]

open Lean in
run_cmd do
  for (rule, name) in [
      ("trunc-of-anyext-narrow", ``narrow), ("trunc-of-anyext-same", ``same),
      ("freeze-of-defined", ``definedFreeze), ("ubfx-to-shift-mask", ``unsignedField),
      ("sbfx-to-shifts", ``signedField)] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println (toJson (rule, name.toString, axioms.map toString)).compress

end GMIR.EGraph
