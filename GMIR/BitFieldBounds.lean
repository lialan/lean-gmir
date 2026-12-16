import GMIR.Region

namespace GMIR

theorem fullBitField {w : Nat} (s : Bool) (x : Value w) :
    Refines (bitField s 0 w x) x := by
  cases x <;> simp [bitField, Refines]

theorem zeroMaskedField {w : Nat} (s : Bool) (x : Value w) (o n : Value 32)
    (h : ∀ v, n = .val v → v.toNat % w = 0) :
    Refines (maskedField s x o n) (.val 0) := by
  cases n with
  | poison => cases o <;> trivial
  | val v =>
    specialize h v rfl
    cases o <;> cases x <;> simp [maskedField, bitField, Refines]
    rw [h, Nat.zero_min]
    simp [BitVec.signExtend]
    intro _
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_one]

end GMIR
