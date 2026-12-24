import GMIR.FPArith
import RjArith.Float.Exact

/-! A check against the actual arithmetic package. No external import enters GMIR. -/
open RjArith.Float

namespace GMIR

theorem rootSteps (n i r : Nat) : Exact.isqrtAux n i r = isqrtFrom n i r := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    rw [Exact.isqrtAux, isqrtFrom]
    exact ih _

theorem arithmeticRoot (n : Nat) : Exact.isqrt n = isqrt n := by
  unfold Exact.isqrt
  rw [rootSteps]
  by_cases z : n = 0
  · subst n
    rfl
  · simp only [bitLen, z, ↓reduceIte]
    unfold isqrt
    by_cases h : (n.log2 + 1) / 2 = n.log2 / 2
    · rw [h]
    · have e : (n.log2 + 1) / 2 = n.log2 / 2 + 1 := by omega
      rw [e, isqrtFrom, Nat.zero_add]
      have high : n < 2 ^ (n.log2 / 2 + 1) * 2 ^ (n.log2 / 2 + 1) := by
        rw [← Nat.pow_add]
        exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
      rw [ite_eq_right (Nat.not_le.mpr high)]

#print axioms arithmeticRoot
end GMIR
