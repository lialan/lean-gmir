import GMIR.Mono

/-!
Facts for an index that a program compares with constants.

A dynamic access to a vector is a chain of comparisons of the index with each
position. `integration/indexed.py` splits on these positions. The last case is an
index that is no position. These theorems say what is known there.
-/

namespace GMIR.Indexed

theorem poison_refines {w : Nat} (y : Value w) : Refines .poison y ↔ True := Iff.rfl

/-- A number that is none of the first `n` numbers is not less than `n`. -/
theorem not_less {w n : Nat} {v : BitVec w} (h : ∀ k, k < n → v ≠ BitVec.ofNat w k) :
    ¬ v.toNat < n := fun lt => h v.toNat lt (by simp)

theorem ult_false {w n : Nat} {v : BitVec w} (h : ∀ k, k < n → v ≠ BitVec.ofNat w k) :
    v.ult (BitVec.ofNat w n) = false := by
  have ge := not_less h
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  exact fun lt => ge (Nat.lt_of_lt_of_le lt (Nat.mod_le _ _))

/-- A masked index has only the values up to the mask. -/
theorem mask_absurd {w m : Nat} {v : BitVec w} (h : ∀ k, k < m + 1 → v &&& BitVec.ofNat w m ≠ BitVec.ofNat w k) :
    False := by
  refine not_less h ?_
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.lt_succ_of_le (Nat.le_trans Nat.and_le_right (Nat.mod_le _ _))

/-- A register has only the values of its width. -/
theorem width_absurd {w n : Nat} {v : BitVec w} (all : 2 ^ w ≤ n) (h : ∀ k, k < n → v ≠ BitVec.ofNat w k) : False :=
  not_less h (Nat.lt_of_lt_of_le v.isLt all)

end GMIR.Indexed
