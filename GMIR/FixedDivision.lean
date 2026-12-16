import GMIR.Region

namespace GMIR.FixedDivision

/-- Signed floor correction in LegalizerHelper::buildFloorSDiv. -/
def adjust (q r b : Int) : Int :=
  if r ≠ 0 ∧ (r < 0 ↔ 0 ≤ b) then q - 1 else q

theorem floorAdjust (a b : Int) (hb : b ≠ 0) :
    adjust (a.tdiv b) (a.tmod b) b = a.fdiv b := by
  simp only [Int.fdiv_eq_tdiv, Int.dvd_iff_tmod_eq_zero]
  unfold adjust
  have h₁ : 0 ≤ a → 0 ≤ a.tmod b := Int.tmod_nonneg b
  have h₂ : a < 0 → a.tmod b ≤ 0 := by
    intro h
    have := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at this
    omega
  by_cases h : 0 < b
  · rw [Int.sign_eq_one_of_pos h]
    grind
  · rw [Int.sign_eq_neg_one_of_neg (by omega : b < 0)]
    grind

variable {w : Nat}

/-- The XOR sign test is equivalent to comparing the signs of the operands. -/
theorem xorSign (r b : BitVec w) :
    (r ^^^ b).toInt < 0 ↔ (r.toInt < 0 ↔ 0 ≤ b.toInt) := by
  have neg (x : BitVec w) : x.toInt < 0 ↔ x.msb = true := by simp [BitVec.msb_eq_toInt]
  simp only [← Int.not_lt, neg, BitVec.msb_xor]
  cases r.msb <;> cases b.msb <;> decide

/-- None excludes immediate UB. This target rounds toward negative infinity. -/
def finish (w : Nat) (s saturate : Bool) (q : Int) : Option (BitVec w) :=
  let v := BitVec.ofInt w q
  if saturate then some (sat w s q)
  else if (if s then v.toInt else (v.toNat : Int)) = q then some v else none

def integer (s : Bool) (x : BitVec w) := if s then x.toInt else (x.toNat : Int)

def spec (s saturate : Bool) (scale : Nat) (x y : BitVec w) : Option (BitVec w) :=
  let a := integer s x * 2^scale
  let b := integer s y
  if b = 0 then none else finish w s saturate (a.fdiv b)

/-- Apply the correction to exact intermediate integers. -/
theorem lower (s saturate : Bool) (scale : Nat) (x y : BitVec w) :
    let a := integer s x * 2^scale
    let b := integer s y
    spec s saturate scale x y =
      if b = 0 then none else finish w s saturate
        (if s then adjust (a.tdiv b) (a.tmod b) b else a.tdiv b) := by
  dsimp only [spec]
  split
  · rfl
  · rename_i h
    cases s
    · rw [Int.fdiv_eq_tdiv_of_nonneg (by exact Int.mul_nonneg (by simp [integer]) (Int.pow_nonneg (by decide))) (by simp [integer])]
      rfl
    · rw [floorAdjust _ _ h]
      rfl

end GMIR.FixedDivision
