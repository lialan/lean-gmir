import GMIR.Region

/-! Scalar folds for shifts. Each instruction checks its own amount before
    any adjacent scaling factors are combined. -/
namespace GMIR.ShiftFolds

variable {w v : Nat}

private theorem scaledClamp (lo hi z k : Int) (hl : lo ≤ 0) (hh : 0 ≤ hi) (hk : 1 ≤ k) :
    max lo (min (max lo (min z hi) * k) hi) = max lo (min (z * k) hi) := by
  by_cases a : z ≤ lo
  · have h := Int.mul_le_mul_of_nonpos_left (show z ≤ 0 by omega) hk
    have l := Int.mul_le_mul_of_nonpos_left hl hk
    rw [show max lo (min z hi) = lo by omega]
    omega
  by_cases b : hi ≤ z
  · have h := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ z by omega)
    have l := Int.mul_le_mul_of_nonneg_left hk hh
    rw [show max lo (min z hi) = hi by omega]
    omega
  rw [show max lo (min z hi) = z by omega]

/-- Reading the clamped bits again preserves the result of a further
    nondecreasing scaling, for both signed and unsigned interpretations. -/
theorem rescale (hw : 0 < w) (s : Bool) (z k : Int) (hk : 1 ≤ k) :
    sat w s ((if s then (sat w s z).toInt else ((sat w s z).toNat : Int)) * k) =
      sat w s (z * k) := by
  have pos : 0 < (2 : Int) ^ (w - 1) := Int.pow_pos (by decide)
  cases s
  · have top : (2 : Int)^w = 2 * 2^(w - 1) := by
      conv => lhs; rw [show w = w - 1 + 1 by omega, Int.pow_succ, Int.mul_comm]
    have topNat : ((2^w : Nat) : Int) = 2 * 2^(w - 1) := by simpa using top
    simp only [sat, Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega),
      scaledClamp _ _ _ _ (by omega) (by omega) hk]
  · simp only [sat, ite_true]
    rw [BitVec.toInt_ofInt_eq_self hw (by omega) (by omega),
      scaledClamp _ _ _ _ (by omega) (by omega) hk]

/-- Mathematical scaling may have a larger exponent than a single legal shift. -/
def scale (s : Bool) (n : Nat) : Value w → Value w
  | .poison => .poison
  | .val x => .val (sat w s ((if s then x.toInt else (x.toNat : Int)) * 2^n))

theorem step (s : Bool) (a : Value w) (b : BitVec v) :
    shift (fun x n => sat w s ((if s then x.toInt else (x.toNat : Int)) * 2^n)) a (.val b) =
      if b.toNat < w then scale s b.toNat a else .poison := by
  cases a <;> simp [shift, scale]

theorem chain (hw : 0 < w) (s : Bool) (a : Value w) (m n : Nat) :
    scale s n (scale s m a) = scale s (m + n) a := by
  have pos : 0 < (2 : Int)^n := Int.pow_pos (by decide)
  cases a with
  | poison => rfl
  | val x =>
    simp only [scale, rescale hw s _ _ (show 1 ≤ (2 : Int)^n by omega), Int.pow_add, Int.mul_assoc]

/-- At the sign bit every nonzero signed value reaches an endpoint. -/
theorem signedCap (a : Value w) (n : Nat) (h : w - 1 < n) :
    scale true n a = scale true (w - 1) a := by
  cases a with
  | poison => rfl
  | val x =>
    have pos : 0 < (2 : Int) ^ (w - 1) := Int.pow_pos (by decide)
    have big : (2 : Int) ^ (w - 1) ≤ 2^n := by
      exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt h)
    simp only [scale, sat, ite_true]
    congr 2
    rcases Int.lt_trichotomy x.toInt 0 with neg | zero | nz
    · have := Int.mul_le_mul_of_nonneg_right (show x.toInt ≤ -1 by omega) (show (0 : Int) ≤ 2^n by omega)
      have := Int.mul_le_mul_of_nonneg_right (show x.toInt ≤ -1 by omega) (Int.le_of_lt pos)
      omega
    · simp [zero]
    · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x.toInt by omega) (show (0 : Int) ≤ 2^n by omega)
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x.toInt by omega) (Int.le_of_lt pos)
      omega

/-- Unsigned saturation reaches the maximum whenever the input exceeds the range. -/
theorem unsignedMax (x : Int) (hw : 0 < w) (h : 2^w - 1 ≤ x) :
    sat w false x = BitVec.allOnes w := by
  have top : (2 : Int)^w = 2 * 2^(w - 1) := by
    conv => lhs; rw [show w = w - 1 + 1 by omega, Int.pow_succ, Int.mul_comm]
  have pos : 0 < (2 : Int)^w := Int.pow_pos (by decide)
  have topNat : ((2^w : Nat) : Int) = 2^w := by simp
  apply BitVec.eq_of_toNat_eq
  simp only [sat, Bool.false_eq_true, ite_false, BitVec.toNat_ofInt, BitVec.toNat_allOnes]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The mask alone can force saturation, independently of the other operand. -/
theorem unsignedOr (x m : Nat) (k : Int) (hw : 0 < w) (hk : 0 ≤ k)
    (h : 2^w - 1 ≤ (m : Int) * k) :
    sat w false ((↑(x ||| m) : Int) * k) = BitVec.allOnes w := by
  apply unsignedMax _ hw
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr Nat.right_le_or) hk)

theorem selfFunnel (left : Bool) (x : Value w) (n : Value v) :
    funnel left x x n = rotate left x n := by
  cases x <;> cases n <;> cases left <;>
    simp [funnel, rotate, BitVec.rotateLeft_def, BitVec.rotateRight_def, BitVec.or_comm]

end GMIR.ShiftFolds
