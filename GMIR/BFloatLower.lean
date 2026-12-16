import GMIR.BFloat

namespace GMIR.BFloat

/-- The preferred NaN or a quieted payload from either extended operand.
    The sign is unconstrained. This premise is target-specific. -/
def payload (v : BitVec 16) (sign : BitVec 1) : BitVec 32 :=
  (sign ++ (v.setWidth 15)) ++ (0 : BitVec 16) ||| 0x00400000

theorem arithmetic (x y : BitVec 16) (z : BitVec 32)
    (h : FloatingFold.nan z → ∃ sign, z = payload 0x7fc0 sign ∨
        z = payload x sign ∨ z = payload y sign) :
    truncate z = round z := by
  apply skipNaN
  intro hn
  obtain ⟨s, h⟩ := h hn
  have low (v : BitVec 16) : (payload v s).toNat % 65536 = 0 ∧
      FloatingFold.quiet (payload v s) = payload v s := by
    have h₁ : (payload v s).setWidth 16 = 0 := by
      simp [payload, BitVec.setWidth_or]
      exact BitVec.setWidth_append_eq_right (a := s ++ v.setWidth 15) (b := 0#16)
    have h₂ : FloatingFold.quiet (payload v s) = payload v s := by
      change payload v s ||| 0x00400000 = payload v s
      simp [payload, BitVec.or_assoc]
    exact ⟨by simpa using congrArg BitVec.toNat h₁, h₂⟩
  rcases h with rfl|rfl|rfl <;> apply low

/-- A non-quiet NaN cannot be rounded without the guard. -/
theorem unguarded : truncate 0x7f800001 ≠ round 0x7f800001 := by decide

def sticky32 (x : BitVec 32) :=
  (x ||| ((x &&& 255) + 255)) &&& 0xffffff00

def wide (signed : Bool) (x : BitVec 32) : Bool :=
  if signed then decide (x + 0x1000000 > 0x1ffffff) else decide (x > 0xffffff)

def value (signed : Bool) (x : BitVec 32) : Int :=
  if signed then x.toInt else x.toNat

private theorem sticky32_eq (s : Bool) (x : BitVec 32) :
    value s (sticky32 x) = odd (value s x) := by
  have hx := x.isLt
  let a := x ||| ((x &&& 255) + 255)
  have ha : a.toNat = sticky x.toNat := by
    simp only [a, BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_and, sticky]
    change x.toNat ||| ((x.toNat &&& 2^8 - 1) + 255) % 2^32 =
      x.toNat ||| ((x.toNat &&& 2^8 - 1) + 255)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : x.toNat % 2^8 + 255 < 2^32)]
  have he : sticky32 x = (a >>> 8) <<< 8 := by
    change a &&& ~~~((BitVec.allOnes 8).setWidth 32) = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 8
    · simp [hi, h]
    · simp [hi, h, show 8 ≤ i by omega]
  have hr : (sticky32 x).toNat = (odd x.toNat).toNat := by
    rw [he, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ha, ← stickyBit]
    change sticky x.toNat / 256 * 256 % 2^32 = _
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  unfold odd at hr
  split at hr <;> cases s <;> simp only [value, Bool.false_eq_true, ite_false, ite_true,
    BitVec.toInt_eq_toNat_cond, odd] <;> omega

/-- At the source binade's bf16 spacing, bit 8 is sticky. The selected
    integer fits binary32 exactly, either directly or after scaling by 256. -/
theorem convert32 (s : Bool) (x : BitVec 32) (shift : Nat)
    (bounds : wide s x → 17 ≤ shift ∧ shift ≤ 24) :
    let v := value s (if wide s x then sticky32 x else x)
    (v.natAbs ≤ 2^24 ∨ (v % 256 = 0 ∧ v.natAbs / 256 < 2^24)) ∧
    nearest v (2^(shift-1)) = nearest (value s x) (2^(shift-1)) := by
  have hx := x.isLt
  dsimp only
  split
  · rename_i h
    rw [sticky32_eq, oddPreserves _ _ (bounds h).1 (bounds h).2]
    refine ⟨Or.inr ?_, rfl⟩
    have hv : -2^31 ≤ value s x ∧ value s x < 2^32 := by
      cases s <;> simp [value, BitVec.toInt_eq_toNat_cond] <;> omega
    generalize value s x = n at hv ⊢
    unfold odd
    split <;> omega
  · rename_i h
    refine ⟨Or.inl ?_, rfl⟩
    cases s
    · have hn : ¬ x > 0xffffff := by simpa only [wide, Bool.false_eq_true, ite_false, decide_eq_true_eq] using h
      rw [GT.gt, BitVec.lt_def] at hn
      change ¬ 16777215 < x.toNat at hn
      change x.toNat ≤ 2^24
      omega
    · have hn : ¬ (x + 0x1000000) > 0x1ffffff := by
        simpa only [wide, ite_true, decide_eq_true_eq] using h
      rw [GT.gt, BitVec.lt_def, BitVec.toNat_add] at hn
      change ¬ 33554431 < (x.toNat + 16777216) % 4294967296 at hn
      change x.toInt.natAbs ≤ 2^24
      rw [BitVec.toInt_eq_toNat_cond]
      omega

/-- Keep the high signed or unsigned quotient and set bit zero if any
    dropped bit was nonzero. The scale d is a positive power of two. -/
def jam (n d : Int) := n / (2*d) * 2 + if n % (2*d) = 0 then 0 else 1

theorem jamRound (n d h : Int) (hd : 0 < d) (hh : 0 < h) :
    nearest (jam n d) (2*h) = nearest n (2*h*d) := by
  let b := n / (2*d)
  let r := n % (2*d)
  let t := b % (2*h)
  let q := b / (2*h)
  let u : Int := if r = 0 then 0 else 1
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < 2*d := Int.emod_lt_of_pos _ (by omega)
  have ht : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have ht' : t < 2*h := Int.emod_lt_of_pos _ (by omega)
  have hu : 0 ≤ u ∧ u ≤ 1 := by unfold u; split <;> omega
  have he : t + 2*h*q = b := Int.emod_add_mul_ediv _ _
  have hn : r + 2*d*b = n := Int.emod_add_mul_ediv _ _
  have hj : jam n d = b*2 + u := rfl
  have hm := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ 2*h by omega) (Int.le_of_lt hd)
  have hp := Int.mul_pos hh hd
  have hz := Int.mul_nonneg ht (Int.le_of_lt hd)
  obtain ⟨a,c⟩ : jam n d / (2*(2*h)) = q ∧ jam n d % (2*(2*h)) = 2*t + u := by
    apply (Int.ediv_emod_unique (by omega)).mpr
    grind
  obtain ⟨e,f⟩ : n / (2*(2*h*d)) = q ∧ n % (2*(2*h*d)) = 2*t*d + r := by
    apply (Int.ediv_emod_unique (by grind)).mpr
    grind
  simp only [nearest, a,c,e,f]
  rcases Int.lt_trichotomy t h with lt|eq|gt
  · have := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ h by omega) (Int.le_of_lt hd)
    grind
  · unfold u
    grind
  · have := Int.mul_lt_mul_of_pos_left gt hd
    grind

/-- The normalized i64 path uses d = 2^dropped. The high word with
    sticky bit has value jam n d. Scaling by d is exact in binary32.
    The half spacing is measured in units of the normalized integer. -/
theorem convert64 (s : Bool) (n d : Int) (x : BitVec 32) (shift : Nat)
    (hd : 0 < d) (norm : value s x = jam n d)
    (bounds : 17 ≤ shift ∧ shift ≤ 24) :
    let v := value s (if wide s x then sticky32 x else x)
    (v.natAbs ≤ 2^24 ∨ (v % 256 = 0 ∧ v.natAbs / 256 < 2^24)) ∧
    nearest v (2^(shift-1)) = nearest n (2^(shift-1)*d) := by
  obtain ⟨hexact, heq⟩ := convert32 s x shift (fun _ => bounds)
  refine ⟨hexact, heq.trans ?_⟩
  rw [norm, show shift - 1 = (shift - 2) + 1 by omega, Int.pow_succ, Int.mul_comm _ 2]
  exact jamRound n d _ hd (Int.pow_pos (by decide))

/-- Integral values rounded to the eight significant bits of bf16. -/
def roundInteger (n : Int) : Int :=
  let e := n.natAbs.log2
  if e < 8 then n else nearest n (2^(e-8)) * 2^(e-7)

private theorem wideBounds (s : Bool) (x : BitVec 32) (hw : wide s x) :
    2^24 ≤ (value s x).natAbs ∧ (value s x).natAbs < 2^32 := by
  have ht := x.isLt
  cases s
  · have h : x > 0xffffff := by simpa only [wide, Bool.false_eq_true, ite_false, decide_eq_true_eq] using hw
    rw [GT.gt, BitVec.lt_def] at h
    change 16777215 < x.toNat at h
    simp only [value, Bool.false_eq_true, ite_false, Int.natAbs_natCast]
    omega
  · have h : x + 0x1000000 > 0x1ffffff := by simpa only [wide, ite_true, decide_eq_true_eq] using hw
    rw [GT.gt, BitVec.lt_def, BitVec.toNat_add] at h
    change 33554431 < (x.toNat + 16777216) % 4294967296 at h
    simp only [value, ite_true, BitVec.toInt_eq_toNat_cond]
    omega

private theorem oddExponent (n : Int) (k : Nat) (hk : 24 ≤ k) :
    (odd n).natAbs < 2^k ↔ n.natAbs < 2^k := by
  rw [show k = k-9+9 by omega, Nat.pow_add]
  generalize 2^(k-9) = p
  unfold odd
  split <;> omega

/-- Rounding to odd produces an exactly representable binary32 integer.
    Rounding that value to bf16 gives the direct result, including near
    powers of two where the spacing changes. -/
theorem roundToOdd32 (s : Bool) (x : BitVec 32) :
    let v := value s (if wide s x then sticky32 x else x)
    (v.natAbs ≤ 2^24 ∨ (v % 256 = 0 ∧ v.natAbs / 256 < 2^24)) ∧
    roundInteger v = roundInteger (value s x) := by
  let n := value s x
  let k := n.natAbs.log2
  have bounds (hw : wide s x) : 24 ≤ k ∧ k < 32 := by
    obtain ⟨lo, hi⟩ := wideBounds s x hw
    have hn : n.natAbs ≠ 0 := by unfold n; omega
    exact ⟨Nat.le_of_not_gt (fun h => Nat.not_le.mpr ((Nat.log2_lt hn).mp h) lo),
           (Nat.log2_lt hn).mpr hi⟩
  obtain ⟨a,b⟩ := convert32 s x (k-7) (fun hw => by have := bounds hw; omega)
  refine ⟨a, ?_⟩
  by_cases hw : wide s x
  · obtain ⟨lo,hi⟩ := bounds hw
    have hn : n.natAbs ≠ 0 := by have := (wideBounds s x hw).1; unfold n; omega
    have hl := Nat.log2_self_le hn
    have hu : n.natAbs < 2^(k+1) := Nat.lt_log2_self
    have h₁ : ¬(odd n).natAbs < 2^k := fun h => Nat.not_lt.mpr hl ((oddExponent n k lo).mp h)
    have h₂ := (oddExponent n (k+1) (by omega)).mpr hu
    have hz : (odd n).natAbs ≠ 0 := by have := Nat.two_pow_pos k; omega
    have he : (odd n).natAbs.log2 = k := by
      have := (Nat.log2_lt hz).mpr h₂
      have : ¬(odd n).natAbs.log2 < k := fun h => h₁ ((Nat.log2_lt hz).mp h)
      omega
    simp only [ite_eq_left hw, sticky32_eq, Nat.sub_sub] at b ⊢
    change roundInteger (odd n) = roundInteger n
    simp only [roundInteger, he, show n.natAbs.log2 = k from rfl,
      ite_eq_right (by omega : ¬ k < 8)]
    exact congrArg (· * 2^(k-7)) b
  · simp [hw]

def roundBits (x : BitVec 32) : BitVec 16 :=
  ((x + 0x7fff + ((x >>> 16) &&& 1)) >>> 16).setWidth 16

theorem arithmeticBits (x y : BitVec 16) (z : BitVec 32)
    (h : FloatingFold.nan z → ∃ sign, z = payload 0x7fc0 sign ∨
        z = payload x sign ∨ z = payload y sign) :
    truncate z = roundBits z := by
  rw [arithmetic x y z h]
  apply BitVec.eq_of_toNat_eq
  have lo : ((z >>> 16) &&& 1).toNat = z.toNat / 65536 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod (z.toNat / 65536) 1
  simp only [roundBits, round, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_add, lo, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show ((32767 : Nat) : BitVec 32).toNat = 32767 from rfl]
  omega

end GMIR.BFloat
