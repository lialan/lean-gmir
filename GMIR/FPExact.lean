import GMIR.FPSemantics

/-!
Exact conversions with the shared primitives (Phase 2.9, 29A04).

`FloatingFold.resize` selects a format by its width. The first theorems give the
named format for which its NaN test is correct. `resize_exact` says that it does
not round a value that the result format has. `half_widen` and `half_narrow` are
the case of the normal values of `f16` in `f32`.
-/

namespace GMIR
open RegionCore

theorem isNaN_class (f : FPFormat) (x : Nat) : f.isNaN x = decide (f.classBit x ≤ 2) := by
  simp only [FPFormat.isNaN, FPFormat.classBit]
  repeat' split
  all_goals simp_all

theorem nan_half (x : BitVec 16) : FloatingFold.nan x = FPFormat.half.isNaN x.toNat := by
  rw [FloatingFold.nan, classBit_half, isNaN_class]
theorem nan_single (x : BitVec 32) : FloatingFold.nan x = FPFormat.single.isNaN x.toNat := by
  rw [FloatingFold.nan, classBit_single, isNaN_class]
theorem nan_double (x : BitVec 64) : FloatingFold.nan x = FPFormat.double.isNaN x.toNat := by
  rw [FloatingFold.nan, classBit_double, isNaN_class]

/-- The magnitude `m * 2^j` with a significand `m` of the result format has no rounding. -/
theorem pack_exact {v m j b : Nat} (neg : Bool) (pos : 0 < b) (lo : FloatingFold.hidden v ≤ m)
    (hi : m < 2 * FloatingFold.hidden v) (fits : j * FloatingFold.hidden v + m < FloatingFold.infinity v) :
    (FloatingFold.pack v 1 neg (m * 2 ^ j * b) b).1 =
      FloatingFold.withSign neg (j * FloatingFold.hidden v + m) := by
  have q : m * 2 ^ j * b / b = m * 2 ^ j := Nat.mul_div_cancel _ pos
  have p : 0 < 2 ^ j := Nat.two_pow_pos j
  have ne : m * 2 ^ j ≠ 0 := by
    have : 0 < FloatingFold.hidden v := Nat.two_pow_pos _
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) p)
  have log : (m * 2 ^ j).log2 = FloatingFold.fraction v + j := by
    rw [Nat.log2_eq_iff ne]
    constructor
    · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ lo
    · have e : 2 ^ (FloatingFold.fraction v + j + 1) = 2 * FloatingFold.hidden v * 2 ^ j := by
        rw [FloatingFold.hidden, Nat.pow_succ, Nat.pow_add]; ac_rfl
      rw [e]; exact Nat.mul_lt_mul_of_pos_right hi p
  have d : b <<< j = 2 ^ j * b := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have dp : 0 < 2 ^ j * b := Nat.mul_pos p pos
  have div : m * 2 ^ j * b / (2 ^ j * b) = m := by rw [Nat.mul_assoc]; exact Nat.mul_div_cancel _ dp
  have mod : m * 2 ^ j * b % (2 ^ j * b) = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_left _ _
  have shift : FloatingFold.fraction v + j - FloatingFold.fraction v = j := by omega
  have no : ¬ j * FloatingFold.hidden v + m ≥ FloatingFold.infinity v := by omega
  simp only [FloatingFold.pack, q, log, shift, d, FloatingFold.roundQuotient, div, mod, bne_self_eq_false,
    Bool.false_and, Bool.false_eq_true, ite_false, ite_eq_right no]

theorem resize_exact {w v m j : Nat} {x : BitVec w} (n : FloatingFold.nan x = false)
    (i : FloatingFold.inf x = false) (lo : FloatingFold.hidden v ≤ m) (hi : m < 2 * FloatingFold.hidden v)
    (fits : j * FloatingFold.hidden v + m < FloatingFold.infinity v)
    (e : FloatingFold.units x * FloatingFold.scale v = m * 2 ^ j * FloatingFold.scale w) :
    FloatingFold.resize v x = FloatingFold.withSign x.msb (j * FloatingFold.hidden v + m) := by
  rw [FloatingFold.resize, n, i, e]
  exact pack_exact x.msb (Nat.two_pow_pos _) lo hi fits

theorem withSign_nat (v : Nat) (neg : Bool) (n : Nat) :
    (FloatingFold.withSign neg n : BitVec v).toNat = (if neg then n + 2 ^ (v - 1) else n) % 2 ^ v := by
  rw [FloatingFold.withSign, BitVec.toNat_ofNat]

/-- The fields of a normal pattern of width `w`, from its number. -/
theorem normal_fields {w e f : Nat} {x : BitVec w} (m : FPBits.magnitude x = (e + 1) * FloatingFold.hidden w + f)
    (hf : f < FloatingFold.hidden w) : FloatingFold.units x = (FloatingFold.hidden w + f) * 2 ^ e := by
  have pos : 0 < FloatingFold.hidden w := Nat.two_pow_pos _
  have ge : ¬ (e + 1) * FloatingFold.hidden w + f < FloatingFold.hidden w := by
    rw [Nat.succ_mul]; omega
  have d : ((e + 1) * FloatingFold.hidden w + f) / FloatingFold.hidden w = e + 1 := by
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hf, Nat.add_zero]
  have r : ((e + 1) * FloatingFold.hidden w + f) % FloatingFold.hidden w = f := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  simp only [FloatingFold.units, m, ite_eq_right ge, d, r, Nat.add_sub_cancel, Nat.shiftLeft_eq]

theorem scale_half : FloatingFold.scale 16 = 2 ^ 24 := by decide +kernel
theorem scale_single : FloatingFold.scale 32 = 2 ^ 149 := by decide +kernel
theorem hidden_half : FloatingFold.hidden 16 = 1024 := by decide +kernel
theorem hidden_single : FloatingFold.hidden 32 = 8388608 := by decide +kernel
theorem infinity_half : FloatingFold.infinity 16 = 31744 := by decide +kernel
theorem infinity_single : FloatingFold.infinity 32 = 2139095040 := by decide +kernel

theorem widen_units (k f : Nat) :
    (1024 + f) * 2 ^ k * 2 ^ 149 = (8388608 + f * 8192) * 2 ^ (k + 112) * 2 ^ 24 := by
  have a : 8388608 + f * 8192 = (1024 + f) * 2 ^ 13 := by omega
  rw [a, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  congr 2
  omega

theorem castValue_half (x : Nat) :
    castValue .half .single x = (FloatingFold.resize 32 (BitVec.ofNat 16 x)).toNat := by
  rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
theorem castValue_single (x : Nat) :
    castValue .single .half x = (FloatingFold.resize 16 (BitVec.ofNat 32 x)).toNat := by
  rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]; rfl

/-- A normal `f16` value and its `f32` pattern. `s` is the sign, `k + 1` the exponent. -/
def halfPattern (s k f : Nat) : Nat := s * 32768 + (k + 1) * 1024 + f
def singlePattern (s k f : Nat) : Nat := s * 2147483648 + (k + 113) * 8388608 + f * 8192

theorem single_fields {s k f : Nat} (hs : s < 2) (hk : k < 30) (hf : f < 1024) :
    singlePattern s k f < 4294967296 ∧ (2147483648 ≤ singlePattern s k f ↔ s = 1) ∧
      singlePattern s k f % 2147483648 = (k + 112 + 1) * 8388608 + f * 8192 ∧
      singlePattern s k f / 8388608 % 256 = k + 113 := by
  have low : (k + 113) * 8388608 + f * 8192 < 2147483648 := by omega
  have e : singlePattern s k f = s * 2147483648 + ((k + 113) * 8388608 + f * 8192) := by
    rw [singlePattern, Nat.add_assoc]
  refine ⟨by omega, by omega, by omega, ?_⟩
  have d : singlePattern s k f / 8388608 = s * 256 + (k + 113) := by omega
  omega

theorem half_widen {s k f : Nat} (hs : s < 2) (hk : k < 30) (hf : f < 1024) :
    castValue .half .single (halfPattern s k f) = singlePattern s k f := by
  have t : (BitVec.ofNat 16 (halfPattern s k f)).toNat = halfPattern s k f :=
    by rw [BitVec.toNat_ofNat, halfPattern]; omega
  have msb : (BitVec.ofNat 16 (halfPattern s k f)).msb = decide (s = 1) := by
    rw [BitVec.msb_eq_decide, t, decide_eq_decide, halfPattern]; omega
  have mag : FPBits.magnitude (BitVec.ofNat 16 (halfPattern s k f)) = (k + 1) * 1024 + f := by
    rw [FPBits.magnitude, t, halfPattern]; omega
  have n : FloatingFold.nan (BitVec.ofNat 16 (halfPattern s k f)) = false := by
    have : ¬ halfPattern s k f / 1024 % 32 = 31 := by unfold halfPattern; omega
    rw [nan_half, t]
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.half, FPFormat.top, this]
  have i : FloatingFold.inf (BitVec.ofNat 16 (halfPattern s k f)) = false := by
    rw [FloatingFold.inf, mag, infinity_half, beq_eq_false_iff_ne]; omega
  have u := normal_fields (w := 16) (e := k) (f := f) (by rw [hidden_half]; exact mag) (by rw [hidden_half]; exact hf)
  have e := resize_exact (v := 32) (m := 8388608 + f * 8192) (j := k + 112) n i
    (by rw [hidden_single]; omega) (by rw [hidden_single]; omega)
    (by rw [hidden_single, infinity_single]; omega)
    (by rw [u, hidden_half, scale_half, scale_single]; exact widen_units k f)
  rw [castValue_half, e, msb, withSign_nat, hidden_single, singlePattern]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem half_narrow {s k f : Nat} (hs : s < 2) (hk : k < 30) (hf : f < 1024) :
    castValue .single .half (singlePattern s k f) = halfPattern s k f := by
  obtain ⟨lt, top, low, ex⟩ := single_fields hs hk hf
  generalize singlePattern s k f = y at lt top low ex
  have t : (BitVec.ofNat 32 y).toNat = y := by
    rw [BitVec.toNat_ofNat, show 2 ^ 32 = 4294967296 from rfl, Nat.mod_eq_of_lt lt]
  have msb : (BitVec.ofNat 32 y).msb = decide (s = 1) := by
    rw [BitVec.msb_eq_decide, t, decide_eq_decide, show 2 ^ (32 - 1) = 2147483648 from rfl]; exact top
  have mag : FPBits.magnitude (BitVec.ofNat 32 y) = (k + 112 + 1) * 8388608 + f * 8192 := by
    rw [FPBits.magnitude, t, show 2 ^ (32 - 1) = 2147483648 from rfl]; exact low
  have n : FloatingFold.nan (BitVec.ofNat 32 y) = false := by
    have : ¬ y / 8388608 % 256 = 255 := by omega
    rw [nan_single, t]
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.single, FPFormat.top, this]
  have i : FloatingFold.inf (BitVec.ofNat 32 y) = false := by
    rw [FloatingFold.inf, mag, infinity_single, beq_eq_false_iff_ne]; omega
  have u := normal_fields (w := 32) (e := k + 112) (f := f * 8192) (by rw [hidden_single]; exact mag) (by rw [hidden_single]; omega)
  have e := resize_exact (v := 16) (m := 1024 + f) (j := k) n i
    (by rw [hidden_half]; omega) (by rw [hidden_half]; omega)
    (by rw [hidden_half, infinity_half]; omega)
    (by rw [u, hidden_single, scale_half, scale_single]; exact (widen_units k f).symm)
  rw [castValue_single, e, msb, withSign_nat, hidden_half, halfPattern]
  simp only [decide_eq_true_eq]
  split <;> omega

end GMIR
