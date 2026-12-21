import GMIR.FPTrip

/-!
Exact conversions of the subnormal values of `f16` (Phase 2.9, 29A04 and 29A08).

A subnormal `f16` value is a normal `f32` value. `half_raise` and `half_lower` give
the pattern in each direction. `trip_half_subnormal` is the result of both.
-/

namespace GMIR
open RegionCore

/-- An integer number of least subnormals below two hidden bits has no rounding. -/
theorem pack_small {v q b : Nat} (neg : Bool) (pos : 0 < b) (lt : q < 2 * FloatingFold.hidden v)
    (fits : q < FloatingFold.infinity v) :
    (FloatingFold.pack v 1 neg (q * b) b).1 = FloatingFold.withSign neg q := by
  have div : q * b / b = q := Nat.mul_div_cancel _ pos
  have mod : q * b % b = 0 := Nat.mul_mod_left _ _
  have shift : q.log2 - FloatingFold.fraction v = 0 := by
    by_cases z : q = 0
    · rw [z]; simp
    · have : q.log2 < FloatingFold.fraction v + 1 := by
        rw [Nat.log2_lt z, Nat.pow_succ, Nat.mul_comm]; exact lt
      omega
  have no : ¬ q ≥ FloatingFold.infinity v := by omega
  simp only [FloatingFold.pack, div, shift, Nat.shiftLeft_zero, FloatingFold.roundQuotient, mod, bne_self_eq_false,
    Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.zero_add]
  rw [ite_eq_right no]

theorem resize_small {w v q : Nat} {x : BitVec w} (n : FloatingFold.nan x = false)
    (i : FloatingFold.inf x = false) (lt : q < 2 * FloatingFold.hidden v) (fits : q < FloatingFold.infinity v)
    (e : FloatingFold.units x * FloatingFold.scale v = q * FloatingFold.scale w) :
    FloatingFold.resize v x = FloatingFold.withSign x.msb q := by
  rw [FloatingFold.resize, n, i, e]
  exact pack_small x.msb (Nat.two_pow_pos _) lt fits

/-- The `f32` pattern of the subnormal `f16` value `m * 2^(k + 102 - 125)` in least subnormals. -/
def raisedPattern (s k m : Nat) : Nat := s * 2147483648 + (k + 102) * 8388608 + m

/-- `f` has `k + 1` bits, so `f * 2^(23 - k)` has 24 bits. -/
theorem raise {k f : Nat} (hk : k < 10) (lo : 2 ^ k ≤ f) (hi : f < 2 ^ (k + 1)) :
    8388608 ≤ f * 2 ^ (23 - k) ∧ f * 2 ^ (23 - k) < 16777216 := by
  have p : 0 < 2 ^ (23 - k) := Nat.two_pow_pos _
  have a : 2 ^ k * 2 ^ (23 - k) = 8388608 := by rw [← Nat.pow_add, show k + (23 - k) = 23 by omega]
  have b : 2 ^ (k + 1) * 2 ^ (23 - k) = 16777216 := by
    rw [← Nat.pow_add, show k + 1 + (23 - k) = 24 by omega]
  exact ⟨a ▸ Nat.mul_le_mul_right _ lo, b ▸ Nat.mul_lt_mul_of_pos_right hi p⟩

theorem raise_units {k f : Nat} (hk : k < 10) : f * 2 ^ 149 = f * 2 ^ (23 - k) * 2 ^ (k + 102) * 2 ^ 24 := by
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, show 23 - k + (k + 102 + 24) = 149 by omega]

theorem half_raise {s k f : Nat} (hs : s < 2) (hk : k < 10) (lo : 2 ^ k ≤ f) (hi : f < 2 ^ (k + 1)) (hf : f < 1024) :
    castValue .half .single (s * 32768 + f) = raisedPattern s k (f * 2 ^ (23 - k)) := by
  obtain ⟨ml, mh⟩ := raise hk lo hi
  have t : (BitVec.ofNat 16 (s * 32768 + f)).toNat = s * 32768 + f := by rw [BitVec.toNat_ofNat]; omega
  have msb : (BitVec.ofNat 16 (s * 32768 + f)).msb = decide (s = 1) := by
    rw [BitVec.msb_eq_decide, t, decide_eq_decide]; omega
  have mag : FPBits.magnitude (BitVec.ofNat 16 (s * 32768 + f)) = f := by rw [FPBits.magnitude, t]; omega
  have n : FloatingFold.nan (BitVec.ofNat 16 (s * 32768 + f)) = false := by
    have : ¬ (s * 32768 + f) / 1024 % 32 = 31 := by omega
    rw [nan_half, t]
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.half, FPFormat.top, this]
  have i : FloatingFold.inf (BitVec.ofNat 16 (s * 32768 + f)) = false := by
    rw [FloatingFold.inf, mag, infinity_half, beq_eq_false_iff_ne]; omega
  have u : FloatingFold.units (BitVec.ofNat 16 (s * 32768 + f)) = f := by
    simp only [FloatingFold.units, mag, hidden_half, hf, ite_true]
  have e := resize_exact (v := 32) (m := f * 2 ^ (23 - k)) (j := k + 102) n i
    (by rw [hidden_single]; exact ml) (by rw [hidden_single]; exact mh)
    (by rw [hidden_single, infinity_single]; omega)
    (by rw [u, scale_half, scale_single]; exact raise_units hk)
  rw [castValue_half, e, msb, withSign_nat, hidden_single, raisedPattern]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem half_lower {s k f : Nat} (hs : s < 2) (hk : k < 10) (lo : 2 ^ k ≤ f) (hi : f < 2 ^ (k + 1)) (hf : f < 1024) :
    castValue .single .half (raisedPattern s k (f * 2 ^ (23 - k))) = s * 32768 + f := by
  obtain ⟨ml, mh⟩ := raise hk lo hi
  have eq := raise_units (f := f) hk
  generalize f * 2 ^ (23 - k) = m at ml mh eq
  have lt : raisedPattern s k m < 4294967296 := by unfold raisedPattern; omega
  have top : 2147483648 ≤ raisedPattern s k m ↔ s = 1 := by unfold raisedPattern; omega
  have low : raisedPattern s k m % 2147483648 = (k + 102 + 1) * 8388608 + (m - 8388608) := by
    unfold raisedPattern; omega
  have ex : raisedPattern s k m / 8388608 % 256 = k + 103 := by unfold raisedPattern; omega
  generalize raisedPattern s k m = y at lt top low ex
  have t : (BitVec.ofNat 32 y).toNat = y := by
    rw [BitVec.toNat_ofNat, show 2 ^ 32 = 4294967296 from rfl, Nat.mod_eq_of_lt lt]
  have msb : (BitVec.ofNat 32 y).msb = decide (s = 1) := by
    rw [BitVec.msb_eq_decide, t, decide_eq_decide, show 2 ^ (32 - 1) = 2147483648 from rfl]; exact top
  have mag : FPBits.magnitude (BitVec.ofNat 32 y) = (k + 102 + 1) * 8388608 + (m - 8388608) := by
    rw [FPBits.magnitude, t, show 2 ^ (32 - 1) = 2147483648 from rfl]; exact low
  have n : FloatingFold.nan (BitVec.ofNat 32 y) = false := by
    have : ¬ y / 8388608 % 256 = 255 := by omega
    rw [nan_single, t]
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.single, FPFormat.top, this]
  have i : FloatingFold.inf (BitVec.ofNat 32 y) = false := by
    rw [FloatingFold.inf, mag, infinity_single, beq_eq_false_iff_ne]; omega
  have u := normal_fields (w := 32) (e := k + 102) (f := m - 8388608) (by rw [hidden_single]; exact mag)
    (by rw [hidden_single]; omega)
  rw [hidden_single, show 8388608 + (m - 8388608) = m by omega] at u
  have e := resize_small (v := 16) (q := f) n i (by rw [hidden_half]; omega) (by rw [infinity_half]; omega)
    (by rw [u, scale_half, scale_single]; exact eq.symm)
  rw [castValue_single, e, msb, withSign_nat]
  simp only [decide_eq_true_eq]
  split <;> omega

/-- The two zeros have the exponent 0 in both formats. -/
theorem trip_zero : [0, 32768].all (tripOK .half .single) = true := by decide +kernel

theorem trip_half_subnormal {x : Nat} (lt : x < 65536) (lo : x / 1024 % 32 = 0) :
    tripOK .half .single x = true := by
  by_cases z : x % 1024 = 0
  · have e : x = 0 ∨ x = 32768 := by omega
    have t := trip_zero
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at t
    rcases e with rfl | rfl
    · exact t.1
    · exact t.2
  have hs : x / 32768 < 2 := by omega
  have hf : x % 1024 < 1024 := by omega
  have hk : (x % 1024).log2 < 10 := (Nat.log2_lt z).2 hf
  have bl : 2 ^ (x % 1024).log2 ≤ x % 1024 := ((Nat.log2_eq_iff z).1 rfl).1
  have bh : x % 1024 < 2 ^ ((x % 1024).log2 + 1) := ((Nat.log2_eq_iff z).1 rfl).2
  have wide := half_raise hs hk bl bh hf
  have narrow := half_lower hs hk bl bh hf
  obtain ⟨ml, mh⟩ := raise hk bl bh
  have ex : x / 32768 * 32768 + x % 1024 = x := by omega
  rw [ex] at wide narrow
  generalize x % 1024 * 2 ^ (23 - (x % 1024).log2) = m at wide narrow ml mh
  generalize (x % 1024).log2 = k at wide narrow hk
  have hy : raisedPattern (x / 32768) k m = x / 32768 * 2147483648 + (k + 102) * 8388608 + m := rfl
  generalize raisedPattern (x / 32768) k m = y at wide narrow hy
  have nx : FPFormat.half.isNaN x = false := by
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.half, FPFormat.top, lo]
  have ny : FPFormat.single.isNaN y = false := by
    have : ¬ y / 8388608 % 256 = 255 := by omega
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.single, FPFormat.top, this]
  have lx : x < 2 ^ FPFormat.half.width := lt
  have ly : y < 2 ^ FPFormat.single.width := by show y < 4294967296; omega
  simp [tripOK, tripVia, stepOK, nx, ny, wide, narrow, lx, ly]

end GMIR
