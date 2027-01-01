import GMIR.DeviceReciprocalBound
import GMIR.DivisionWide

/-!
The lowering of an integer division of 32 bits (`legalizeUnsignedDIV_REM32Impl` in AMDGPULegalizerInfo.cpp) for the
reciprocal of gfx1100 and gfx1201. The theorems hold for each divisor that is not zero.
-/

namespace GMIR
namespace DeviceReciprocal
open FloatingFold DivisionEstimate
set_option exponentiation.threshold 400

/-! ## The first estimate of a division of 32 bits

A divisor with more than 24 bits can have a float that is smaller than it. The estimate of some permitted reciprocals is then
too large. The reciprocal of the device does not have this problem. A wrong estimate `z` needs `2^32 < z * y ≤ 2^32 + 256`.
There are fewer than 2000 such pairs, and the kernel examines each of them. -/

/-- The estimate for the reciprocal `c`. -/
def scaledOf (c : BitVec 32) : Nat :=
  units (BitVec.ofNat 32 (FPFormat.single.roundBits false (units c * units 0x4f7ffffe#32) (2 ^ 149))) / 2 ^ 149

/-- The estimate that the device computes. -/
def estimateOf (y : Nat) : Nat := scaledOf (rcpF32Bits (fromInteger 32 (y : Int)) true)

/-- `rcpF32Bits` for a given result of the normalized operand. -/
def assemble (bits normalized : BitVec 32) : BitVec 32 :=
  let sign := bits &&& 0x80000000
  let magnitude := bits &&& 0x7fffffff
  if magnitude > 0x7f800000 then bits ||| 0x400000
  else if magnitude < 0x800000 then sign ||| 0x7f800000
  else if magnitude == 0x7f800000 then sign
  else
    let exponent : Int := ((normalized >>> 23).toNat : Int) + 127 - (magnitude >>> 23).toNat
    if exponent ≤ 0 then sign
    else if exponent ≥ 255 then sign ||| 0x7f800000
    else sign ||| (BitVec.ofNat 32 exponent.toNat <<< 23) ||| (normalized &&& 0x7fffff)

theorem assembled (x : BitVec 32) : rcpF32Bits x true = assemble x (rcpNormalizedBits (x &&& 0x7fffffff &&& 0x7fffff).toNat) := rfl

/-- The estimate for the operand `x` is below `z`. The table is necessary only if a step up or down changes the answer. -/
def smallFor (z : Nat) (x : BitVec 32) (m : Nat) : Bool :=
  let small := fun r => decide (scaledOf (assemble x r) < z)
  let r := BitVec.ofNat 32 (rcpPolynomial m)
  let first := rcpCorrectionOffsets.getD (m / 2 ^ 15) 0
  let last := rcpCorrectionOffsets.getD (m / 2 ^ 15 + 1) 0
  small r && ((small (r + 1) && small (r - 1)) ||
    ((rcpCorrections.toList.drop first).take (last - first)).all fun entry => entry % 2 ^ 15 != m % 2 ^ 15 || small (stepped entry r))

theorem small_sound {z : Nat} {x : BitVec 32} (h : smallFor z x (x &&& 0x7fffffff &&& 0x7fffff).toNat = true) :
    scaledOf (rcpF32Bits x true) < z := by
  have lt : (x &&& 0x7fffffff &&& 0x7fffff).toNat < 2 ^ 23 := by rw [low_bits]; exact Nat.mod_lt _ (by decide)
  rw [assembled]
  generalize (x &&& 0x7fffffff &&& 0x7fffff).toNat = m at *
  obtain ⟨le, size, _⟩ := entries (show m / 2 ^ 15 < 256 by omega)
  unfold rcpNormalizedBits
  unfold smallFor at h
  have cases := corrected_cases rcpCorrectionOffsets rcpCorrections (m / 2 ^ 15) (m % 2 ^ 15) (BitVec.ofNat 32 (rcpPolynomial m)) le
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
  rcases cases with e | ⟨j, lt, key, e⟩
  · rw [e]; exact h.1
  · rw [e]
    rcases h.2 with both | each
    · unfold stepped; split
      · exact both.1
      · exact both.2
    · exact (each _ (bucket_member size lt)).resolve_left (fun no => no key)

/-- The largest number with 24 bits that is not above `2^32 / z`. -/
def below32 (z : Nat) : Nat := 2 ^ 32 / z / 2 ^ ((2 ^ 32 / z).log2 - 23) * 2 ^ ((2 ^ 32 / z).log2 - 23)

/-- The divisor number `i` with this error does not exist: it has more than 32 bits, or its float is too large. -/
def farOk (z i : Nat) : Bool :=
  let y : Nat := 2 ^ 32 / z + 1 + i
  decide (2 ^ 32 ≤ y) || decide (2 ^ 181 < z * units (fromInteger 32 (y : Int)))

/-- No `y` has this error, or each of them has the same float, and the estimate of this float is right. -/
def zOk (z : Nat) : Bool :=
  let x := fromInteger 32 ((below32 z : Nat) : Int)
  (List.range (256 / z + 1)).all (farOk z) ||
    (List.range (256 / z + 1)).all (fun i => farOk z i || decide (fromInteger 32 ((2 ^ 32 / z + 1 + i : Nat) : Int) = x)) &&
      smallFor z x (x &&& 0x7fffffff &&& 0x7fffff).toNat

theorem pairs_checked : ((List.range 256).all fun z => zOk (z + 1)) = true := by decide +kernel

theorem pairs {z y : Nat} (z1 : 1 ≤ z) (z2 : z ≤ 256) (lt : y < 2 ^ 32) (fit : z * units (fromInteger 32 (y : Int)) ≤ 2 ^ 181)
    (lo : 2 ^ 32 < z * y) (hi : z * y ≤ 2 ^ 32 + 256) : estimateOf y < z := by
  have h := List.all_eq_true.1 pairs_checked (z - 1) (List.mem_range.2 (by omega))
  rw [Nat.sub_add_cancel z1, zOk, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have d := Nat.div_add_mod (2 ^ 32) z
  have m := Nat.mod_lt (2 ^ 32) z1
  have a : 2 ^ 32 / z < y := by rw [Nat.div_lt_iff_lt_mul z1, Nat.mul_comm]; exact lo
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ 32 / z + 1 ≤ y from a)
  have b : i ≤ 256 / z := by
    rw [Nat.le_div_iff_mul_le z1]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hi
    rw [Nat.mul_comm]
    omega
  have mem := List.mem_range.2 (show i < 256 / z + 1 by omega)
  have far : ¬ farOk z i = true := by
    intro h
    rw [farOk, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact h.elim (Nat.not_le.2 lt) (Nat.not_lt.2 fit)
  rcases h with h | ⟨h, good⟩
  · exact absurd (h i mem) far
  · have h := h i mem
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rw [estimateOf, h.resolve_left far]
    exact small_sound good

/-- The value of the estimate in the lowering. -/
abbrev site (env : FPEnv) (n m : Nat) (y : BitVec 32) : Value 32 :=
  truncateFP false (siteValue₂ 32 (arithRun env .mul .single) m (siteValue 32 run n (convert (v := 32) (w := 32) false (.val y)))
    (.val 0x4f7ffffe#32))

theorem estimate_far {z y : Nat} (big : 2 ^ 24 < y) (lt : y < 2 ^ 32) (up : z * y ≤ 2 ^ 32) (down : 2 ^ 32 ≤ z * y + y + 3073) : Estimate z y := by
  refine ⟨up, ?_⟩
  by_cases half : 2 ^ 31 < y
  · rcases Nat.eq_zero_or_pos z with z0 | z1
    · exact .inl ⟨z0, by omega⟩
    · have a := Nat.mul_le_mul_right y z1
      exact .inr (Nat.mul_le_mul (by omega) (Nat.sub_le _ _))
  · right
    have es : 2 ^ 32 - z * y ≤ y + 3073 := by omega
    refine Nat.le_trans (Nat.mul_le_mul es es) ?_
    rw [square y 3073]
    have b := Nat.mul_le_mul_right y (show y + 2 * 3073 ≤ 2 ^ 31 + 6146 by omega)
    have c : y * 2 ^ 32 = (2 ^ 31 + 6146) * y + (2 ^ 31 - 6146) * y := by rw [← Nat.add_mul, Nat.mul_comm]
    have d := Nat.mul_le_mul_left (2 ^ 31 - 6146) (show 1 ≤ y by omega)
    omega

private theorem small_estimate {z y : Nat} (a : z * 2 ≤ z * y) (b : z * y ≤ 2 ^ 32 + 256) : z < 2 ^ 32 := by omega

private theorem dist_bounds (a b : Nat) : a ≤ b + dist a b ∧ b ≤ a + dist a b := by simp only [dist]; omega

private theorem pattern_small {t C : Nat} (h : t ≤ 126) (c : C < 2 ^ 24) : (t + 1) * 2 ^ 23 + (C - 2 ^ 23) < 255 * 2 ^ 23 := by omega

private theorem step_small {V e : Nat} (h : 126 ≤ e) : stepOf V e ≤ 126 := by unfold stepOf; split <;> omega

private theorem half_step {d g a : Nat} (err : 2 * d ≤ 2 ^ g) (lo : 2 ^ (23 + g) ≤ a) : 2 ^ 24 * d ≤ a := by
  rw [Nat.pow_add] at lo
  omega

/-- The estimate for each divisor that is not zero. -/
theorem estimate {y : BitVec 32} (pos : y ≠ 0) (env : FPEnv) (n m : Nat) : ∃ z : BitVec 32, site env n m y = .val z ∧ Estimate z.toNat y.toNat := by
  have y1 : 1 ≤ y.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)
  have yl := y.isLt
  have k : (0x4f7ffffe#32).toNat < 255 * 2 ^ 23 ∧ units 0x4f7ffffe#32 = (2 ^ 24 - 2) * 2 ^ 8 * 2 ^ 149 := by decide +kernel
  obtain ⟨x, ex, fx, ux⟩ := num_convert y
  have ex' : fromInteger 32 (y.toNat : Int) = x := by
    have := ex; simp only [convert, Bool.false_eq_true, ite_false] at this; exact Value.val.inj this
  have X1 : 2 ^ 149 ≤ units x := by
    rw [ux]; exact fl_ge (rep_pow 149) (Nat.le_mul_of_pos_left _ y1)
  have X2 : units x ≤ 2 ^ 149 * 2 ^ 32 := by
    rw [ux, ← Nat.pow_add]
    refine fl_le (rep_pow _) ?_
    have := Nat.mul_le_mul_right (2 ^ 149) (Nat.le_of_lt yl)
    rwa [← Nat.pow_add] at this
  obtain ⟨V, e, nx, u, bot, top⟩ := number_normal fx X1 (Nat.le_trans X2 (Nat.mul_le_mul_left _ (by decide)))
  have same : site env n m y = site32 env (rcpF32Bits x true).toNat m y := by
    simp only [site, site32, ex, siteValue, run_permitted nx (show e < 251 by omega)]
  by_cases small : y.toNat ≤ 2 ^ 24
  · obtain ⟨z, ez, up, down⟩ := estimate32 pos small env (rcpF32Bits x true).toNat m
    exact ⟨z, same.trans ez, estimate_near y1 small up down⟩
  · have big : 2 ^ 24 < y.toNat := Nat.lt_of_not_le small
    obtain ⟨r, er, fr, up, down⟩ := scaled nx bot (by omega) (.inl rfl) k.1 k.2 (by decide) env (rcpF32Bits x true).toNat m
    simp only [ite_true, Nat.add_zero] at up
    rw [← u] at up down
    have w : 2 ^ 149 * 2 ^ 149 * 2 ^ (24 + 8) = 2 ^ 32 * 2 ^ 149 * 2 ^ 149 := by decide +kernel
    have w' : (2 + 3) * (2 ^ 149 * 2 ^ (150 + 8)) = 2560 * 2 ^ 149 * 2 ^ 149 := by decide +kernel
    rw [w] at up down
    rw [w'] at down
    -- the number of the integer part
    have fl1 := Nat.div_add_mod (units r) (2 ^ 149)
    have ml := Nat.mod_lt (units r) (Nat.two_pow_pos 149)
    obtain ⟨z, hz⟩ : ∃ z, units r / 2 ^ 149 = z := ⟨_, rfl⟩
    have q1 : z * units x ≤ 2 ^ 32 * 2 ^ 149 := by
      refine Nat.le_of_mul_le_mul_right (?_ : _ * 2 ^ 149 ≤ _ * 2 ^ 149) (Nat.two_pow_pos 149)
      refine Nat.le_trans ?_ up
      rw [Nat.mul_right_comm, ← hz]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have q2 : 2 ^ 32 * 2 ^ 149 ≤ z * units x + units x + 2560 * 2 ^ 149 := by
      refine Nat.le_of_mul_le_mul_right (?_ : _ * 2 ^ 149 ≤ _ * 2 ^ 149) (Nat.two_pow_pos 149)
      refine Nat.le_trans down ?_
      rw [Nat.add_mul (_ + _)]
      refine Nat.add_le_add_right ?_ _
      rw [← Nat.succ_mul, Nat.mul_right_comm, ← hz]
      exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; exact Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.two_pow_pos 149)))
    -- the error of the conversion
    obtain ⟨g, _, glo, ghi⟩ := binade (A := y.toNat * 2 ^ 149) (k := 0)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.le_mul_of_pos_left (2 ^ 149) y1))
    have err := fl_error (Nat.le_of_lt ghi)
    rw [← ux] at err
    have err' : 2 ^ 24 * dist (units x) (y.toNat * 2 ^ 149) ≤ y.toNat * 2 ^ 149 := half_step err glo
    obtain ⟨δ, hδ⟩ : ∃ δ, dist (units x) (y.toNat * 2 ^ 149) = δ := ⟨_, rfl⟩
    rw [hδ] at err'
    have b1 : y.toNat * 2 ^ 149 ≤ units x + δ := by rw [← hδ]; exact (dist_bounds _ _).2
    have b2 : units x ≤ y.toNat * 2 ^ 149 + δ := by rw [← hδ]; exact (dist_bounds _ _).1
    have zd : 2 ^ 24 * (z * δ) ≤ z * y.toNat * 2 ^ 149 := by
      have := Nat.mul_le_mul_left z err'
      rw [Nat.mul_assoc z]
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      ac_rfl
    have c1 : z * y.toNat * 2 ^ 149 ≤ z * units x + z * δ := by
      have := Nat.mul_le_mul_left z b1
      rwa [Nat.mul_add, ← Nat.mul_assoc] at this
    have c2 : z * units x ≤ z * y.toNat * 2 ^ 149 + z * δ := by
      have := Nat.mul_le_mul_left z b2
      rwa [Nat.mul_add, ← Nat.mul_assoc] at this
    have top256 : z * y.toNat ≤ 2 ^ 32 + 256 := by
      clear down up c2 q2 b1 b2 err' err glo ghi
      omega
    have low : 2 ^ 32 ≤ z * y.toNat + y.toNat + 3073 := by
      clear down up b1 err glo ghi c1 q1
      omega
    have lt : z < 2 ^ 32 := by
      have := Nat.mul_le_mul_left z (show 2 ≤ y.toNat by omega)
      exact small_estimate this top256
    have ez : site env n m y = .val (BitVec.ofNat 32 z) := by
      rw [same, site32, ex, er, truncate_floor (by decide) fr (by rw [hz]; exact lt), hz]
    have exact : z = estimateOf y.toNat := by
      obtain ⟨C, c0, c1, pat, _, _⟩ := parts nx (show e < 251 by omega)
      have st : stepOf V e ≤ 126 := step_small bot
      have uc : units (rcpF32Bits x true) = C * 2 ^ stepOf V e := Normal.units ⟨pat, c0, c1⟩ (by omega)
      have size : units (rcpF32Bits x true) * units 0x4f7ffffe#32 ≤ 2 ^ 270 * 2 ^ 149 := by
        rw [uc, k.2]
        refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt c1) (Nat.pow_le_pow_right (show 0 < 2 by decide) st)) (Nat.le_refl _)) ?_
        decide +kernel
      have fc : (rcpF32Bits x true).toNat < 255 * 2 ^ 23 := by rw [pat]; exact pattern_small st c1
      obtain ⟨r', er', fr', br'⟩ := product_site env fc k.1 m size
      have val : siteValue 32 Reciprocal.run (rcpF32Bits x true).toNat (.val x) = .val (rcpF32Bits x true) := by
        rw [siteValue, ← run_permitted nx (show e < 251 by omega) 0, run]
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, number nx (show e < 251 by omega), Bool.false_eq_true, ite_false]
      rw [val, er'] at er
      obtain rfl : r' = r := Value.val.inj er
      rw [← hz, estimateOf, scaledOf, ex', ← br', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have good : z * y.toNat ≤ 2 ^ 32 := by
      refine Nat.le_of_not_lt fun no => ?_
      have z1 : 1 ≤ z := Nat.pos_of_ne_zero fun h => by rw [h] at no; omega
      have z2 : z ≤ 256 := by
        refine Nat.le_of_not_lt fun h => ?_
        have := Nat.mul_le_mul (show 257 ≤ z from h) (Nat.le_of_lt big)
        omega
      have := pairs z1 z2 yl (by rw [ex']; exact q1) no top256
      rw [← exact] at this
      exact Nat.lt_irrefl _ this
    refine ⟨_, ez, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact estimate_far big yl good low

/-! ## The quotient and the remainder -/

def approx (env : FPEnv) (n m : Nat) (y : BitVec 32) : BitVec 32 :=
  match site env n m y with
  | .val z => z
  | .poison => 0

theorem approx_site {env : FPEnv} {n m : Nat} {y : BitVec 32} (pos : y ≠ 0) :
    truncateFP false (siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) m (siteValue 32 run n (convert (v := 32) (w := 32) false (.val y)))
      (.val 0x4f7ffffe#32)) = .val (approx env n m y) := by
  obtain ⟨z, e, _⟩ := estimate pos env n m
  rw [approx, e]
  exact e

theorem approx_first {env : FPEnv} {n m : Nat} {x y : BitVec 32} (pos : y ≠ 0) :
    (first32 x y (approx env n m y)).toNat * y.toNat ≤ x.toNat ∧
      x.toNat < (first32 x y (approx env n m y)).toNat * y.toNat + 3 * y.toNat := by
  obtain ⟨z, e, good⟩ := estimate pos env n m
  rw [show approx env n m y = z by rw [approx, e]]
  exact first32_bounds pos good

theorem quotient {env : FPEnv} {n m : Nat} {x y : BitVec 32} (pos : y ≠ 0) :
    (if y ≤ (if y ≤ x - first32 x y (approx env n m y) * y then x - first32 x y (approx env n m y) * y - y
          else x - first32 x y (approx env n m y) * y) then
        (if y ≤ x - first32 x y (approx env n m y) * y then first32 x y (approx env n m y) + 1#32
          else first32 x y (approx env n m y)) + 1#32
      else if y ≤ x - first32 x y (approx env n m y) * y then first32 x y (approx env n m y) + 1#32
        else first32 x y (approx env n m y)) = x / y :=
  (corrected pos (approx_first pos).1 (approx_first pos).2).1

theorem remainder {env : FPEnv} {n m : Nat} {x y : BitVec 32} (pos : y ≠ 0) :
    (if y ≤ (if y ≤ x - first32 x y (approx env n m y) * y then x - first32 x y (approx env n m y) * y - y
          else x - first32 x y (approx env n m y) * y) then
        (if y ≤ x - first32 x y (approx env n m y) * y then x - first32 x y (approx env n m y) * y - y
          else x - first32 x y (approx env n m y) * y) - y
      else if y ≤ x - first32 x y (approx env n m y) * y then x - first32 x y (approx env n m y) * y - y
        else x - first32 x y (approx env n m y) * y) = x % y :=
  (corrected pos (approx_first pos).1 (approx_first pos).2).2

end DeviceReciprocal
end GMIR
