import GMIR.FPFits
import GMIR.FPProgram

/-!
Precision and integer conversions (Phase 2.9, C1: 29C01, 29C04 to 29C07).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, `fptoui`,
`fptosi`, `uitofp`, `sitofp`, `llvm.fptoui.sat.*` and `llvm.fptosi.sat.*`.

The integer conversions are deterministic, so a function with them is a
`Program`. `Expr.toFP`, `Expr.fromFP` and `Expr.fromFPSat` have the meaning.
GMIR/FPInteger.lean connects the three primitives with one rounding (`fromInteger_eq`,
`truncate_eq`) and proves the rules of `integration/region_convert.py`.
-/

namespace GMIR.FPConvert
open RegionCore FloatingFold FPBits FPRound

set_option exponentiation.threshold 1100

/-! ## 29C01: each value and each NaN, there and back -/

theorem resize_back {w v : Nat} (d b : Nat) {x : BitVec w} (wp : 0 < w) (vp : 0 < v)
    (sc : scale v = 2 ^ d * scale w) (n : nan x = false) (frac : fraction w ≤ fraction v)
    (size : infinity w / hidden w + fraction w ≤ b) (room : (b + d - 1 - fraction v + 2) * hidden v ≤ infinity v)
    (top : infinity v < 2 ^ (v - 1)) : resize w (resize v x) = x ∧ nan (resize v x) = false := by
  have le : magnitude x ≤ infinity w := by rw [nan_iff] at n; simpa using n
  by_cases fin : magnitude x < infinity w
  · refine ⟨widen_trip d b wp vp sc fin frac size room, ?_⟩
    obtain ⟨fit, lt⟩ := widen_fits fin frac size room
    rw [resize_fits sc fin fit lt, nan_iff, withSign_magnitude vp _ (infinity_lt v lt)]
    simp; omega
  · have eq : magnitude x = infinity w := by omega
    have i : inf x = true := by rw [inf, eq]; simp
    have there : resize v x = withSign x.msb (infinity v) := by rw [resize, n, i]; rfl
    have m : magnitude (withSign x.msb (infinity v) : BitVec v) = infinity v := withSign_magnitude vp _ top
    have n' : nan (withSign x.msb (infinity v) : BitVec v) = false := by rw [nan_iff, m]; simp
    have i' : inf (withSign x.msb (infinity v) : BitVec v) = true := by rw [inf, m]; simp
    refine ⟨?_, by rw [there]; exact n'⟩
    rw [there, resize, n', i', withSign_msb vp _ top]
    show withSign x.msb (infinity w) = x
    rw [← eq, withSign_self wp]

theorem back_16_64 {x : BitVec 16} (n : nan x = false) : resize 16 (resize 64 x) = x ∧ nan (resize 64 x) = false :=
  resize_back 1050 41 (by decide) (by decide) (by decide +kernel) n (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
theorem back_32_64 {x : BitVec 32} (n : nan x = false) : resize 32 (resize 64 x) = x ∧ nan (resize 64 x) = false :=
  resize_back 925 278 (by decide) (by decide) (by decide +kernel) n (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The test of `GMIR/FPTrip.lean` for a pattern that is not a NaN. -/
theorem trip_value {a b : FPFormat} (ab : ∀ x, castValue a b x = (resize b.width (BitVec.ofNat a.width x)).toNat)
    (ba : ∀ x, castValue b a x = (resize a.width (BitVec.ofNat b.width x)).toNat)
    (nb : ∀ y : BitVec b.width, nan y = b.isNaN y.toNat) {x : Nat} (lt : x < 2 ^ a.width) (n : a.isNaN x = false)
    (back : resize a.width (resize b.width (BitVec.ofNat a.width x)) = BitVec.ofNat a.width x)
    (ny : nan (resize b.width (BitVec.ofNat a.width x)) = false) : tripOK a b x = true := by
  have y := (resize b.width (BitVec.ofNat a.width x)).isLt
  have m : b.isNaN (resize b.width (BitVec.ofNat a.width x)).toNat = false := by rw [← nb]; exact ny
  have e : castValue b a (resize b.width (BitVec.ofNat a.width x)).toNat = x := by
    rw [ba, BitVec.ofNat_toNat, BitVec.setWidth_eq, back, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  simp [tripOK, tripVia, stepOK, n, ab, m, e, y, lt]

theorem half_double (x : Nat) : castValue .half .double x = (resize 64 (BitVec.ofNat 16 x)).toNat := by
  rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
theorem double_half (x : Nat) : castValue .double .half x = (resize 16 (BitVec.ofNat 64 x)).toNat := by
  rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
theorem single_double (x : Nat) : castValue .single .double x = (resize 64 (BitVec.ofNat 32 x)).toNat := by
  rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
theorem double_single (x : Nat) : castValue .double .single x = (resize 32 (BitVec.ofNat 64 x)).toNat := by
  rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]; rfl

theorem trip_half_double {x : Nat} (lt : x < 2 ^ 16) : tripOK .half .double x = true := by
  cases n : FPFormat.half.isNaN x with
  | false =>
    have t : (BitVec.ofNat 16 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    have b := back_16_64 (x := BitVec.ofNat 16 x) (by rw [nan_half, t, n])
    exact trip_value half_double double_half nan_double lt n b.1 b.2
  | true =>
    simp only [FPFormat.isNaN, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.half, Nat.reducePow,
      Nat.reduceSub, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at n lt
    refine trip_of_nan (y := x / 32768 * 2 ^ 63 + 2047 * 2 ^ 52 + x % 1024 * 2 ^ 42) ?_ ?_ ?_ ?_ lt ?_ ?_ ?_ <;>
      simp only [castUnchanged, FPFormat.isNaN, FPFormat.nan, FPFormat.encode, FPFormat.sign, FPFormat.quietBit,
        FPFormat.payload, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.half, FPFormat.double,
        carry, Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ite_true, ite_false, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne] <;> omega

theorem trip_single_double {x : Nat} (lt : x < 2 ^ 32) : tripOK .single .double x = true := by
  cases n : FPFormat.single.isNaN x with
  | false =>
    have t : (BitVec.ofNat 32 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    have b := back_32_64 (x := BitVec.ofNat 32 x) (by rw [nan_single, t, n])
    exact trip_value single_double double_single nan_double lt n b.1 b.2
  | true =>
    simp only [FPFormat.isNaN, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.single, Nat.reducePow,
      Nat.reduceSub, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at n lt
    refine trip_of_nan (y := x / 2147483648 * 2 ^ 63 + 2047 * 2 ^ 52 + x % 8388608 * 2 ^ 29) ?_ ?_ ?_ ?_ lt ?_ ?_ ?_ <;>
      simp only [castUnchanged, FPFormat.isNaN, FPFormat.nan, FPFormat.encode, FPFormat.sign, FPFormat.quietBit,
        FPFormat.payload, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.single, FPFormat.double,
        carry, Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ite_true, ite_false, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne] <;> omega

/-! ## `bf16` through `f64`

`bf16` has no width of its own in `FloatingFold`, so the proof goes through the `f32` pattern with the same value. -/

theorem units_double (y : BitVec 64) : FPFormat.double.units y.toNat = units y := by
  have h : hidden 64 = 2 ^ FPFormat.double.frac := by decide +kernel
  rw [FPFormat.units_mag (by simp [FPFormat.all])]
  simp only [units, h, magnitude, Nat.shiftLeft_eq, FPFormat.magUnits]
  rfl

theorem units_single (y : BitVec 32) : FPFormat.single.units y.toNat = units y := by
  have h : hidden 32 = 2 ^ FPFormat.single.frac := by decide +kernel
  rw [FPFormat.units_mag (by simp [FPFormat.all])]
  simp only [units, h, magnitude, Nat.shiftLeft_eq, FPFormat.magUnits]
  rfl

theorem double_bfloat {x : Nat} (lt : x < 65536) (fin : FPFormat.bfloat.exponent x ≠ FPFormat.bfloat.top) :
    castValue .double .bfloat (castValue .bfloat .double x) = x ∧ castValue .bfloat .double x < 2 ^ 64 ∧
      FPFormat.double.isNaN (castValue .bfloat .double x) = false := by
  have t : (BitVec.ofNat 32 (x * 65536)).toNat = x * 65536 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have f : magnitude (BitVec.ofNat 32 (x * 65536)) < infinity 32 := by
    rw [magnitude, t, show infinity 32 = 2139095040 by decide +kernel]
    simp only [FPFormat.exponent, FPFormat.top, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub] at fin ⊢
    omega
  obtain ⟨fit, small⟩ := widen_fits (v := 64) (d := 925) (b := 278) f (by decide) (by decide +kernel) (by decide +kernel)
  have wide := resize_fits (v := 64) (d := 925) (by decide +kernel) f fit small
  have top := infinity_lt 64 small
  have c : castValue .bfloat .double x = (resize 64 (BitVec.ofNat 32 (x * 65536))).toNat := by
    rw [castValue, ite_eq_left rfl, ite_eq_right (by decide)]; rfl
  have m := withSign_magnitude (v := 64) (by decide) (BitVec.ofNat 32 (x * 65536)).msb top
  have value := units_pattern (v := 64) (by decide) (BitVec.ofNat 32 (x * 65536)).msb fit small
  have msb := withSign_msb (v := 64) (by decide) (BitVec.ofNat 32 (x * 65536)).msb top
  rw [← wide] at m value msb
  rw [c]
  generalize resize 64 (BitVec.ofNat 32 (x * 65536)) = y at m value msb
  have e : FPFormat.double.exponent y.toNat ≠ FPFormat.double.top := by
    have l : magnitude y < infinity 64 := by rw [m]; exact small
    rw [magnitude, show infinity 64 = 9218868437227405312 by decide +kernel] at l
    simp only [FPFormat.exponent, FPFormat.top, FPFormat.double, Nat.reducePow, Nat.reduceSub] at l ⊢
    omega
  have s : (FPFormat.double.sign y.toNat == 1) = (FPFormat.bfloat.sign x == 1) := by
    have a : y.msb = (FPFormat.double.sign y.toNat == 1) := by
      have := y.isLt
      rw [BitVec.msb_eq_decide, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
      simp only [FPFormat.sign, FPFormat.double, Nat.reducePow, Nat.reduceSub] at this ⊢; omega
    have b : (BitVec.ofNat 32 (x * 65536)).msb = (FPFormat.bfloat.sign x == 1) := by
      rw [BitVec.msb_eq_decide, t, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
      simp only [FPFormat.sign, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub]; omega
    rw [← a, msb, b]
  refine ⟨?_, y.isLt, by simp [FPFormat.isNaN, e]⟩
  rw [castValue_round (by simp [FPFormat.all]) (by simp [FPFormat.all]) (by decide) y.isLt e, s, units_double, value]
  have u : units (BitVec.ofNat 32 (x * 65536)) = FPFormat.bfloat.units x * 65536 := by
    rw [← units_single, t]; exact units_bfloat x
  have scale : 65536 * 2 ^ 925 * FPFormat.bfloat.one = FPFormat.double.one := by decide +kernel
  have r := round_scale .bfloat (FPFormat.bfloat.sign x == 1) (FPFormat.bfloat.units x) 1 (c := FPFormat.double.one)
    (Nat.two_pow_pos _)
  rw [u, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc 65536, scale]
  rw [Nat.one_mul] at r
  rw [r, FPFormat.round_eq]
  have exact := FPFormat.roundBits_exact .bfloat (FPFormat.bfloat.sign x == 1)
    (x % 2 ^ (FPFormat.bfloat.width - 1)) (b := 1) (by decide)
  rw [← FPFormat.units_mag (by simp [FPFormat.all]), Nat.mul_one] at exact
  rw [exact]
  simp only [FPFormat.exponent, FPFormat.top, FPFormat.sign, FPFormat.bfloat, Nat.reducePow,
    Nat.reduceSub, Nat.reduceMul, beq_iff_eq] at lt fin ⊢
  split <;> omega

theorem trip_bfloat_double {x : Nat} (lt : x < 2 ^ 16) : tripOK .bfloat .double x = true := by
  by_cases fin : FPFormat.bfloat.exponent x = FPFormat.bfloat.top
  · by_cases fr : x % 128 = 0
    · have e : x = 32640 ∨ x = 65408 := by
        simp only [FPFormat.exponent, FPFormat.top, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub] at fin lt; omega
      rcases e with rfl | rfl <;> decide +kernel
    · simp only [FPFormat.exponent, FPFormat.top, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub] at fin lt
      refine trip_of_nan (y := x / 32768 * 2 ^ 63 + 2047 * 2 ^ 52 + x % 128 * 2 ^ 45) ?_ ?_ ?_ ?_ lt ?_ ?_ ?_ <;>
        simp only [castUnchanged, FPFormat.isNaN, FPFormat.nan, FPFormat.encode, FPFormat.sign, FPFormat.quietBit,
          FPFormat.payload, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.bfloat, FPFormat.double,
          carry, Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ite_true, ite_false, Bool.and_eq_true, beq_iff_eq,
          bne_iff_ne] <;> omega
  · obtain ⟨back, small, ny⟩ := double_bfloat lt fin
    have n : FPFormat.bfloat.isNaN x = false := by simp [FPFormat.isNaN, fin]
    have lx : x < 2 ^ FPFormat.bfloat.width := lt
    have ly : castValue .bfloat .double x < 2 ^ FPFormat.double.width := small
    simp [tripOK, tripVia, stepOK, n, ny, back, lx, ly]

/-! The pairs of a narrow and a wide format for `FPSim.extend` and `FPSim.truncate`. `Trip.half` and `Trip.bfloat`
are the pairs with `f32`. No other pair of formats has a narrow and a wide side. -/

theorem Trip.halfDouble : Trip .half .double := ⟨by decide, by decide, by decide, fun _ lt => trip_half_double lt⟩
theorem Trip.bfloatDouble : Trip .bfloat .double := ⟨by decide, by decide, by decide, fun _ lt => trip_bfloat_double lt⟩
theorem Trip.singleDouble : Trip .single .double := ⟨by decide, by decide, by decide, fun _ lt => trip_single_double lt⟩

/-- The pairs of a narrow and a wide format where extend, then truncate, can return each operand. -/
def tripPairs : List (FPFormat × FPFormat) :=
  [(.half, .single), (.bfloat, .single), (.half, .double), (.bfloat, .double), (.single, .double)]

theorem trip_pairs {a b : FPFormat} (h : (a, b) ∈ tripPairs) : Trip a b := by
  simp only [tripPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact GMIR.Trip.half
  · exact GMIR.Trip.bfloat
  · exact Trip.halfDouble
  · exact Trip.bfloatDouble
  · exact Trip.singleDouble

/-- Choose both conversions together. All readers of either result see that same choice. -/
theorem trip_site {a b : FPFormat} (h : (a, b) ∈ tripPairs) (env : FPEnv) (v : Value a.width) :
    ∃ n m, siteValue a.width (castRun env b a) (m % 2 ^ a.coins)
      (siteValue b.width (castRun env a b) (n % 2 ^ b.coins) v) = v := by
  obtain ⟨_, c1, c2, trip⟩ := trip_pairs h
  cases v with
  | poison => exact ⟨0, 0, rfl⟩
  | val y =>
    have ok := trip y.toNat y.isLt
    simp only [tripOK, Bool.and_eq_true] at ok
    obtain ⟨lt, n, hn, en⟩ := stepOK_run ok.1 c2
    obtain ⟨_, m, hm, em⟩ := stepOK_run ok.2 c1
    refine ⟨n, m, ?_⟩
    simp only [siteValue, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm, en env, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt lt, em env, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- 29C01: the region of the fold `G_FPTRUNC (G_FPEXT x) => x` for each pair of `tripPairs`. -/
theorem trip_region {a b : FPFormat} (h : (a, b) ∈ tripPairs) (x x' y z : Nat) :
    FPValid [.cast a b y x, .cast b a z y] [] [(a.width, x, x')] [(a.width, z, x')] := by
  refine FPValid.of_coins ?_
  intro env so sn hin ns
  obtain ⟨n, m, eq⟩ := trip_site h env (so a.width x)
  refine ⟨[n, m], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨sn, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  simp only [siteRegs, Regs.set_same, List.headD_cons, List.tail_cons, eq]
  exact hin (a.width, x, x') (List.mem_singleton.2 rfl)

end GMIR.FPConvert
