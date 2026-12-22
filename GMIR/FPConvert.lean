import GMIR.FPRound

/-!
Precision and integer conversions (Phase 2.9, C1: 29C01, 29C04 to 29C07).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, `fptoui`,
`fptosi`, `uitofp`, `sitofp`, `llvm.fptoui.sat.*` and `llvm.fptosi.sat.*`.

The integer conversions are deterministic, so a function with them is a
`Program`. `Expr.toFP`, `Expr.fromFP` and `Expr.fromFPSat` have the meaning. This
module connects the three primitives with one rounding (`fromInteger_eq`,
`truncate_generic`) and proves the rules of `integration/region_convert.py`.
-/

namespace GMIR.FPConvert
open RegionCore FloatingFold FPBits FPRound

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

/-- The pairs of a narrow and a wide format where extend, then truncate, can return each operand. -/
def tripPairs : List (FPFormat × FPFormat) :=
  [(.half, .single), (.bfloat, .single), (.half, .double), (.single, .double)]

theorem trip_pairs {a b : FPFormat} (h : (a, b) ∈ tripPairs) {x : Nat} (lt : x < 2 ^ a.width) : tripOK a b x = true := by
  simp only [tripPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact trip_half lt
  · exact trip_bfloat lt
  · exact trip_half_double lt
  · exact trip_single_double lt

/-- 29C01: the region of the fold `G_FPTRUNC (G_FPEXT x) => x` for each pair of `tripPairs`. -/
theorem trip_region {a b : FPFormat} (h : (a, b) ∈ tripPairs) (x x' y z t u : Nat) :
    FPValid [.cast a b y x t, .cast b a z y u] [] [(a.width, x, x')] [(a.width, z, x')] := by
  have wide : a.width ≠ b.width ∧ a.width ≠ b.coins ∧ b.width ≠ a.coins ∧ b.coins ≠ b.width ∧ a.coins ≠ a.width ∧
      6 ≤ 2 ^ a.coins ∧ 6 ≤ 2 ^ b.coins := by
    simp only [tripPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨_, s1, s2, n1, n2, c1, c2⟩ := wide
  refine FPValid.of_coins ?_ rfl ?_
  · simp [FPInst.separate, s1, s2]
  · intro env so sn hin ns
    have r : GMIR.Refines (so a.width x) (sn a.width x') := hin (a.width, x, x') (List.mem_singleton.2 rfl)
    have first : ∀ n, siteRegs a.width b.width b.coins (castRun env a b) y x t so n b.width y =
        siteValue b.width (castRun env a b) n (so a.width x) := fun n => by simp [siteRegs]
    cases e : so a.width x with
    | poison =>
      refine ⟨[], ?_⟩
      show ∃ tn, _ ∧ _
      refine ⟨sn, rfl, fun o ho => ?_⟩
      obtain rfl := List.mem_singleton.1 ho
      simp only [siteRegs, Regs.set_same]
      rw [e]
      exact True.intro
    | val v =>
      have ok := trip_pairs h (x := v.toNat) v.isLt
      simp only [tripOK, Bool.and_eq_true] at ok
      obtain ⟨lt, n, hn, en⟩ := stepOK_run ok.1 c2
      obtain ⟨_, m, hm, em⟩ := stepOK_run ok.2 c1
      refine ⟨[n, m], ?_⟩
      show ∃ tn, _ ∧ _
      refine ⟨sn, rfl, fun o ho => ?_⟩
      obtain rfl := List.mem_singleton.1 ho
      rw [e] at r
      simp only [siteRegs, Regs.set_same, List.headD_cons, List.tail_cons, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]
      rw [e]
      simp only [siteValue, en env, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, em env, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      exact r

end GMIR.FPConvert
