import GMIR.FPRoundTrip

/-!
Extend, then truncate, if `f32` has a denormal mode (Phase 2.9, A3, 29A11).

`denormal_fpenv(float: preservesign)` is a common mode of AMDGPU. The `f32` value of an
`f16` value is never subnormal, so the mode of `f32` has no effect between the two
conversions and the fold stays correct (`trip_valid_single`). It is not correct if the
mode of `f16` flushes, or for `bf16`: tests/RegionFloatMode.lean has the refutations.
-/

namespace GMIR
open RegionCore

theorem single_not_subnormal {y : Nat} (h : y / 8388608 % 256 ≠ 0) : FPFormat.single.subnormal y = false := by
  simp [FPFormat.subnormal, FPFormat.exponent, FPFormat.single, h]

theorem half_not_subnormal {x : Nat} (lt : x < 65536) (n : FPFormat.half.isNaN x = false) :
    FPFormat.single.subnormal (castValue .half .single x) = false := by
  have hs : x / 32768 < 2 := by omega
  by_cases lo : x / 1024 % 32 = 0
  · by_cases z : x % 1024 = 0
    · have e : x = 0 ∨ x = 32768 := by omega
      rcases e with rfl | rfl <;> decide +kernel
    · have hf : x % 1024 < 1024 := by omega
      have hk : (x % 1024).log2 < 10 := (Nat.log2_lt z).2 hf
      have bl : 2 ^ (x % 1024).log2 ≤ x % 1024 := ((Nat.log2_eq_iff z).1 rfl).1
      have bh : x % 1024 < 2 ^ ((x % 1024).log2 + 1) := ((Nat.log2_eq_iff z).1 rfl).2
      have wide := half_raise hs hk bl bh hf
      obtain ⟨ml, mh⟩ := raise hk bl bh
      rw [show x / 32768 * 32768 + x % 1024 = x by omega] at wide
      rw [wide]
      apply single_not_subnormal
      unfold raisedPattern
      generalize x % 1024 * 2 ^ (23 - (x % 1024).log2) = m at ml mh
      generalize (x % 1024).log2 = k at hk
      omega
  · by_cases hi : x / 1024 % 32 = 31
    · have fr : x % 1024 = 0 := by
        simpa [FPFormat.isNaN, FPFormat.exponent, FPFormat.fraction, FPFormat.half, FPFormat.top, hi] using n
      have e : x = 31744 ∨ x = 64512 := by omega
      rcases e with rfl | rfl <;> decide +kernel
    · have wide := half_widen hs (k := x / 1024 % 32 - 1) (f := x % 1024) (by omega) (by omega)
      rw [show halfPattern (x / 32768) (x / 1024 % 32 - 1) (x % 1024) = x by unfold halfPattern; omega] at wide
      rw [wide]
      apply single_not_subnormal
      unfold singlePattern
      omega

theorem half_nan_not_subnormal (x : Nat) : FPFormat.single.subnormal (castUnchanged .half .single x) = false := by
  have h : castUnchanged .half .single x / 8388608 % 256 ≠ 0 := by
    simp only [castUnchanged, FPFormat.nan, FPFormat.encode, FPFormat.sign, FPFormat.quietBit,
      FPFormat.payload, FPFormat.fraction, FPFormat.top, FPFormat.half, FPFormat.single,
      carry, Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ite_true]
    omega
  exact single_not_subnormal h

/-- For each `f16` value and each mode of `f32`, both conversions together can return the operand. -/
theorem trip_run_single (o i : Flush) {x : Nat} (lt : x < 65536) :
    ∃ y, y < 2 ^ 32 ∧
      (∃ n, n < 2 ^ FPFormat.single.coins ∧ ∀ env, castIn env .ieee o .half .single x n = y) ∧
      ∃ m, m < 2 ^ FPFormat.half.coins ∧ ∀ env, castIn env i .ieee .single .half y m = x := by
  have t := trip_half lt
  simp only [tripOK, Bool.and_eq_true] at t
  obtain ⟨b, n, hn, en⟩ := stepOK_run t.1 (by decide)
  obtain ⟨_, m, hm, em⟩ := stepOK_run t.2 (by decide)
  have away : FPFormat.single.subnormal (tripVia .half .single x) = false := by
    rw [tripVia]
    split
    · exact half_nan_not_subnormal x
    · next h => exact half_not_subnormal lt (by simpa using h)
  refine ⟨_, b, ⟨n, hn, fun env => ?_⟩, m, hm, fun env => ?_⟩
  · cases h : FPFormat.half.isNaN x with
    | true => rw [castIn_nan h, en]
    | false =>
      have v : tripVia .half .single x = castValue .half .single x := by simp [tripVia, h]
      rw [v] at away
      simp only [castIn, h, Bool.false_eq_true, ite_false, Flush.input_ieee, Flush.output_other away, v]
  · have e := em env
    generalize tripVia .half .single x = y at away e
    cases h : FPFormat.single.isNaN y with
    | true => rw [castIn_nan h, e]
    | false =>
      rw [castRun_value h] at e
      simp only [castIn, h, Bool.false_eq_true, ite_false, Flush.input_other away, Flush.output_ieee, e]

/-- The two conversions in a function whose `f32` mode has the output `o` and the input `i`. -/
def tripInstsSingle (o i : Flush) (x y z t u : Nat) : List FPInst :=
  [.castIn .ieee o .half .single y x t, .castIn i .ieee .single .half z y u]

theorem trip_valid_single (o i : Flush) (x x' y z t u : Nat) :
    FPValid (tripInstsSingle o i x y z t u) [] [(16, x, x')] [(16, z, x')] := by
  refine FPValid.of_coins ?_ rfl ?_
  · simp [tripInstsSingle, FPInst.separate, FPFormat.coins, FPFormat.half, FPFormat.single]
  · intro env so sn hin ns
    have r : GMIR.Refines (so 16 x) (sn 16 x') := hin (16, x, x') (List.mem_singleton.2 rfl)
    cases e : so 16 x with
    | poison =>
      refine ⟨[], ?_⟩
      show ∃ tn, _ ∧ _
      refine ⟨sn, rfl, fun o ho => ?_⟩
      obtain rfl := List.mem_singleton.1 ho
      simp [siteRegs, Regs.set, siteValue, FPFormat.half, FPFormat.single, e, GMIR.Refines]
    | val v =>
      obtain ⟨k, hk, ⟨n, hn, en⟩, m, hm, em⟩ := trip_run_single o i (x := v.toNat) v.isLt
      refine ⟨[n, m], ?_⟩
      show ∃ tn, _ ∧ _
      refine ⟨sn, rfl, fun o ho => ?_⟩
      obtain rfl := List.mem_singleton.1 ho
      rw [e] at r
      have en := en env
      have em := em env
      simp_all [siteRegs, Regs.set, siteValue, FPFormat.half, FPFormat.single, Nat.mod_eq_of_lt, GMIR.Refines]

end GMIR
