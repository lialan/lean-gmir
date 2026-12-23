import GMIR.FPSubnormal

/-!
Extend, then truncate (Phase 2.9, 29A05 to 29A08).

The fold `G_FPTRUNC (G_FPEXT x) => x` (Combine.td, `fptrunc_fpext_fold`)
is correct for each NaN, because "Unchanged NaN propagation" permits `x` itself.
The other direction is false: the source keeps the bits of `x`, and the target
can return the preferred NaN.

`trip_all` holds for all 65536 patterns of `f16` and
of `bf16`. `f32` through `f64` has 2^32 patterns and an algebraic proof:
`FPConvert.Trip.singleDouble` in GMIR/FPConvert.lean (29C01).
-/

namespace GMIR
open RegionCore

theorem trip_half {x : Nat} (lt : x < 65536) : tripOK .half .single x = true := by
  by_cases lo : x / 1024 % 32 = 0
  · exact trip_half_subnormal lt lo
  · by_cases hi : x / 1024 % 32 = 31
    · by_cases fr : x % 1024 = 0
      · have e : x = 31744 ∨ x = 64512 := by omega
        have t := trip_infinite
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at t
        rcases e with rfl | rfl
        · exact t.1.1
        · exact t.1.2
      · exact trip_half_nan lt hi fr
    · exact trip_half_normal lt lo hi

/-! `bf16` is the upper half of `f32`. -/

theorem bfloat_round {x : Nat} (lt : x < 65536) : castValue .single .bfloat (x * 65536) = x := by
  have key : ∀ z, z = x * 65536 → (z + 0x7fff + z / 65536 % 2) / 65536 % 65536 = x := by
    intro z hz
    have q : z / 65536 = x := by rw [hz]; exact Nat.mul_div_cancel _ (by decide)
    have r : x % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [q, show (z + 0x7fff + x % 2) / 65536 = x by omega, Nat.mod_eq_of_lt lt]
  have t : (BitVec.ofNat 32 (x * 65536)).toNat = x * 65536 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [castValue, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl, BFloat.round, t, BitVec.toNat_ofNat]
  exact key _ rfl

theorem trip_bfloat {x : Nat} (lt : x < 65536) : tripOK .bfloat .single x = true := by
  by_cases hi : x / 128 % 256 = 255
  · by_cases fr : x % 128 = 0
    · have e : x = 32640 ∨ x = 65408 := by omega
      have t := trip_infinite
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at t
      rcases e with rfl | rfl
      · exact t.2.1
      · exact t.2.2
    · exact trip_bfloat_nan lt hi fr
  · have nx : FPFormat.bfloat.isNaN x = false := by
      simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.bfloat, FPFormat.top, hi]
    have ny : FPFormat.single.isNaN (x * 65536) = false := by
      have : ¬ x * 65536 / 8388608 % 256 = 255 := by omega
      simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.single, FPFormat.top, this]
    have wide : castValue .bfloat .single x = x * 65536 := by
      rw [castValue, ite_eq_left rfl, ite_eq_left rfl]
    have lx : x < 2 ^ FPFormat.bfloat.width := lt
    have ly : x * 65536 < 2 ^ FPFormat.single.width := by show _ < 4294967296; omega
    simp [tripOK, tripVia, stepOK, nx, ny, wide, bfloat_round lt, lx, ly]

/-- The formats of a 16-bit value with a proof for each pattern. -/
theorem trip_all {a : FPFormat} (h : a = .half ∨ a = .bfloat) {x : Nat} (lt : x < 65536) :
    tripOK a .single x = true := by
  rcases h with rfl | rfl
  · exact trip_half lt
  · exact trip_bfloat lt

/-- 29A08: for each value, both conversions together can return the operand. -/
theorem trip_run {a : FPFormat} (h : a = .half ∨ a = .bfloat) {x : Nat} (lt : x < 65536) :
    ∃ y, y < 2 ^ 32 ∧ (∃ n, n < 2 ^ FPFormat.single.coins ∧ ∀ env, castRun env a .single x n = y) ∧
      ∃ m, m < 2 ^ a.coins ∧ ∀ env, castRun env .single a y m = x := by
  have t := trip_all h lt
  simp only [tripOK, Bool.and_eq_true] at t
  obtain ⟨b, c⟩ := stepOK_run t.1 (by decide)
  obtain ⟨_, d⟩ := stepOK_run t.2 (by rcases h with rfl | rfl <;> decide)
  exact ⟨_, b, c, d⟩

end GMIR
