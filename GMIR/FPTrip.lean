import GMIR.FPExact
import GMIR.FPProgram

/-!
A test of one pattern for `G_FPTRUNC (G_FPEXT x)` (Phase 2.9, 29A08).

`tripOK` tests that both conversions together can return the operand. This module
has the test, its meaning, and the proof for the normal values, the infinities
and the NaNs. GMIR/FPSubnormal.lean has the zeros and the subnormal values.
-/

namespace GMIR
open RegionCore

/-- The "unchanged" result of a conversion: only a payload that fits is kept. -/
def castUnchanged (a b : FPFormat) (x : Nat) : Nat :=
  b.nan (a.sign x) (a.quietBit x) (carry a b (a.payload x))

/-- `castRun` with the choice "unchanged" and the sign of the operand. -/
theorem castRun_unchanged {env : FPEnv} {a b : FPFormat} {x : Nat} (n : a.isNaN x = true)
    (ok : ¬ (a.quietBit x = 0 ∧ carry a b (a.payload x) = 0)) :
    castRun env a b x (4 + a.sign x) = castUnchanged a b x := by
  have s : a.sign x < 2 := Nat.mod_lt _ (by decide)
  have e : 4 + a.sign x = 8 * 0 + 2 * 2 + a.sign x := by omega
  rw [castRun, n, ite_eq_left rfl, e, nanResult_at _ _ _ 0 s (by decide)]
  simp only [List.getElem?_cons_zero, castUnchanged, ite_eq_right ok]

theorem castRun_value {env : FPEnv} {a b : FPFormat} {x : Nat} (n : a.isNaN x = false) (k : Nat) :
    castRun env a b x k = castValue a b x := by simp [castRun, n]

/-- The preferred NaN with a positive sign is a permitted result for each environment. -/
theorem castRun_preferred {env : FPEnv} {a b : FPFormat} {x : Nat} (n : a.isNaN x = true) :
    castRun env a b x 0 = b.nan 0 1 0 := by simp [castRun, n, nanResult]

def stepOK (a b : FPFormat) (x y : Nat) : Bool :=
  decide (y < 2 ^ b.width) && if a.isNaN x then
    !(a.quietBit x == 0 && carry a b (a.payload x) == 0) && castUnchanged a b x == y
  else castValue a b x == y

/-- One permitted result of a conversion of `x` is `y`. -/
theorem stepOK_run {a b : FPFormat} {x y : Nat} (h : stepOK a b x y = true) (coins : 6 ≤ 2 ^ b.coins) :
    y < 2 ^ b.width ∧ ∃ n, n < 2 ^ b.coins ∧ ∀ env, castRun env a b x n = y := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  cases n : a.isNaN x with
  | true =>
    have g := h.2
    simp only [n, ite_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, beq_iff_eq] at g
    have s : a.sign x < 2 := Nat.mod_lt _ (by decide)
    refine ⟨4 + a.sign x, by omega, fun env => ?_⟩
    rw [castRun_unchanged n (fun ⟨p, q⟩ => g.1.elim (· p) (· q)), g.2]
  | false =>
    have g := h.2
    simp only [n, Bool.false_eq_true, ite_false, beq_iff_eq] at g
    exact ⟨0, by omega, fun env => (castRun_value n 0).trans g⟩

/-- The value between the two conversions. -/
def tripVia (a b : FPFormat) (x : Nat) : Nat := if a.isNaN x then castUnchanged a b x else castValue a b x

def tripOK (a b : FPFormat) (x : Nat) : Bool :=
  stepOK a b x (tripVia a b x) && stepOK b a (tripVia a b x) x

/-- The "unchanged" results of a NaN in both directions. -/
theorem trip_of_nan {a b : FPFormat} {x y : Nat} (nx : a.isNaN x = true) (ny : b.isNaN y = true)
    (there : castUnchanged a b x = y) (back : castUnchanged b a y = x) (lx : x < 2 ^ a.width) (ly : y < 2 ^ b.width)
    (px : ¬ (a.quietBit x = 0 ∧ carry a b (a.payload x) = 0))
    (py : ¬ (b.quietBit y = 0 ∧ carry b a (b.payload y) = 0)) : tripOK a b x = true := by
  simp only [tripOK, tripVia, stepOK, nx, ite_true, there, ny, back, lx, ly, decide_true, beq_self_eq_true,
    Bool.and_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  omega

theorem trip_half_nan {x : Nat} (lt : x < 65536) (hi : x / 1024 % 32 = 31) (fr : x % 1024 ≠ 0) :
    tripOK .half .single x = true := by
  refine trip_of_nan (y := x / 32768 * 2147483648 + 2139095040 + x % 1024 * 8192) ?_ ?_ ?_ ?_ lt ?_ ?_ ?_ <;>
    simp only [castUnchanged, FPFormat.isNaN, FPFormat.nan, FPFormat.encode, FPFormat.sign, FPFormat.quietBit,
      FPFormat.payload, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.half, FPFormat.single,
      carry, Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ite_true, ite_false, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] <;> omega

theorem trip_bfloat_nan {x : Nat} (lt : x < 65536) (hi : x / 128 % 256 = 255) (fr : x % 128 ≠ 0) :
    tripOK .bfloat .single x = true := by
  refine trip_of_nan (y := x * 65536) ?_ ?_ ?_ ?_ lt ?_ ?_ ?_ <;>
    simp only [castUnchanged, FPFormat.isNaN, FPFormat.nan, FPFormat.encode, FPFormat.sign, FPFormat.quietBit,
      FPFormat.payload, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.bfloat, FPFormat.single,
      carry, Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ite_true, ite_false, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] <;> omega

theorem trip_infinite : ([31744, 64512].all (tripOK .half .single) && [32640, 65408].all (tripOK .bfloat .single)) =
    true := by decide +kernel

theorem trip_half_normal {x : Nat} (lt : x < 65536) (lo : x / 1024 % 32 ≠ 0) (hi : x / 1024 % 32 ≠ 31) :
    tripOK .half .single x = true := by
  have hs : x / 32768 < 2 := by omega
  have hk : x / 1024 % 32 - 1 < 30 := by omega
  have hf : x % 1024 < 1024 := by omega
  have wide := half_widen hs hk hf
  have narrow := half_narrow hs hk hf
  have ex : halfPattern (x / 32768) (x / 1024 % 32 - 1) (x % 1024) = x := by unfold halfPattern; omega
  rw [ex] at wide narrow
  have hy : singlePattern (x / 32768) (x / 1024 % 32 - 1) (x % 1024) =
      x / 32768 * 2147483648 + (x / 1024 % 32 - 1 + 113) * 8388608 + x % 1024 * 8192 := rfl
  generalize singlePattern (x / 32768) (x / 1024 % 32 - 1) (x % 1024) = y at wide narrow hy
  have nx : FPFormat.half.isNaN x = false := by
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.half, FPFormat.top, hi]
  have ny : FPFormat.single.isNaN y = false := by
    have : ¬ y / 8388608 % 256 = 255 := by omega
    simp [FPFormat.isNaN, FPFormat.exponent, FPFormat.single, FPFormat.top, this]
  have lx : x < 2 ^ FPFormat.half.width := lt
  have ly : y < 2 ^ FPFormat.single.width := by show y < 4294967296; omega
  simp [tripOK, tripVia, stepOK, nx, ny, wide, narrow, lx, ly]

end GMIR
