import GMIR.FPRefute
import GMIR.FPRound
import Lean.Elab.Command

/-!
Floating-point formats and NaN results (Phase 2.9, 29A01 to 29A08): the items of the kind T.

The production cases are in tests/float_cases.py. Each theorem here holds for each `FPEnv`, so it selects no "extra" payload
and no canonical NaN of a target. tests/test_region_float.py runs this file and compares the axioms.
-/

namespace RegionFloatTest
open GMIR

example : FPFormat.half.value 0x3c00 = 1 ∧ FPFormat.bfloat.value 0x3c00 = mkRat 1 128 :=
  ⟨FPFormat.half_3c00, FPFormat.bfloat_3c00⟩

/-! ## 29A07: the set of NaN results -/

/-- The four results of a conversion of 0x7c01 from `f16` to `f32` are different values. -/
theorem four_results (env : FPEnv) (more : env.extra "G_FPEXT:f16:f32" [0x7c01] 5 = true) :
    [0, 2, 4, 46].map (castRun env .half .single 0x7c01) = [0x7fc00000, 0x7fc02000, 0x7f802000, 0x7fc00005] := by
  have a : castKey .half .single = "G_FPEXT:f16:f32" := by decide +kernel
  have n : FPFormat.half.isNaN 0x7c01 = true := by decide +kernel
  have p : 5 < 2 ^ (FPFormat.single.frac - 1) := by decide +kernel
  simp only [List.map_cons, List.map_nil, castRun, n, ite_true, a, nanResult]
  simp only [Nat.reduceDiv, Nat.reduceMod, p, more, and_self, ite_true]
  decide +kernel

/-! ## 29A05 and 29A08: the fold, and its opposite direction -/

def one (A : List FPInst) (obs : List (Nat × Nat)) (direct : A.all FPInst.direct = true := by rfl) : FPProgram :=
  ⟨[⟨A, .ret "ret" obs⟩], rfl, by simp [FPBlock.direct, direct]⟩

def value : FPProgram := one [] [(16, 0)]
def trip (a : FPFormat) : FPProgram :=
  one [.cast a .single 1 0, .cast .single a 2 1] [(a.width, 2)]

theorem half_signaling : value.Refuted (trip .half) :=
  FPProgram.refuted_of_refutes (z := [(16, 0, 0x7c01)]) (fuel := 1) (coins := [[0, 0]]) (by decide +kernel)
theorem half_quiet : value.Refuted (trip .half) :=
  FPProgram.refuted_of_refutes (z := [(16, 0, 0x7e01)]) (fuel := 1) (coins := [[0, 0]]) (by decide +kernel)

/-- With `bf16` lanes the two historical inputs are finite numbers. So each conversion has one result, for each choice and for
    each environment, and the two directions have the same value there. -/
theorem bfloat_history : ∀ x ∈ [0x7c01, 0x7e01], FPFormat.bfloat.isNaN x = false ∧ ∀ env n m,
    castRun env .single .bfloat (castRun env .bfloat .single x n) m = x := by
  intro x mem
  have f : FPFormat.bfloat.isNaN x = false ∧ FPFormat.single.isNaN (castValue .bfloat .single x) = false ∧
      castValue .single .bfloat (castValue .bfloat .single x) = x := by
    revert x
    decide +kernel
  refine ⟨f.1, fun env n m => ?_⟩
  rw [castRun_value f.1, castRun_value f.2.1, f.2.2]

/-! ## 29A06: one choice and two choices -/

def shared : FPProgram := one [.cast .half .single 1 0] [(32, 1), (32, 1)]
def separate : FPProgram := one [.cast .half .single 1 0, .cast .half .single 2 0] [(32, 1), (32, 2)]

/-- The test runs the source symbolically, so it excludes each choice of the source and each environment. -/
theorem split : shared.Refuted separate :=
  FPProgram.refuted_of_refutes (z := [(16, 0, 0x7e00)]) (fuel := 1) (coins := [[0, 1]]) (by decide +kernel)

/-! ## The refutation test rejects claims that are false -/

example : (trip .half).refutes value [(16, 0, 0x7c01)] 1 [[]] = false := by decide +kernel
example : separate.refutes shared [(16, 0, 0x7e00)] 1 [[0]] = false := by decide +kernel
/-- An extra payload is a permitted result of the source, so a target with an unknown payload is no counterexample. -/
example : shared.refutes shared [(16, 0, 0x7e00)] 1 [[46]] = false := by decide +kernel

/-- The theorems of the library that carry an item of the kind T. The name of the item is first. -/
def library : List (String × Lean.Name) := [
  -- The boundary patterns of each format, with both signs: the class of each one, and no two are one pattern.
  ("29A01", ``FPFormat.boundary_classes), ("29A01.f32", ``FPFormat.single_patterns),
  ("29A02", ``FPFormat.half_3c00), ("29A02", ``FPFormat.bfloat_3c00),
  -- +0 and -0 are equal numbers with different bits.
  ("29A03", ``FPFormat.zeros),
  -- The classes of the integer primitives are those of the named formats, and the 16-bit one is not `bf16`.
  ("29A04", ``classBit_half), ("29A04", ``classBit_single), ("29A04", ``classBit_double),
  ("29A04", ``classBit_not_bfloat),
  -- A conversion of a finite value is one rounding of its exact value, to nearest with ties to even.
  ("29A04", ``castValue_round), ("29A04", ``FPFormat.round_nearest), ("29A04", ``FPFormat.round_even),
  -- The executable results are the set of LangRef.md, for each set of extra payloads.
  ("29A05.set", ``nanAllowed_iff), ("29A07.math", ``castRun_nan_iff),
  -- G_FCANONICALIZE has no unchanged result. A target with one canonical NaN has one result.
  ("29A07.canonicalize", ``canon_quiet), ("29A07.canonicalize", ``canon_single),
  -- G_FNEG and G_FABS as integer instructions are the sign operations.
  ("29A07.sign", ``neg_xor), ("29A07.sign", ``abs_and), ("29A07.sign", ``sign_masks),
  -- Each value of `f16` and `bf16` can come back through `f32`.
  ("29A08", ``trip_run)]

end RegionFloatTest

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.foldl (fun ns n c => if n.getPrefix == `RegionFloatTest && c matches .thmInfo _ then n :: ns else ns) []
  for name in names ++ RegionFloatTest.library.map (·.2) do
    let some (.thmInfo _) := env.find? name | throwError "{name} is no theorem"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "{name}: unexpected axiom {ax}"
  IO.println s!"{names.length} theorems here, {RegionFloatTest.library.length} in the library"
