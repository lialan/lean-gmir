import GMIR.FPArithRules
import GMIR.FPCompare
import GMIR.FPFold
import GMIR.FPRefute
import Lean.Elab.Command

/-!
Comparison, classes and basic arithmetic (Phase 2.9, 29B01 to 29B09): the items of the kind T, and the refutation test.

The production cases are in tests/float_arith_cases.py. Each theorem holds for each `FPEnv`, so it selects no "extra" payload
of a target. tests/test_region_arith.py runs this file and compares the number of theorems.
-/

namespace RegionArithTest
open GMIR

def one (A : List FPInst) (obs : List (Nat × Nat)) (direct : A.all FPInst.direct = true := by rfl) : FPProgram :=
  ⟨[⟨A, .ret "ret" obs⟩], rfl, by simp [FPBlock.direct, direct]⟩
def value : FPProgram := one [] [(32, 0)]
def constant (d c : Nat) : FPProgram := one [.base (.det ⟨32, d, .lit (BitVec.ofNat 32 c)⟩)] [(32, d)]
def binary (op : FPArithOp) (c : Nat) : FPProgram :=
  one [.base (.det ⟨32, 1, .lit (BitVec.ofNat 32 c)⟩), .arith op .single 2 0 1] [(32, 2)]
def twice (op : FPArithOp) : FPProgram := one [.arith op .single 5 0 0] [(32, 5)]

/-! ## 29B05 to 29B08: each execution of the source has another result, for each target and each choice -/

theorem plus_zero : (binary .add 0).Refuted value :=
  FPProgram.refuted_of_refutes (z := [(32, 0, 0x80000000)]) (fuel := 1) (coins := [[]]) (by decide +kernel)
/-- inf - inf is a NaN. -/
theorem cancel : (twice .sub).Refuted (constant 5 0) :=
  FPProgram.refuted_of_refutes (z := [(32, 0, 0x7f800000)]) (fuel := 1) (coins := [[0]]) (by decide +kernel)
/-- inf * 0 is a NaN. -/
theorem zero : (binary .mul 0).Refuted (constant 2 0) :=
  FPProgram.refuted_of_refutes (z := [(32, 0, 0x7f800000)]) (fuel := 1) (coins := [[0]]) (by decide +kernel)
/-- 0 / 0 is a NaN. -/
theorem quotient : (twice .div).Refuted (constant 5 0x3f800000) :=
  FPProgram.refuted_of_refutes (z := [(32, 0, 0)]) (fuel := 1) (coins := [[0]]) (by decide +kernel)
/-- The root of -4 is a NaN, and the target has 2. -/
theorem root : (one [.root .single 5 0] [(32, 5)]).Refuted (constant 5 0x40000000) :=
  FPProgram.refuted_of_refutes (z := [(32, 0, 0xc0800000)]) (fuel := 1) (coins := [[0]]) (by decide +kernel)
/-- One sum with two readers, and two sums. The two NaN results can be different. -/
theorem split : (one [.arith .add .single 5 0 0] [(32, 5), (32, 5)]).Refuted
    (one [.arith .add .single 5 0 0, .arith .add .single 6 0 0] [(32, 5), (32, 6)]) :=
  FPProgram.refuted_of_refutes (z := [(32, 0, 0x7fc00000)]) (fuel := 1) (coins := [[0, 1]]) (by decide +kernel)

/-! ## The refutation test rejects claims that are false or that depend on the target -/

example : (binary .add 0x80000000).refutes value [(32, 0, 0x80000000)] 1 [[]] = false := by decide +kernel
example : (binary .add 0).refutes value [(32, 0, 0x3f800000)] 1 [[]] = false := by decide +kernel
/-- A target can have the extra payload 1 for an invalid operation. -/
example : (twice .sub).refutes (constant 5 0x7fc00001) [(32, 0, 0x7f800000)] 1 [[0]] = false := by decide +kernel
example : (twice .sub).refutes (constant 5 0x7fc00000) [(32, 0, 0x7f800000)] 1 [[0]] = false := by decide +kernel
/-- The choice number 6 selects an extra payload. Its value is unknown, so it is no counterexample to another quiet NaN. -/
example : (constant 5 0x7fc00000).refutes (twice .sub) [(32, 0, 0x7f800000)] 1 [[6]] = false := by decide +kernel

/-! ## The rules reject operands that are not neutral -/

example : FPFormat.neutral .single .add false 0 = false ∧ FPFormat.neutral .single .add false 0x80000000 = true ∧
    FPFormat.neutral .single .sub true 0 = false ∧ FPFormat.neutral .single .div true 0x3f800000 = false ∧
    FPFormat.neutral .half .mul false 0x3f80 = false ∧ FPFormat.neutral .bfloat .mul false 0x3f80 = true := by decide +kernel

/-- The theorems of the library that carry an item of the kind T. The name of the item is first. -/
def library : List (String × Lean.Name) := [
  -- The sign operations as integer instructions, for equal, narrower and wider sign operands.
  ("29B01", ``FPBits.copy_same), ("29B01", ``FPBits.copy_narrow), ("29B01", ``FPBits.copy_wide),
  -- The relation of the integer keys is the order of the exact values. A bf16 value has the relation of its upper half.
  ("29B02", ``FPBits.order_key), ("29B02", ``FPBits.order_units), ("29B02", ``FPBits.order_neg), ("29B02", ``FPBits.order_zero),
  ("29B02", ``FPBits.units_bfloat), ("29B03", ``FPBits.order_self),
  ("29B04", ``FPBits.class_neg), ("29B04", ``FPBits.class_abs), ("29B04", ``FPBits.class_bfloat),
  -- One rounding of the exact value, to nearest with ties to even. The root goes through an exact order test.
  ("29B09", ``roundQuotient_nearest), ("29B09", ``rootProxy_order), ("29B09", ``FPFormat.round_units),
  -- The rounding is the one of the binary formats of FloatingFold.
  ("29B09", ``round_pack_half), ("29B09", ``round_pack_single), ("29B09", ``round_pack_double),
  -- The set of NaN results of LangRef.md, for each target.
  ("29B06.nan_set", ``arithRun_nan_iff), ("29B08.nan", ``rootRun_nan_iff),
  ("29B05", ``add_values), ("29B06", ``mul_values), ("29B07", ``div_values),
  ("29B08", ``root_values), ("29B05", ``neutral_keeps),
  -- The rules of a composition.
  ("rule", ``FPSim.site₂), ("rule", ``FPSim.twin₂), ("rule", ``FPSim.constant₂), ("rule", ``FPSim.keep),
  ("rule", ``FPSim.keepLeft), ("rule", ``FPSim.old₂), ("rule", ``FPSim.new₂)]

end RegionArithTest

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.foldl (fun ns n c => if n.getPrefix == `RegionArithTest && c matches .thmInfo _ then n :: ns else ns) []
  for name in names ++ RegionArithTest.library.map (·.2) do
    let some (.thmInfo _) := env.find? name | throwError "{name} is no theorem"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "{name}: unexpected axiom {ax}"
  IO.println s!"{names.length} theorems here, {RegionArithTest.library.length} in the library"
