import GMIR.FPRefute
import GMIR.FPRound
import Lean.Elab.Command

/-!
Rounding and denormal modes (Phase 2.9, 29A09 to 29A11): the theorems.

The production cases are in tests/mode_cases.py. A mode is a part of the program (`castIn`, `canonIn`), so two modes give two
claims. Each theorem about a program holds for each `FPEnv`, thus for each reading of the open points of
tests/data/float-forms.json. tests/test_float_modes.py runs this file.
-/

namespace RegionFloatModeTest
open GMIR

def one (A : List FPInst) (obs : List (Nat × Nat)) (direct : A.all FPInst.direct = true := by rfl) : FPProgram :=
  ⟨[⟨A, .ret "ret" obs⟩], rfl, by simp [FPBlock.direct, direct]⟩

/-- `x`, and `fptrunc (fpext x)` with the input mode `i` and the output mode `o` of the narrow format, and the modes `j`, `p` of
    `f32`. -/
def value : FPProgram := one [] [(16, 0)]
def trip (a : FPFormat) (i j p o : Flush) : FPProgram :=
  one [.castIn i i .ieee p a .single 1 0, .castIn j j .ieee o .single a 2 1] [(a.width, 2)]

/-! ## 29A11: one pair, and different answers -/

/-- A flush of `f16` operands makes the fold wrong: the source returns zero for the least subnormal value. -/
theorem half_flush : (trip .half .preserveSign .preserveSign .preserveSign .preserveSign).Refuted value :=
  FPProgram.refuted_of_refutes (z := [(16, 0, 1)]) (fuel := 1) (coins := [[]]) (by decide +kernel)

/-- `f32` operands are flushed in both readings, and `bf16` has the subnormal range of `f32`. -/
theorem bfloat_flush32 : (trip .bfloat .ieee .preserveSign .preserveSign .ieee).Refuted value :=
  FPProgram.refuted_of_refutes (z := [(16, 0, 1)]) (fuel := 1) (coins := [[]]) (by decide +kernel)

/-- The same input is no counterexample for `f16`, or in the default mode, or with a flush of results only. -/
example : (trip .half .ieee .preserveSign .preserveSign .ieee).refutes value [(16, 0, 1)] 1 [[]] = false := by decide +kernel
example : (trip .bfloat .ieee .ieee .ieee .ieee).refutes value [(16, 0, 1)] 1 [[]] = false := by decide +kernel
example : (trip .bfloat .ieee .ieee .preserveSign .preserveSign).refutes value [(16, 0, 1)] 1 [[]] = false := by
  decide +kernel

/-- The program that the importer writes for `bf16`. The lowering of the pin reads the bits of the `f32` operand, so the least
    value is no counterexample. -/
def lowered : FPProgram :=
  one [.castIn .ieee .ieee .ieee .preserveSign .bfloat .single 1 0, .castIn .preserveSign .ieee .ieee .ieee .single .bfloat 2 1] [(16, 2)]
example : lowered.refutes value [(16, 0, 1)] 1 [[]] = false := by decide +kernel

/-! ## 29A10: the flush of a result is one choice for each execution -/

def least (more : List FPInst) (y : Nat) (direct : more.all FPInst.direct = true := by rfl) : FPProgram :=
  one ([.base (.det ⟨16, 0, .lit 1⟩), .castIn .ieee .ieee .ieee .preserveSign .bfloat .single 1 0] ++ more) [(32, 1), (32, y)] direct
def again : FPInst := .castIn .ieee .ieee .ieee .preserveSign .bfloat .single 2 0

theorem split : (least [] 1).Refuted (least [again] 2) :=
  FPProgram.refuted_of_refutes (z := []) (fuel := 1) (coins := [[0, 0, 1]]) (by decide +kernel)
example : (least [again] 2).refutes (least [] 1) [] 1 [[0, 1]] = false := by decide +kernel

/-! ## The open points: no answer that depends on a reading -/

/-- `flush-widened`: the `bf16` operand is a zero in one reading, and the least value in the other one. -/
theorem widened (env : FPEnv) (n : Nat) : castIn env .preserveSign .ieee .ieee .ieee .bfloat .single 1 n =
    if env.widened then 0x00010000 else 0 := by
  have nan : FPFormat.bfloat.isNaN 1 = false := by decide +kernel
  have direct : ∀ w, ¬ ViaSingle w .bfloat .single := fun _ h => absurd h.2.1 (by decide)
  cases h : env.widened <;> simp only [castIn, castAt, nan, h, direct, Bool.false_eq_true, ite_false, ite_true, Flush.output_ieee] <;>
    decide +kernel

/-- Each number in the reading of the lowering: the shift, and the output mode of `f32`. -/
theorem shifted (env : FPEnv) (h : env.widened = true) (i u o : Flush) {x : Nat} (nan : FPFormat.bfloat.isNaN x = false) (n : Nat) :
    castIn env i .ieee u o .bfloat .single x n = o.output .single (x * 65536) n := by
  simp only [castIn, nan, h, Bool.false_eq_true, ite_false, castAt_shift]

def constant (x : Nat) : FPProgram := one [.base (.det ⟨32, 1, .lit x⟩)] [(32, 1)]
def extended : FPProgram :=
  one [.base (.det ⟨16, 0, .lit 1⟩), .castIn .preserveSign .ieee .ieee .ieee .bfloat .single 1 0] [(32, 1)]
example : extended.refutes (constant 0) [] 1 [[0]] = false := by decide +kernel
example : extended.refutes (constant 0x00010000) [] 1 [[0]] = false := by decide +kernel
/-- A value that is wrong in each reading. -/
theorem no_reading : extended.Refuted (constant 0x00020000) :=
  FPProgram.refuted_of_refutes (z := []) (fuel := 1) (coins := [[0]]) (by decide +kernel)

/-- `flush-widened`: `f64` to `bf16` at the middle between the values 2 and 3, with an input flush of `f32`. One reading gives 2,
    and the lowering gives 3, or a zero if its last step obeys that mode. So these values are no counterexample, and each other
    value is one. -/
def middle (w u : Flush) : FPProgram :=
  one [.base (.det ⟨64, 0, .lit 0x37b4000000000000⟩), .castIn .ieee w u .ieee .double .bfloat 1 0] [(16, 1)]
def short (x : Nat) : FPProgram := one [.base (.det ⟨16, 1, .lit x⟩)] [(16, 1)]
example : (middle .preserveSign .ieee).refutes (short 2) [] 1 [[0]] = false := by decide +kernel
example : (middle .preserveSign .ieee).refutes (short 3) [] 1 [[0]] = false := by decide +kernel
example : (middle .preserveSign .ieee).refutes (short 0) [] 1 [[0]] = false := by decide +kernel
theorem no_middle : (middle .preserveSign .ieee).Refuted (short 4) :=
  FPProgram.refuted_of_refutes (z := []) (fuel := 1) (coins := [[0]]) (by decide +kernel)
/-- With an output flush of `f32` the lowering can give a zero, and no reading gives 3. -/
example : (middle .ieee .preserveSign).refutes (short 0) [] 1 [[0]] = false := by decide +kernel
theorem no_odd : (middle .ieee .preserveSign).Refuted (short 3) :=
  FPProgram.refuted_of_refutes (z := []) (fuel := 1) (coins := [[0]]) (by decide +kernel)

/-- The two results of the lowering have independent choices. The operand is the middle between -0 and the least negative value, and
    the environment is `denormal_fpenv(positivezero|ieee, float: preservesign)`. The lowering can keep the `f32` value and flush the
    `bf16` value to +0. So 0 is no counterexample, and also none of the other results is one. -/
def twice : FPProgram :=
  one [.base (.det ⟨64, 0, .lit 0xb790000000000000⟩), .castIn .ieee .preserveSign .preserveSign .positiveZero .double .bfloat 1 0] [(16, 1)]
example : [0x0000, 0x8000, 0x8001].map (fun y => twice.refutes (short y) [] 1 [[0]]) = [false, false, false] := by decide +kernel
theorem no_choice : twice.Refuted (short 0x8002) :=
  FPProgram.refuted_of_refutes (z := []) (fuel := 1) (coins := [[0]]) (by decide +kernel)

/-- `flush-canonicalize`: with an output flush only, the least value stays or becomes a zero. -/
def canonical : FPProgram := one [.base (.det ⟨32, 0, .lit 1⟩), .canonIn .ieee .preserveSign .single 1 0] [(32, 1)]
example : canonical.refutes (constant 1) [] 1 [[0]] = false := by decide +kernel
example : canonical.refutes (constant 0) [] 1 [[0]] = false := by decide +kernel

/-- `G_FCANONICALIZE` of `bf16` has an `f32` value in the pin, and its three steps have three choices. For 0x8001 in the
    environment `denormal_fpenv(positivezero|preservesign)` the first step can flush its result to +0, so the path can return 0.
    The direct operation cannot. -/
theorem canonical_path : ∃ env : FPEnv, ∃ n m k,
    castIn env .preserveSign .ieee .ieee .positiveZero .bfloat .single 0x8001 n = 0 ∧
      canonIn env .preserveSign .positiveZero .single 0 m = 0 ∧
      castIn env .preserveSign .ieee .ieee .positiveZero .single .bfloat 0 k = 0 ∧
      ∀ j < 4, canonIn env .preserveSign .positiveZero .bfloat 0x8001 j ≠ 0 :=
  ⟨⟨fun _ _ _ => false, fun _ => .none, true, false, false, false, false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩, 1, 0, 0, by decide +kernel⟩

/-- So no program has this instruction in a denormal mode, and no claim and no refutation is a statement about it. -/
theorem no_canonical_bfloat (p : FPProgram) {b : FPBlock} (mem : b ∈ p.blocks) (i o : Flush) (d s : Nat) :
    .canonIn i o .bfloat d s ∉ b.insts := fun h => by
  have all := List.all_eq_true.1 (List.all_eq_true.1 p.direct b mem) _ h
  exact absurd all (by simp [FPInst.direct])

/-- The theorems of the library that carry an item of the kind T. The name of the item is first. -/
def library : List (String × Lean.Name) := [
  ("29A09", ``castValue_round), ("29A09", ``FPFormat.round_nearest), ("29A09", ``FPFormat.round_even),
  ("29A09", ``half_ties), ("29A09", ``bfloat_ties), ("29A09", ``single_ties), ("29A09", ``GMIR.two_roundings),
  -- The results of a conversion in each mode are exactly the permitted ones.
  ("29A10", ``castIn_value_iff), ("29A10", ``castIn_via_iff), ("29A10.format_pairs", ``viaSingle_tie),
  ("29A10.format_pairs", ``viaSingle_two_choices), ("29A10.format_pairs", ``oddSingle_side), ("29A10", ``castAt_direct),
  ("29A10", ``castIn_nan), ("29A10", ``canonIn_nan), ("29A10", ``castAt_shift),
  ("29A10.input", ``input_boundary), ("29A10.output", ``output_boundary), ("29A10.format_pairs", ``bfloat_widened),
  -- With `ieee` modes the operations are the operations of the default environment.
  ("29A11", ``castIn_ieee), ("29A11", ``canonIn_ieee),
  -- The rules of the fold in another mode, and the condition that is false for `bf16`.
  ("29A11.changed", ``FPSim.extendIn), ("29A11.changed", ``FPSim.truncateIn), ("29A11.changed", ``Keeps.half),
  ("29A11.changed", ``not_keeps_bfloat)]

end RegionFloatModeTest

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.foldl (fun ns n c =>
    if n.getPrefix == `RegionFloatModeTest && c matches .thmInfo _ then n :: ns else ns) []
  for name in names ++ RegionFloatModeTest.library.map (·.2) do
    let some (.thmInfo _) := env.find? name | throwError "{name} is no theorem"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "{name}: unexpected axiom {ax}"
  IO.println s!"{names.length} theorems here, {RegionFloatModeTest.library.length} in the library"
