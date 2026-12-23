import GMIR.FPWideRules
import GMIR.FPRefute
import Lean.Elab.Command

/-!
G_FMA, G_FMAD and the minimum and maximum operations (Phase 2.9, 29B10 to 29B13): the items of the kind T, the open points of the
pin, and the refutation test.

The production cases are in tests/float_wide_cases.py. Each theorem without a named environment holds for each `FPEnv`.
The end of this file checks the number of theorems and their axioms.
-/

namespace RegionFusedTest
open GMIR

def one (A : List FPInst) (obs : List (Nat × Nat)) (direct : A.all FPInst.direct = true := by rfl) : FPProgram :=
  ⟨[⟨A, .ret "ret" obs⟩], rfl, by simp [FPBlock.direct, direct]⟩
def fused : FPProgram := one [.wide (.fma .single) 5 0 1 2] [(32, 5)]
def separate : FPProgram := one [.arith .mul .single 4 0 1, .arith .add .single 5 4 2] [(32, 5)]
def extreme (op : FPExtreme) : FPProgram := one [.wide (.extreme op .single) 5 0 1 1] [(32, 5)]
def constant (c : Nat) : FPProgram := one [.base (.det ⟨32, 5, .lit (BitVec.ofNat 32 c)⟩)] [(32, 5)]

/-- 1 + 2^-23, 1 - 2^-23 and -1. -/
def witness : List (Nat × Nat × Nat) := [(32, 0, 0x3f800001), (32, 1, 0x3f7ffffe), (32, 2, 0xbf800000)]
/-- A signaling NaN and 1. -/
def signaling : List (Nat × Nat × Nat) := [(32, 0, 0x7f800001), (32, 1, 0x3f800000)]
def zeros : List (Nat × Nat × Nat) := [(32, 0, 0x80000000), (32, 1, 0)]

/-! ## Refutations for each target, each choice and each reading -/

theorem fuse : separate.Refuted fused :=
  FPProgram.refuted_of_refutes (z := witness) (fuel := 1) (coins := [[0]]) (by decide +kernel)
theorem split : fused.Refuted separate :=
  FPProgram.refuted_of_refutes (z := witness) (fuel := 1) (coins := [[0, 0]]) (by decide +kernel)
theorem second_use : (one [.arith .mul .single 4 0 1, .arith .add .single 5 4 2] [(32, 4), (32, 5)]).Refuted
    (one [.arith .mul .single 4 0 1, .wide (.fma .single) 5 0 1 2] [(32, 4), (32, 5)]) :=
  FPProgram.refuted_of_refutes (z := witness) (fuel := 1) (coins := [[0, 0]]) (by decide +kernel)
theorem number_for_nan : (extreme .minimum).Refuted (extreme .minimumnum) :=
  FPProgram.refuted_of_refutes (z := signaling) (fuel := 1) (coins := [[0]]) (by decide +kernel)

/-! ## The refutation test and the rules reject a claim that depends on a reading -/

example : fused.refutes fused witness 1 [[0]] = false := by decide +kernel
example : (extreme .minnum).refutes (constant 0) zeros 1 [[]] = false := by decide +kernel
example : (extreme .minimumnum).refutes (constant 0) zeros 1 [[]] = true := by decide +kernel
example : (extreme .minnum).refutes (constant 0x7fc00000) signaling 1 [[]] = false := by decide +kernel
example : (extreme .minnum).refutes (extreme .minnum_ieee) signaling 1 [[0]] = false := by decide +kernel
example : (extreme .minimumnum).refutes (extreme .minnum) zeros 1 [[1]] = false := by decide +kernel
example : (FPWide.fma .bfloat).exact 0x3f88 0x3f88 0x2180 = none ∧ (FPWide.fma .bfloat).fixed 0x3f88 0x3f88 0x2180 0 = none ∧
    (FPWide.fma .bfloat).exact 0x4000 0x4040 0x4080 = some 0x4120 := by decide +kernel
/-- The choice 1 selects the other zero, and the bit above the bits of a NaN selects a NaN. Only some readings have them. -/
example : (FPWide.extreme .minnum .single).fixed 0x80000000 0 0 0 = some 0x80000000 ∧
    (FPWide.extreme .minnum .single).fixed 0x80000000 0 0 1 = none ∧
    (FPWide.extreme .minnum .single).fixed 0x7f800001 0x3f800000 0x3f800000 (2 ^ FPFormat.single.coins) = none := by decide +kernel

/-! ## `flush-minmax`: an operation in a denormal mode -/

def least : List (Nat × Nat × Nat) := [(32, 0, 1), (32, 1, 0x3f800000)]
def moded (op : FPExtreme) (i o : Flush) : FPProgram := one [.wide (.extremeIn i o op .single) 5 0 1 1] [(32, 5)]

/-- The least subnormal value and 1: the minimum is that value or a zero, and no other value in any reading. -/
theorem mode_wrong : (moded .minimum .preserveSign .preserveSign).Refuted (constant 2) :=
  FPProgram.refuted_of_refutes (z := least) (fuel := 1) (coins := [[]]) (by decide +kernel)
example : (moded .minimum .preserveSign .preserveSign).refutes (constant 0) least 1 [[]] = false := by decide +kernel
example : (moded .minimum .preserveSign .preserveSign).refutes (constant 1) least 1 [[]] = false := by decide +kernel
example : (moded .minimum .ieee .preserveSign).refutes (constant 0) least 1 [[]] = false := by decide +kernel
/-- With the input mode `ieee` each reading can keep the value. The choice that flushes the result is no proof of a zero. -/
example : (FPWide.extremeIn .ieee .preserveSign .minimum .single).fixed 1 0x3f800000 0x3f800000 0 = some 1 ∧
    (FPWide.extremeIn .ieee .preserveSign .minimum .single).fixed 1 0x3f800000 0x3f800000 (2 ^ FPExtreme.coins .single) = none ∧
    (FPWide.extremeIn .preserveSign .preserveSign .minimum .single).fixed 1 0x3f800000 0x3f800000 0 = none ∧
    (FPWide.extremeIn .preserveSign .preserveSign .minimum .single).exact 0x40000000 0x40000000 0x40000000 = some 0x40000000 := by
  decide +kernel

/-- The `bf16` operation goes through `f32` in the pin, so no program has it in a denormal mode. -/
theorem no_bfloat (p : FPProgram) {b : FPBlock} (mem : b ∈ p.blocks) (i o : Flush) (op : FPExtreme) (d x y z : Nat) :
    .wide (.extremeIn i o op .bfloat) d x y z ∉ b.insts := fun h => by
  have all := List.all_eq_true.1 (List.all_eq_true.1 p.direct b mem) _ h
  exact absurd all (by simp [FPInst.direct, FPWide.direct])

/-! ## 29B12.pairs: the replacements that depend on an open point

Each pair has a reading with a distinguishing input, and a reading in which the replacement is correct for all operands. So the
product gives no verdict. -/

/-- The operation `new` has a result for `x` and `y` that `old` does not have. -/
def Differs (env : FPEnv) (old new : FPExtreme) (f : FPFormat) (x y : Nat) : Prop :=
  ∃ n, ∀ k, extremeRun env old f x y k ≠ extremeRun env new f x y n

def Replaces (env : FPEnv) (old new : FPExtreme) (f : FPFormat) : Prop :=
  ∀ x y n, ∃ k, k < 2 ^ FPExtreme.coins f ∧ extremeRun env old f x y k = extremeRun env new f x y n

def reading (zeros signaling : Bool) : FPEnv := { FPEnv.none with zeros := zeros, signaling := signaling }

/-- With `signaling = false` a signaling NaN and 1 give 1, and the IEEE operation gives a NaN. -/
theorem ieee_differs : ∀ p ∈ [(FPExtreme.minnum, FPExtreme.minnum_ieee), (.maxnum, .maxnum_ieee)],
    Differs (reading false false) p.1 p.2 .single 0x7f800001 0x3f800000 := by
  intro p m
  refine ⟨0, fun k => ?_⟩
  have r : p.1.rule = .num := by revert p; decide
  have a := ((extremeRun_one (env := reading false false) (op := p.1) (f := .single) (m := 0x7f800001) (v := 0x3f800000)
    (by decide +kernel) (by decide +kernel) k).2.2 r rfl).1
  rw [a]
  clear a r
  revert p
  decide +kernel

/-- With `zeros = true`, `minnum` can return +0 for -0 and +0, and `minimumnum` cannot. -/
theorem num_differs : ∀ p ∈ [(FPExtreme.minimumnum, FPExtreme.minnum), (.maximumnum, .maxnum)],
    Differs (reading true false) p.1 p.2 .single 0x80000000 0 := by
  intro p m
  refine ⟨1, fun k => ?_⟩
  have r : p.1.rule = .num → (FPFormat.single.isZero 0x80000000 && FPFormat.single.isZero 0) = false := by revert p; decide
  rw [extremeRun_numbers (reading true false) p.1 .single (by decide +kernel) (by decide +kernel) r k]
  clear r
  revert p
  decide +kernel

/-- With `signaling = true` and ordered zeros, the text of LangRef.md, `minnum` can return a NaN for a signaling NaN and 1, and
    `minimumnum` returns 1. -/
theorem num_differs_ordered : ∀ p ∈ [(FPExtreme.minimumnum, FPExtreme.minnum), (.maximumnum, .maxnum)],
    Differs (reading false true) p.1 p.2 .single 0x7f800001 0x3f800000 := by
  intro p m
  refine ⟨2 ^ FPFormat.single.coins, fun k => ?_⟩
  have r : p.1.rule = .number := by revert p; decide
  have a := ((extremeRun_one (env := reading false true) (op := p.1) (f := .single) (m := 0x7f800001) (v := 0x3f800000)
    (by decide +kernel) (by decide +kernel) k).1 r).1
  rw [a]
  clear a r
  revert p
  decide +kernel

private theorem quieted {f : FPFormat} {e : Nat → Bool} {xs : List (Nat × Nat)} {r : Nat}
    (a : NaNAllowed f e (xs.map fun i => (1, i.2)) r) : NaNAllowed f e xs r := by
  have back : ∀ {q p}, (q, p) ∈ xs.map (fun i => (1, i.2)) → q = 1 ∧ ∃ q', (q', p) ∈ xs := by
    intro q p m
    obtain ⟨⟨a, b⟩, mem, e⟩ := List.mem_map.1 m
    cases e
    exact ⟨rfl, a, mem⟩
  cases a with
  | preferred s => exact .preferred s
  | quieting s m => obtain ⟨_, q, m⟩ := back m; exact .quieting s m
  | unchanged s m n => obtain ⟨rfl, q, m⟩ := back m; exact .quieting s m
  | extra s l t => exact .extra s l t

/-- With `signaling = true` the results of the IEEE operation are results of `minnum`, for all operands. -/
theorem ieee_replaces (z : Bool) {f : FPFormat} (h : f ∈ FPFormat.all) :
    ∀ p ∈ [(FPExtreme.minnum, FPExtreme.minnum_ieee), (.maxnum, .maxnum_ieee)], Replaces (reading z true) p.1 p.2 f := by
  intro p m x y n
  obtain ⟨old, new⟩ := p
  have rules : old.rule = .num ∧ new.rule = .ieee ∧ old.isMax = new.isMax := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have empty : ∀ op : FPExtreme, op.extra (reading z true) f [x, y] = fun _ => false := fun _ => rfl
  have pos : 0 < 2 ^ FPExtreme.coins f := Nat.two_pow_pos _
  have zero : (0 % 2 == 1) = false := rfl
  have size : 2 ^ f.coins = 2 ^ (f.frac - 1) * 8 ∧ 2 ≤ 2 ^ (f.frac - 1) := by
    clear empty pos; revert f; decide
  -- A NaN of the IEEE operation is a permitted NaN for the operands themselves.
  have nan : ∃ k, k < 2 ^ f.coins ∧ nanResult f (fun _ => false) (f.nans [x, y]) k =
      nanResult f (fun _ => false) ((f.nans [x, y]).map fun i => (1, i.2)) (n % 2 ^ f.coins) := by
    rw [size.1]
    exact (nanAllowed_iff (Nat.le_trans (f.nans_le x y) size.2)).1 (quieted (nanResult_allowed ..))
  obtain ⟨k, lt, e⟩ := nan
  -- The bit above the bits of a NaN selects the NaN.
  have high : 2 ^ f.coins + k < 2 ^ FPExtreme.coins f := by rw [FPExtreme.coins, Nat.pow_succ]; omega
  have low : (2 ^ f.coins + k) % 2 ^ f.coins = k := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt lt]
  have bit : ((2 ^ f.coins + k) / 2 ^ f.coins % 2 == 1) = true := by
    rw [Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lt]; rfl
  have on : (reading z true).signaling = true := rfl
  cases nx : f.isNaN x <;> cases ny : f.isNaN y
  · refine ⟨0, pos, ?_⟩
    simp only [extremeRun, nx, ny, rules, zero, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]
  · by_cases q : f.quietBit y = 1
    · refine ⟨0, pos, ?_⟩
      simp only [extremeRun, nx, ny, rules, q, Bool.false_eq_true, ite_false, ite_true]
    · refine ⟨_, high, ?_⟩
      simp only [extremeRun, nx, ny, rules, q, empty, low, bit, on, Bool.and_self, Bool.false_eq_true, ite_false, ite_true, e, reduceCtorEq]
  · by_cases q : f.quietBit x = 1
    · refine ⟨0, pos, ?_⟩
      simp only [extremeRun, nx, ny, rules, q, Bool.false_eq_true, ite_false, ite_true]
    · refine ⟨_, high, ?_⟩
      simp only [extremeRun, nx, ny, rules, q, empty, low, bit, on, Bool.and_self, Bool.false_eq_true, ite_false, ite_true, e, reduceCtorEq]
  · refine ⟨_, high, ?_⟩
    simp only [extremeRun, nx, ny, rules, empty, low, ite_true, ite_false, e, reduceCtorEq]

/-- With ordered zeros and a number for a signaling NaN, `minnum` is `minimumnum`, for all operands. No source of the pin has the two
    rules together: GenericOpcodes.td has the number and either zero (`num_differs`), and LangRef.md has ordered zeros and a NaN or
    the number (`num_differs_ordered`). The two parameters are independent, so this is one of the readings, and there is no verdict. -/
theorem num_replaces (f : FPFormat) :
    ∀ p ∈ [(FPExtreme.minimumnum, FPExtreme.minnum), (.maximumnum, .maxnum)], Replaces (reading false false) p.1 p.2 f := by
  intro p m x y n
  obtain ⟨old, new⟩ := p
  have rules : old.rule = .number ∧ new.rule = .num ∧ old.isMax = new.isMax := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have empty : ∀ op : FPExtreme, op.extra (reading false false) f [x, y] = fun _ => false := fun _ => rfl
  have off : (reading false false).signaling = false ∧ (reading false false).zeros = false := ⟨rfl, rfl⟩
  refine ⟨n % 2 ^ FPExtreme.coins f, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  rw [extremeRun_mod]
  cases nx : f.isNaN x <;> cases ny : f.isNaN y <;>
    simp only [extremeRun, nx, ny, rules, empty, off, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, ite_self, reduceCtorEq]

/-- The theorems of the library that carry an item of the kind T. The name of the item is first. -/
def library : List (String × Lean.Name) := [
  -- The exact operands of 29B10 in f32, f16 and f64. One rounding and two.
  ("29B10", ``FPFormat.fused_values), ("29B10", ``FPFormat.overflow_values), ("29B10", ``FPFormat.fused_mul), ("29B10", ``FPFormat.fused_add),
  -- G_FMAD has exactly the results of G_FMUL and then G_FADD, as values and as the two sites of the importer.
  ("29B11.fmad", ``fmadRun_iff), ("29B11.fmad", ``fmad_steps), ("29B11.equal", ``FPFormat.equal_values),
  ("29B11.bf16", ``FPFormat.bfloat_values), ("29B11", ``fmaRun_nan_iff),
  -- The result has the least or the greatest value, and the order of the zeros.
  ("29B12", ``FPFormat.pick_units), ("29B12.zeros", ``FPFormat.pick_zeros), ("29B12.equal", ``FPFormat.pick_self),
  ("29B12.equal", ``extremeRun_numbers), ("29B12.one_nan", ``extremeRun_one), ("29B12.snan", ``extremeRun_ieee_quiet),
  ("29B12.snan", ``extremeRun_nan_iff), ("29B12.two_nans", ``extremeRun_both_iff), ("29B12.two_nans", ``extremeRun_isNaN),
  ("29B12.refinement", ``relax_results), ("29B12.equal", ``extremeRun_self),
  -- `flush-minmax`: the two readings, and the refinement in a denormal mode.
  ("flush-minmax", ``extremeIn_readings), ("flush-minmax", ``extremeIn_ieee), ("flush-minmax", ``extremeIn_other),
  ("flush-minmax", ``extremeIn_mod), ("flush-minmax", ``relaxIn_results),
  -- Each result of each environment is in the list that a proof and a refutation use.
  ("29B10", ``FPWide.run_outcome), ("29B10", ``FPWide.outcomes_every),
  -- The rules of a composition.
  ("rule", ``FPSim.site₃), ("rule", ``FPSim.twin₃), ("rule", ``FPSim.constant₃), ("rule", ``FPSim.newConstant₂),
  ("rule", ``FPSim.newConstant₃), ("rule", ``FPSim.relax₃), ("rule", ``FPSim.relaxIn₃), ("rule", ``FPSim.same₃), ("rule", ``FPSim.keep₃),
  ("rule", ``FPSim.old₃), ("rule", ``FPSim.new₃)]

end RegionFusedTest

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.foldl (fun ns n c =>
    if n.getPrefix == `RegionFusedTest && c matches .thmInfo _ then n :: ns else ns) []
  for name in names ++ RegionFusedTest.library.map (·.2) do
    let some (.thmInfo _) := env.find? name | throwError "{name} is no theorem"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "{name}: unexpected axiom {ax}"
  -- A lost theorem is an error.
  unless (names.length, RegionFusedTest.library.length) = (11, 38) do
    throwError "{names.length} theorems here and {RegionFusedTest.library.length} in the library"
  IO.println s!"{names.length} theorems here, {RegionFusedTest.library.length} in the library"
