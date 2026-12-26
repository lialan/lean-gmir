import GMIR.ChoiceGhost
import GMIR.FPFlagRules
import GMIR.FPGuard
import GMIR.FPRefute
import Lean.Elab.Command

/-!
The fast-math flags (Phase 2.9, 29C08 to 29C15): the theorems of the kind T, the limits of each flag, and the refutation test.

The production cases are in tests/fastmath_cases.py. `integration/float_flags.py` writes the instructions that stand for a flag.
The end of this file checks the number of theorems and their axioms.
-/

namespace RegionFastMathTest
open GMIR

def one (A : List FPInst) (obs : List (Nat × Nat)) (direct : A.all FPInst.direct = true := by rfl) : FPProgram :=
  ⟨[⟨A, .ret "ret" obs⟩], rfl, by simp [FPBlock.direct, direct]⟩

/-! ## 29C10: `nsz` changes the sign of a zero, and nothing else -/

theorem flip_results (f : FPFormat) (x n : Nat) : flipRun f x n = x ∨ f.isZero x = true ∧ flipRun f x n = f.zero (1 - f.sign x) := by
  simp only [flipRun]
  cases h : f.isZero x with
  | false => exact .inl rfl
  | true =>
    cases n % 2 == 1 with
    | false => exact .inl rfl
    | true => exact .inr ⟨rfl, rfl⟩

example : flipRun .single 0x80000000 1 = 0 ∧ flipRun .single 0 1 = 0x80000000 ∧ flipRun .single 0x7f800001 1 = 0x7f800001 ∧
    flipRun .single 0xff800000 1 = 0xff800000 ∧ flipRun .single 1 1 = 1 := by decide +kernel

/-- a + +0 for a = -0: with the flag the result can be -0. -/
def sum (flag : Bool) (obs : List (Nat × Nat)) : FPProgram :=
  if flag then one [.mark (.flip .single) 4 0, .mark (.flip .single) 5 1, .arith .add .single 6 4 5] obs
  else one [.arith .add .single 6 0 1] obs
def same : FPProgram := one [] [(32, 0)]
def zeros : List (Nat × Nat × Nat) := [(32, 0, 0x80000000), (32, 1, 0)]

theorem plus_zero : (sum false [(32, 6)]).Refuted same :=
  FPProgram.refuted_of_refutes (z := zeros) (fuel := 1) (coins := [[]]) (by decide +kernel)
example : (sum true [(32, 6)]).refutes same zeros 1 [[]] = false := by decide +kernel
/-- The two uses of one result have one sign, so +0 and -0 together are no result. -/
theorem two_signs : (sum true [(32, 6), (32, 6)]).Refuted (one [] [(32, 0), (32, 1)]) :=
  FPProgram.refuted_of_refutes (z := zeros) (fuel := 1) (coins := [[]]) (by decide +kernel)

/-- The class tests and selects emitted by Expansion.extreme. The ordinary value includes the
    original NaN choice. The pick is made once, before any uses of the destination. -/
def extremeChoice (f : FPFormat) (max pick : Bool) (x y : Nat) (ordered : Value f.width) : Value f.width :=
  let test (mask v : Nat) : Value 1 := .val (BitVec.ofBool (f.classBit v &&& mask != 0))
  let both := band (test 96 x) (test 96 y)
  let other := choose (test (if max then 32 else 64) x) (.val (BitVec.ofNat _ x)) (.val (BitVec.ofNat _ y))
  choose (.val (BitVec.ofBool pick)) (choose both other ordered) ordered

/-- A single zero, a nonzero or a NaN preserves the entire ordered computation. -/
theorem extreme_other (f : FPFormat) (max pick : Bool) (x y : Nat) (ordered : Value f.width)
    (h : (f.isZero x && f.isZero y) = false) : extremeChoice f max pick x y ordered = ordered := by
  have off (v : Nat) (nz : f.isZero v = false) : (f.classBit v &&& 96 != 0) = false := by
    unfold FPFormat.isZero at nz
    unfold FPFormat.classBit
    dsimp only
    repeat' split
    all_goals first | rfl | simp_all
  dsimp only [extremeChoice]
  cases a : f.isZero x with
  | false => rw [off x a]; cases (f.classBit y &&& 96 != 0) <;> cases pick <;> rfl
  | true =>
    have b : f.isZero y = false := by simpa [a] using h
    rw [off y b]; cases (f.classBit x &&& 96 != 0) <;> cases pick <;> rfl

/-- Both signs in both positions, including equal signs. The two picks give exactly the
    ordered and reverse-ordered operands of the ordinary number comparison. -/
theorem extreme_zeros : ∀ f ∈ FPFormat.all, ∀ max pick : Bool, ∀ x ∈ [0, f.zero 1], ∀ y ∈ [0, f.zero 1],
    extremeChoice f max pick x y (.val (BitVec.ofNat _ (f.pick max x y))) =
      .val (BitVec.ofNat _ (f.pick (max != pick) x y)) := by decide +kernel

/-! ## 29C11 to 29C15: a licence -/

def licence (flags : List FPPermit) : Licence := ⟨"G_FADD", flags⟩

/-- A new instruction can lose a flag. It cannot have another flag or another operation. -/
example : (licence [.contract, .reassoc]).covers (licence [.contract]) = true ∧
    (licence [.contract]).covers (licence [.contract, .reassoc]) = false ∧
    (licence [.contract]).covers ⟨"G_FMUL", [.contract]⟩ = false := by decide

/-- 29C15.no_union: an environment in which the flag that only the new side has gives another value. -/
theorem no_union : ∃ env : FPEnv, ∃ n, ∀ k, holeRun env (licence [.contract]) 0 k ≠ holeRun env (licence [.contract, .reassoc]) 0 n := by
  let env : FPEnv := { FPEnv.none with passive := fun p _ x _ => if p = .reassoc then 1 else x }
  have old : ∀ k, holeRun env (licence [.contract]) 0 k = 0 := by
    intro k
    simp only [holeRun, licence]
    by_cases m : FPPermit.ofChoice (k / 2) ∈ [FPPermit.contract]
    · rw [List.mem_singleton.1 m]
      simp [env]
    · simp [m]
  exact ⟨env, 3, fun k => by rw [old k]; decide⟩

/-! ## 29C11 to 29C15: a rewrite without a rule

Two of them have one set of results only if the texts, the ordinary values and the operands are equal. -/

def quotient (text : String) : FPRewrite := ⟨[.arcp], text, .single⟩

/-- 0 / 1 and 0 / 2^-128 have one ordinary value and one text. An environment separates them by the operand. -/
theorem another_operand : ∃ env : FPEnv, ∃ n, ∀ k,
    (quotient "q").run env 0 0 0x3f800000 k ≠ (quotient "q").run env 0 0 0x00200000 n := by
  let env : FPEnv := { FPEnv.none with active := fun _ _ values _ => if values = [0, 0, 0x00200000] then 1 else 0 }
  have old : ∀ k, (quotient "q").run env 0 0 0x3f800000 k = 0 := fun k => by simp [FPRewrite.run, env]
  exact ⟨env, 2, fun k => by rw [old k]; decide⟩

/-- Another constant, another flag or two operands in one register give another text. -/
theorem another_text : ∃ env : FPEnv, ∃ n, ∀ k, (quotient "q").run env 0 1 2 k ≠ (quotient "r").run env 0 1 2 n := by
  let env : FPEnv := { FPEnv.none with active := fun _ text _ _ => if text = "r" then 1 else 0 }
  have old : ∀ k, (quotient "q").run env 0 1 2 k = 0 := fun k => by simp [FPRewrite.run, env, quotient]
  exact ⟨env, 2, fun k => by rw [old k]; decide⟩

def marked (flags : List FPPermit) : FPProgram := one [.arith .add .single 4 0 1, .mark (.hole (licence flags) .single) 5 4] [(32, 5)]
def rewritten : FPProgram :=
  one [.arith .add .single 4 0 1, .rewrite ⟨[.afn], "s", .single⟩ 5 4 0 1, .base (.pick 1 6),
    .base (.det ⟨32, 7, .select (.input 6) (.input 5) (.input 4)⟩)] [(32, 7)]
def wrong : FPProgram := one [.base (.det ⟨32, 5, .lit 7⟩)] [(32, 5)]
def numbers : List (Nat × Nat × Nat) := [(32, 0, 0x3f800000), (32, 1, 0x40000000)]

/-- 29C11.removed: the flag on one instruction alone is no reason for another value. -/
theorem alone : (marked [.contract]).Refuted wrong :=
  FPProgram.refuted_of_refutes (z := numbers) (fuel := 1) (coins := [[]]) (by decide +kernel)
/-- 29C13.beyond and 29C14.beyond: no refutation if a flag permits a rewrite that the model does not know. -/
example : rewritten.refutes wrong numbers 1 [[]] = false := by decide +kernel
/-- The new side selects the ordinary value with the choice 0. With the other choice it has no known value. -/
example : wrong.refutes rewritten numbers 1 [[0, 0, 0, 0]] = true ∧ wrong.refutes rewritten numbers 1 [[0, 0, 1, 0]] = false := by decide +kernel

/-! ## 29C08 and 29C09: the condition of a value flag -/

open FPGuard in
/-- `bad`, `nuw G_ADD bad, bad` on `i1` and a G_SELECT are poison if `bad` is 1 or poison, and the value otherwise. -/
theorem guard {w : Nat} (x : Value w) :
    guarded (.val 1#1) x = .poison ∧ guarded (.val 0#1) x = x ∧ guarded .poison x = .poison := ⟨rfl, rfl, rfl⟩

/-- The class bits of `nnan` (3) and `ninf` (516): the NaNs, and the infinities. -/
example : ([0x7f800001, 0x7fc00000, 0xffc00000, 0x7f800000, 0xff800000, 0x7f7fffff, 0].map fun x =>
      (((FPBits.classify 3 (.val (BitVec.ofNat 32 x))) == .val 1#1), (FPBits.classify 516 (.val (BitVec.ofNat 32 x))) == .val 1#1)) =
    [(true, false), (true, false), (true, false), (false, true), (false, true), (false, false), (false, false)] := by decide +kernel

/-! ## The library -/

/-- Each theorem of the library that an item of the ledger uses. -/
def library : List (String × Lean.Name) := [
  -- The results of a mark, and the rule for a flag that both sides have.
  ("29C10", ``flipRun_other), ("29C10", ``flipRun_even), ("29C11", ``holeRun_even), ("29C11", ``holeRun_idle),
  ("29C15.no_union", ``holeRun_covers), ("29C15.no_union", ``FPMark.covers_run), ("29C15", ``FPSim.mark),
  ("29C15.fast", ``FPSim.rewrite), ("29C11.kept", ``FPSim.oldRewrite), ("29C15", ``FPSim.newRewrite),
  -- One result of each choice of the old side.
  ("rule", ``FPInst.choose_run), ("rule", ``FPProgram.choose_step), ("rule", ``FPProgram.choose_refines), ("rule", ``FPProgram.Refines.chosen),
  ("29C10", ``FPSim.constantMark), ("rule", ``FPSim.newMark), ("rule", ``FPSim.arm), ("rule", ``FPSim.arms),
  -- The condition of a value flag.
  ("29C08", ``FPGuard.guard_select), ("29C08", ``FPGuard.guard_select'), ("29C15.fast", ``FPGuard.convert_signed),
  ("29C09.legal", ``Rel.omits_set), ("29C09.legal", ``Runs.set_unused), ("29C09.legal", ``ChoicesSim.ghost),
  -- A refutation is about each environment without a flag of a later pass.
  ("refutation", ``FPEnv.none_idle), ("refutation", ``markAlts_ok), ("refutation", ``symArm_ok), ("refutation", ``FPProgram.refuted_of_refutes)]

end RegionFastMathTest

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.foldl (fun ns n c =>
    if n.getPrefix == `RegionFastMathTest && c matches .thmInfo _ then n :: ns else ns) []
  for name in names ++ RegionFastMathTest.library.map (·.2) do
    let some (.thmInfo _) := env.find? name | throwError "{name} is no theorem"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "{name}: unexpected axiom {ax}"
  -- A lost theorem is an error.
  unless (names.length, RegionFastMathTest.library.length) = (10, 28) do
    throwError "{names.length} theorems here and {RegionFastMathTest.library.length} in the library"
  IO.println s!"{names.length} theorems here, {RegionFastMathTest.library.length} in the library"
