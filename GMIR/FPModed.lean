import GMIR.FPExtremeMode
import GMIR.FPFused

/-!
G_FADD, G_FSUB, G_FMUL, G_FDIV, G_FREM, G_FSQRT, G_FMA and the operand of G_FCMP in a denormal mode (Phase 2.9, D).

LangRef.md, "denormal_fpenv": an operation reads a subnormal operand as a zero, and it can flush a subnormal result. The flush of
a result is a permission, so it is a choice (`Flush.output`). The pin has no text that says if each instruction in the expansion of
an operation reads its operands in the mode: the expansion of G_FDIV changes the mode between its steps. `FPEnv.flushed` is thus a
parameter here too, as for the minimum and maximum operations (GMIR/FPExtremeMode.lean). If it is false, the operation reads the
bits. A claim must hold for both values.

A comparison returns no floating-point value, so it has no output mode. The importer writes `read` for each operand and then the
comparison of GMIR/FPCompare.lean. `read` returns the number that the operation reads. For a NaN it returns some NaN, and each
comparison has one result for all NaNs.

`bf16` has no meaning here (`FPWide.direct`): AMDGPULegalizerInfo.cpp calculates it in `f32`, and each step has its own flush.
-/

namespace GMIR

inductive FPModed where
  | arith (op : FPArithOp) | root | fma | read
  /-- llvm.amdgcn.div.fmas if its condition is true (`FPFormat.divFmas`). -/
  | divFmas
  deriving DecidableEq

namespace FPModed

def name : FPModed → String
  | arith op => op.name | root => "root" | fma => "fma" | read => "read" | divFmas => "divFmas"

/-- The operation of the extra payloads. -/
def key (f : FPFormat) : FPModed → String
  | arith op => arithKey op f | root => "G_FSQRT:" ++ f.name | fma => "G_FMA:" ++ f.name | read => "G_FCMP:" ++ f.name
  | divFmas => "llvm.amdgcn.div.fmas:" ++ f.name

/-- The operands of the operation. The other registers of the instruction have no effect on a value. -/
def ins : FPModed → Nat → Nat → Nat → List Nat
  | arith _, x, y, _ => [x, y] | fma, x, y, z | divFmas, x, y, z => [x, y, z] | root, x, _, _ | read, x, _, _ => [x]

/-- The number for operands that are not NaNs, or `none` for an invalid operation. -/
def number (f : FPFormat) : FPModed → Nat → Nat → Nat → Option Nat
  | arith op, x, y, _ => f.arith op x y | root, x, _, _ => f.root x | fma, x, y, z => f.fused x y z | read, x, _, _ => some x
  | divFmas, x, y, z => f.divFmas x y z

def value (o : FPModed) (f : FPFormat) (x y z : Nat) : Option Nat :=
  if (o.ins x y z).any f.isNaN then none else o.number f x y z

/-- `i` is the input mode and `o` is the output mode of the format. The bits of the choice are those of a minimum operation. -/
def run (env : FPEnv) (i o : Flush) (op : FPModed) (f : FPFormat) (x y z n : Nat) : Nat :=
  let read := fun v => if env.flushed then i.input f v else v
  match op.value f (read x) (read y) (read z) with
  | some v => o.output f v (n / 2 ^ FPExtreme.coins f)
  | none => nanResult f (env.payloads (op.key f) (op.ins x y z)) (f.nans (op.ins x y z)) (n % 2 ^ f.coins)

/-- The high bits of the number have no effect. -/
theorem run_mod (env : FPEnv) (i o : Flush) (op : FPModed) (f : FPFormat) (x y z n : Nat) :
    run env i o op f x y z (n % 2 ^ FPExtreme.coinsIn f) = run env i o op f x y z n := by
  have bit : n % 2 ^ FPExtreme.coinsIn f / 2 ^ FPExtreme.coins f % 2 = n / 2 ^ FPExtreme.coins f % 2 := by
    rw [FPExtreme.coinsIn, Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have low : n % 2 ^ FPExtreme.coinsIn f % 2 ^ f.coins = n % 2 ^ f.coins :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by simp only [FPExtreme.coinsIn, FPExtreme.coins]; omega))
  unfold run
  dsimp only
  split
  · rw [o.output_mod f _ (n % _ / _), bit, ← o.output_mod]
  · rw [low]

/-! ## The default mode -/

/-- In the default mode the operations are those of GMIR/FPArith.lean and GMIR/FPFused.lean, in both readings. -/
theorem run_arith (env : FPEnv) (op : FPArithOp) (f : FPFormat) (x y z n : Nat) :
    run env .ieee .ieee (.arith op) f x y z n = arithRun env op f x y (n % 2 ^ f.coins) := by
  simp only [run, Flush.input_ieee, Flush.output_ieee, ite_self, value, ins, number, key, arithRun, List.any_cons, List.any_nil,
    Bool.or_false]
  split <;> next e => rw [e]

theorem run_root (env : FPEnv) (f : FPFormat) (x y z n : Nat) :
    run env .ieee .ieee .root f x y z n = rootRun env f x (n % 2 ^ f.coins) := by
  simp only [run, Flush.input_ieee, Flush.output_ieee, ite_self, value, ins, number, key, rootRun, List.any_cons, List.any_nil,
    Bool.or_false]
  split <;> next e => simp only [e, FPEnv.payloads, commuted]

theorem run_fma (env : FPEnv) {f : FPFormat} (direct : f ≠ .bfloat) (x y z n : Nat) :
    run env .ieee .ieee .fma f x y z n = fmaRun env f x y z (n % 2 ^ f.coins) := by
  simp only [run, Flush.input_ieee, Flush.output_ieee, ite_self, value, ins, number, key, fmaRun, fmaValue, direct, and_false,
    ite_false, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
  split <;> next e => rw [e]

/-- `read` keeps the class of a NaN, so a comparison of its result is a comparison of the operand that the operation reads. -/
theorem run_read (env : FPEnv) (i : Flush) {f : FPFormat} (h : f ∈ FPFormat.all) (x n : Nat) :
    (f.isNaN x = true → f.isNaN (run env i .ieee .read f x x x n) = true) ∧
      (f.isNaN x = false → run env i .ieee .read f x x x n = if env.flushed then i.input f x else x) := by
  have same : f.isNaN (if env.flushed then i.input f x else x) = f.isNaN x := by
    split
    · exact (i.input_nan h x).1
    · rfl
  constructor <;> intro nan <;> simp only [run, value, ins, List.any_cons, List.any_nil, Bool.or_false, same, nan, ite_true]
  · exact (nanResult_isNaN h _ _ _).1
  · simp only [Bool.false_eq_true, ite_false, number, Flush.output_ieee]

/-! ## Values

The least subnormal value and 1, for each format with a meaning. -/

/-- One reading of the operands. -/
def reading (flushed : Bool) : FPEnv :=
  ⟨fun _ _ _ => false, fun _ => none, false, false, false, false, false, false, false, flushed, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩

/-- The input mode changes an operand, and the output mode only permits another result. `-0` has its own sign in `preservesign`. -/
theorem run_values : ∀ f ∈ [FPFormat.half, .single, .double],
    let run := fun flushed i o op x y n => run (reading flushed) i o op f x y 0 n
    let flush := 2 ^ FPExtreme.coins f
    -- `1 * 1`, for the least subnormal value and the number 1
    run true .preserveSign .ieee (.arith .mul) 1 f.oneBits 0 = 0 ∧ run false .preserveSign .ieee (.arith .mul) 1 f.oneBits 0 = 1 ∧
      run true .ieee .preserveSign (.arith .mul) 1 f.oneBits 0 = 1 ∧
      run true .ieee .preserveSign (.arith .mul) 1 f.oneBits flush = 0 ∧
      run false .ieee .preserveSign (.arith .mul) 1 f.oneBits flush = 0 ∧
      run true .preserveSign .ieee (.arith .mul) (f.zero 1 + 1) f.oneBits 0 = f.zero 1 ∧
      run true .positiveZero .ieee (.arith .mul) (f.zero 1 + 1) f.oneBits 0 = 0 ∧
      run true .preserveSign .ieee .read 1 0 0 = 0 ∧ run false .preserveSign .ieee .read 1 0 0 = 1 := by decide +kernel

end FPModed
end GMIR
