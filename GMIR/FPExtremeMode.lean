import GMIR.FPExtreme
import GMIR.FPMode

/-!
The eight minimum and maximum operations in a denormal mode (Phase 2.9, B3, the open point `flush-minmax`).

The sources of the pin do not agree (tests/data/float-forms.json):

* LangRef.md, "denormal_fpenv": an operation reads a subnormal operand as a zero, and it can flush a subnormal result. The text
  names no exception.
* GCNSubtarget.h and SIISelLowering.cpp: the instructions before GFX9 do not support the modes, and the flush of the result is not
  required.

`FPEnv.flushed` is the parameter. If it is true, the operation has the rules of LangRef.md. If it is false, it reads the bits and
returns them. A claim must hold for both values.
-/

namespace GMIR

/-- The choice bits: those of the operation, and one bit that flushes a subnormal result. -/
def FPExtreme.coinsIn (f : FPFormat) : Nat := FPExtreme.coins f + 1

/-- `i` is the input mode and `o` is the output mode of format `f`. -/
def extremeIn (env : FPEnv) (i o : Flush) (op : FPExtreme) (f : FPFormat) (x y n : Nat) : Nat :=
  if env.flushed then o.output f (extremeRun env op f (i.input f x) (i.input f y) n) (n / 2 ^ FPExtreme.coins f)
  else extremeRun env op f x y n

/-- The default mode is `extremeRun`, in both readings. -/
theorem extremeIn_ieee (env : FPEnv) (op : FPExtreme) (f : FPFormat) : extremeIn env .ieee .ieee op f = extremeRun env op f := by
  funext x y n
  simp only [extremeIn, Flush.input_ieee, Flush.output_ieee, ite_self]

/-- Two operands that are not subnormal, with a result that is not subnormal, have the same result in each reading. -/
theorem extremeIn_other (env : FPEnv) (i o : Flush) (op : FPExtreme) {f : FPFormat} {x y n : Nat}
    (hx : f.subnormal x = false) (hy : f.subnormal y = false) (r : f.subnormal (extremeRun env op f x y n) = false) :
    extremeIn env i o op f x y n = extremeRun env op f x y n := by
  simp only [extremeIn, Flush.input_other hx, Flush.input_other hy, Flush.output_other r, ite_self]

/-- A NaN is not subnormal. -/
theorem FPFormat.subnormal_nan {f : FPFormat} (h : f ∈ all) {x : Nat} (n : f.isNaN x = true) : f.subnormal x = false := by
  have top : f.top ≠ 0 := by clear n; revert f; decide
  simp only [isNaN, Bool.and_eq_true, beq_iff_eq] at n
  simp only [subnormal, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact .inl (by rw [n.1]; exact top)

/-- An input mode changes only a value that is not a NaN, and the result is not a NaN. -/
theorem Flush.input_nan (m : Flush) {f : FPFormat} (h : f ∈ FPFormat.all) (x : Nat) :
    f.isNaN (m.input f x) = f.isNaN x ∧ (f.isNaN x = true → m.input f x = x) := by
  cases s : f.subnormal x with
  | false => rw [Flush.input_other s]; exact ⟨rfl, fun _ => rfl⟩
  | true =>
    have n : f.isNaN x = false := by
      cases n : f.isNaN x with
      | false => rfl
      | true => rw [FPFormat.subnormal_nan h n] at s; cases s
    refine ⟨?_, fun k => by rw [n] at k; cases k⟩
    by_cases on : m = .ieee
    · rw [on, Flush.input_ieee]
    · rw [Flush.input_subnormal on s, n, Flush.zero]
      have zeros : ∀ f ∈ FPFormat.all, f.isNaN 0 = false ∧ f.isNaN (1 * 2 ^ (f.width - 1)) = false := by decide +kernel
      have b : f.sign x < 2 := Nat.mod_lt _ (by decide)
      split
      · rcases (by omega : f.sign x = 0 ∨ f.sign x = 1) with e | e <;> rw [e]
        · rw [Nat.zero_mul]; exact (zeros f h).1
        · exact (zeros f h).2
      · exact (zeros f h).1

/-- The NaN operands are the same before and after an input mode. -/
theorem FPFormat.nans_input (m : Flush) {f : FPFormat} (h : f ∈ all) : ∀ xs : List Nat, f.nans (xs.map (m.input f)) = f.nans xs
  | [] => rfl
  | x :: xs => by
    have ih := nans_input m h xs
    obtain ⟨a, b⟩ := m.input_nan h x
    simp only [nans] at ih
    cases n : f.isNaN x with
    | true => simp only [nans, List.map_cons, List.filter_cons, b n, n, ite_true, ih]
    | false => simp only [nans, List.map_cons, List.filter_cons, a, n, Bool.false_eq_true, ite_false, ih]

/-- The high bits of the number have no effect. -/
theorem extremeIn_mod (env : FPEnv) (i o : Flush) (op : FPExtreme) (f : FPFormat) (x y n : Nat) :
    extremeIn env i o op f x y (n % 2 ^ FPExtreme.coinsIn f) = extremeIn env i o op f x y n := by
  have low : ∀ a b, extremeRun env op f a b (n % 2 ^ FPExtreme.coinsIn f) = extremeRun env op f a b n := fun a b => by
    rw [← extremeRun_mod, ← extremeRun_mod env op f a b n, FPExtreme.coinsIn, Nat.pow_succ, Nat.mod_mul_right_mod]
  have bit : n % 2 ^ FPExtreme.coinsIn f / 2 ^ FPExtreme.coins f % 2 = n / 2 ^ FPExtreme.coins f % 2 := by
    rw [FPExtreme.coinsIn, Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  simp only [extremeIn, low]
  rw [o.output_mod f _ (n % _ / _), bit, ← o.output_mod]

/-- `flush-minmax`: the least subnormal value and the number 1. With an input flush, one reading gives a zero and the other one
    gives the value. Without it, the flush of the result is a permission of one reading. -/
theorem extremeIn_readings : ∀ f ∈ FPFormat.all, ∀ op ∈ [FPExtreme.minnum, .minnum_ieee, .minimum, .minimumnum],
    let env := fun flushed : Bool => (⟨fun _ _ _ => false, fun _ => none, false, false, false, false, false, false, false, flushed,
      fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩ : FPEnv)
    let run := fun flushed i o n => extremeIn (env flushed) i o op f 1 f.oneBits n
    run true .preserveSign .preserveSign 0 = 0 ∧ run false .preserveSign .preserveSign 0 = 1 ∧
      run true .ieee .preserveSign 0 = 1 ∧ run true .ieee .preserveSign (2 ^ FPExtreme.coins f) = 0 ∧
      run false .ieee .preserveSign (2 ^ FPExtreme.coins f) = 1 := by decide +kernel

end GMIR
