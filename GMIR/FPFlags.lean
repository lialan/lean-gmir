import GMIR.FPCompare
import GMIR.FPProgram

/-!
The value flags `nnan`, `ninf`, `nneg` and `nsz` (Phase 2.9, C2, 29C08 to 29C10).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, "Fast-Math Flags":

* `nnan`: "If an argument is a nan, or the result would be a nan, it produces a poison value instead."
* `ninf`: the same for an infinity. A finite operand can give an infinite result, so the result has a test of its own.
* `nsz`: the sign of a zero operand can be flipped. That is `flipRun` of GMIR/FPFlip.lean.

`integration/float_flags.py` writes `nnan`, `ninf` and `nneg` as instructions that the model has: one bit `bad` for the
forbidden values, `nuw G_ADD bad, bad` on `i1`, and a G_SELECT with that bit as the condition. `guard_select` states
the meaning of the two last instructions. The masks of the class tests are 3 and 516 (`nan_mask`, `inf_mask`).

A flag is a promise of ONE instruction. It says nothing about the value of the operand at another use.
-/

namespace GMIR
open RegionCore

/-- `nuw G_ADD b, b` on `i1`, as `integration/region_program.py` writes it. -/
def guardExpr (b : Expr 1) : Expr 1 :=
  .requireBit (.cmp .eq (.overflow .uadd b b : Expr 1) (.lit 0#1)) (.bin .add b b)

/-- The value of a flagged instruction: poison if `bad` is 1 or poison, else the ordinary result. -/
def guarded {w : Nat} (bad : Value 1) (x : Value w) : Value w :=
  match bad with
  | .val b => if b = 1 then .poison else x
  | .poison => .poison

/-- The meaning of the instructions that stand for a value flag. -/
theorem guard_select (e : Env) (b : Expr 1) {w : Nat} (x : Expr w) :
    (Expr.select (guardExpr b) x x).eval e = guarded (b.eval e) (x.eval e) := by
  simp only [Expr.eval, guardExpr]
  cases b.eval e with
  | poison => rfl
  | val v =>
    have : v = 0 ∨ v = 1 := by revert v; decide
    rcases this with rfl | rfl
    · show choose (.val 0) (x.eval e) (x.eval e) = _
      simp [choose, guarded]
    · rfl

theorem guarded_refines {w : Nat} (bad : Value 1) (x : Value w) : Refines (guarded bad x) x := by
  cases bad with
  | poison => trivial
  | val b => simp only [guarded]; split <;> first | trivial | exact .refl _

/-! ## The masks of the class tests -/

theorem nan_mask {w : Nat} (x : BitVec w) : (FPBits.classBit x &&& 3 != 0) = decide (FPBits.classBit x ≤ 2) := by
  rcases FPBits.class_cases x with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem inf_mask {w : Nat} (x : BitVec w) :
    (FPBits.classBit x &&& 516 != 0) = (FPBits.classBit x == 4 || FPBits.classBit x == 512) := by
  rcases FPBits.class_cases x with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem isInf_class (f : FPFormat) (x : Nat) : f.isInf x = (f.classBit x == 4 || f.classBit x == 512) := by
  simp only [FPFormat.isInf, FPFormat.classBit]
  repeat' split
  all_goals simp_all

theorem classify_nan (x : BitVec 32) : FPBits.classify 3 (.val x) = .val (BitVec.ofBool (FPFormat.single.isNaN x.toNat)) := by
  rw [FPBits.classify, nan_mask, isNaN_class, ← classBit_single]

theorem classify_inf (x : BitVec 32) : FPBits.classify 516 (.val x) = .val (BitVec.ofBool (FPFormat.single.isInf x.toNat)) := by
  rw [FPBits.classify, inf_mask, isInf_class, ← classBit_single]

end GMIR
