import GMIR.FPCompare
import Lean.Elab.Tactic

/-!
The condition of a value flag (Phase 2.9, C2).

A program states `nnan`, `ninf` and `nneg` with three instructions: `bad`, `nuw G_ADD bad, bad` on `i1`, and a G_SELECT with that sum
as its condition. `guard_select` says what the three instructions do: poison if `bad` is 1, else the value.

`fpGuard` puts `unlessBit` in the place of the last two and splits on its condition one time. So a proof does not split on the
classes of each value that the condition tests.
-/

namespace GMIR.FPGuard

/-- The value, or poison if the bit is 1. -/
def unlessBit {w : Nat} (bad : BitVec 1) (x : Value w) : Value w := if bad = 1#1 then .poison else x

theorem carry (c : BitVec 1) : (Overflow.eval .uadd (.val c) (.val c)).2 = .val c := by
  revert c; decide

/-- The value, or poison if the condition is 1 or poison. -/
def guarded {w : Nat} : Value 1 → Value w → Value w
  | .val bad, x => unlessBit bad x
  | .poison, _ => .poison

theorem guard_select {w : Nat} (bad : Value 1) (x y : Value w) :
    choose (requireBit (compareVal .eq (Overflow.eval .uadd bad bad).2 (.val 0#1)) (add bad bad)) x y = guarded bad y := by
  cases bad with
  | poison => rfl
  | val b =>
    rw [carry]
    have h : b = 0#1 ∨ b = 1#1 := by revert b; decide
    rcases h with rfl | rfl <;> rfl

/-- `guard_select`, with the other spelling of the constant. -/
theorem guard_select' {w : Nat} (bad : Value 1) (x y : Value w) :
    choose (requireBit (compareVal .eq (Overflow.eval .uadd bad bad).2 (.val 0)) (add bad bad)) x y = guarded bad y :=
  guard_select bad x y

theorem unlessBit_one {w : Nat} (x : Value w) : unlessBit 1#1 x = .poison := rfl
theorem unlessBit_zero {w : Nat} (x : Value w) : unlessBit 0#1 x = x := rfl

theorem or_zero (a b : BitVec 1) : (a ||| b = 0#1) = (a = 0#1 ∧ b = 0#1) := by
  revert a b; decide

theorem ofBool_zero (b : Bool) : (BitVec.ofBool b = 0#1) = (b = false) := by
  cases b <;> decide

theorem bit_cases (c : BitVec 1) : c = 1#1 ∨ c = 0#1 := by
  revert c; decide

/-- The definitions that a split makes reducible. -/
macro "fpValues" : tactic => `(tactic|
  simp only [GMIR.FPGuard.guarded, FPBits.compare, FPBits.classify, FPBits.signOp, FPBits.copySign, strict, compareVal, choose,
    resizeVal, Refines])

/-- `nneg` on G_UITOFP: a number that is not negative is the same number in both types. -/
theorem convert_signed {v w : Nat} (x : BitVec v) (h : x.slt 0#v = false) :
    (convert true (.val x) : Value w) = convert false (.val x) := by
  have m : x.msb = false := by
    rw [BitVec.slt_zero_eq_msb] at h; exact h
  simp only [convert, ite_true, Bool.false_eq_true, ite_false, BitVec.toInt_eq_toNat_of_msb m]

/-- A signed conversion refines unsigned conversion with the nonnegative promise. -/
theorem convert_nneg {v w : Nat} (a : Value v) :
    Refines (requireBit (compareVal .sge a (.val 0)) (convert false a)) (convert (w := w) true a) := by
  cases a with
  | poison => trivial
  | val x =>
    by_cases h : x.slt 0 = false
    · rw [convert_signed x h]
      simp [BitVec.slt] at h
      simp [requireBit, compareVal, choose, BitVec.sle, h]
      cases convert (w := w) false (.val x) <;> simp [Refines]
    · simp [BitVec.slt] at h
      simp [requireBit, compareVal, choose, Refines, BitVec.sle, Int.not_le.mpr h]

open Lean Elab Tactic in
/-- Split on the condition of one guard of the goal and decide the tests of constants in it, or on a selection if a guard depends on it. The goal must have a guard. -/
elab "fpGuardSplit" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if let some e := t.find? (fun e => e.isAppOfArity ``unlessBit 3 && !e.hasLooseBVars) then
    let c ← Term.exprToSyntax (e.getArg! 1)
    evalTactic (← `(tactic|
      (rcases GMIR.FPGuard.bit_cases $c with g | g <;>
        simp only [g, GMIR.FPGuard.unlessBit_one, GMIR.FPGuard.unlessBit_zero] <;> (try fpValues) <;>
        try simp (decide := true) only [GMIR.FPGuard.or_zero, GMIR.FPGuard.ofBool_zero, and_true, true_and, and_false,
          false_and] at g)))
  else if (t.find? fun e => e.isConstOf ``guarded || e.isConstOf ``unlessBit).isSome then
    let some e := t.find? (fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars) | throwError "no selection"
    let p ← Term.exprToSyntax (e.getArg! 1)
    evalTactic (← `(tactic| (rcases Classical.em $p with g | g <;> simp only [g, ite_true, ite_false] <;> try fpValues)))
  else
    throwError "no guard"

/-- Each guard of the goal. The goal must have a guard. -/
macro "fpGuard" : tactic => `(tactic| (fpGuardSplit; repeat' fpGuardSplit))

end GMIR.FPGuard
