import GMIR.Transfer
import Lean

/-!
Folds between scalar integer operations and simpler operations (Phase 2.7, 27B01).

The strategy `scalars` of `integration/families/fields.py` writes a proof with `scalarFold` for a small local statement that the earlier
strategies leave open. The tactic changes both sides to linear arithmetic on natural numbers, or
compares them bit by bit.

`scalarFold` proves a statement or fails. It cannot make a wrong statement true.
-/

namespace GMIR.ScalarFolds

variable {w : Nat}

/-- Undo a signed no-wrap addition. The inverse must exist as a signed
    integer, since negating the minimum integer wraps at the same width. -/
theorem cancelSignedAdd (x : Value w) (a b : BitVec w)
    (h : a.toInt + b.toInt = 0) :
    Overflow.sadd.eval
      (requireBit (compareVal .eq (Overflow.sadd.eval x (.val a)).2 (.val 0#1)) (add x (.val a)))
      (.val b) =
    if (Overflow.sadd.eval x (.val a)).2 = .val 0 then (x, .val 0) else (.poison, .poison) := by
  cases x with
  | poison => rfl
  | val x =>
    have hab : a + b = 0#w := by
      have H := congrArg (BitVec.ofInt w) h
      simpa [BitVec.ofInt_add] using H
    by_cases ho : x.saddOverflow a
    · simp [ho, Overflow.eval, requireBit, compareVal, choose, BitVec.ofBool, strict]
    · have hz : (x + a).saddOverflow b = false := by
        have hl := x.le_toInt
        have hu := BitVec.toInt_lt (x := x)
        simp only [BitVec.saddOverflow, BitVec.toInt_add_of_not_saddOverflow ho,
          Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp [ho, hz, Overflow.eval, requireBit, compareVal, choose, BitVec.ofBool,
        add, strict, BitVec.add_assoc, hab]

theorem val_ite (p : Prop) [Decidable p] (a b : BitVec w) :
    (if p then Value.val a else .val b) = .val (if p then a else b) := by split <;> rfl

theorem bit_iff (b : Bool) : BitVec.ofBool b = 1 ↔ b = true := by cases b <;> decide

theorem byte16 : (255#16) = (BitVec.allOnes 8).setWidth 16 := rfl
theorem byte32 : (255#32) = (BitVec.allOnes 8).setWidth 32 := rfl
theorem byte64 : (255#64) = (BitVec.allOnes 8).setWidth 64 := rfl

/-- Simplification can leave a bit of the literal mask. -/
theorem low16 {i : Nat} (h : i < 8) (hi : i < 16) : (255#16)[i] = true := by
  rw [← BitVec.getLsbD_eq_getElem]
  exact (by decide : ∀ i, i < 8 → (255#16).getLsbD i = true) i h
theorem low32 {i : Nat} (h : i < 8) (hi : i < 32) : (255#32)[i] = true := by
  rw [← BitVec.getLsbD_eq_getElem]
  exact (by decide : ∀ i, i < 8 → (255#32).getLsbD i = true) i h
theorem low64 {i : Nat} (h : i < 8) (hi : i < 64) : (255#64)[i] = true := by
  rw [← BitVec.getLsbD_eq_getElem]
  exact (by decide : ∀ i, i < 8 → (255#64).getLsbD i = true) i h

theorem range2 : List.range 2 = [0, 1] := rfl
theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl
theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

/-- The signed high product is the high half of the product in 64 bits. -/
theorem smulh_wide (x y : BitVec 32) :
    BitVec.ofInt 32 (x.toInt * y.toInt / 2 ^ 32) =
      ((x.signExtend 64 * y.signExtend 64) >>> 32).setWidth 32 := by
  rw [BitVec.signExtend, BitVec.signExtend, ← BitVec.ofInt_mul]
  generalize x.toInt * y.toInt = p
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

end GMIR.ScalarFolds

open Lean Elab Tactic in
/-- Split on one condition of the target. -/
elab "scalarSplit" : tactic => liftMetaTactic fun g => do
  let some (a, b) ← Meta.splitIfTarget? g | failure
  return [a.mvarId, b.mvarId]

/-- Compare the two values as natural numbers. -/
macro "scalarArith" : tactic => `(tactic| (
  simp only [GMIR.sat, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, decide_eq_true_eq, ite_true, ite_false,
    Bool.false_eq_true]
  repeat' (scalarSplit <;> try simp only [ite_true, ite_false, Bool.false_eq_true])
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_setWidth] at *
    omega))

/-- Compare the first byte, and then the bits above it. -/
macro "scalarBytes" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [GMIR.ScalarFolds.range2, GMIR.ScalarFolds.range4, GMIR.ScalarFolds.range8, List.foldl_cons,
    List.foldl_nil, GMIR.ScalarFolds.byte16, GMIR.ScalarFolds.byte32, GMIR.ScalarFolds.byte64,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 8
  · simp [h, hi]
    try (intro _; first | exact GMIR.ScalarFolds.low16 h _ | exact GMIR.ScalarFolds.low32 h _ | exact GMIR.ScalarFolds.low64 h _)
  · simp [h]
    try (apply BitVec.getLsbD_of_ge; omega)))

/-- Compare the two values bit by bit. -/
macro "scalarBits" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_reverse, BitVec.getMsbD, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  try grind))

/-- Prove one goal with `G_EXTRACT` or `G_INSERT` bit by bit. It is separate from `scalarFold`, because the
alternatives there can use all the time before the last one starts. -/
macro "insertFold" : tactic => `(tactic| first
  | trivial
  | (simp only [GMIR.extractBits, GMIR.insertBits, GMIR.resizeVal, GMIR.shift, GMIR.band, GMIR.bor, GMIR.bxor,
      GMIR.strict, GMIR.Refines, Bool.false_eq_true, ite_false]
     apply BitVec.eq_of_getLsbD_eq
     intro i hi
     simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
       BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, BitVec.getLsbD_xor]
     grind))

/-- Prove one goal of a local statement after the case split on the inputs. -/
macro "scalarFold" : tactic => `(tactic| first
  | trivial
  | (simp only [GMIR.strict, GMIR.add, GMIR.sub, GMIR.band, GMIR.bor, GMIR.bxor, GMIR.absVal, GMIR.compareVal,
      GMIR.resizeVal, GMIR.choose, GMIR.shift, GMIR.rotate, GMIR.funnel, GMIR.reverseVal, GMIR.Count.eval,
      GMIR.extractBits, GMIR.ScalarFolds.val_ite, GMIR.ScalarFolds.bit_iff, GMIR.Refines, Bool.false_eq_true,
      ite_true, ite_false, BitVec.reduceToNat, Nat.reduceLT, Nat.reduceMod, Nat.reduceSub, Nat.reduceDiv,
      BitVec.ctz_eq_reverse_clz, BitVec.reverse_reverse_eq, BitVec.cpop_reverse]; done)
  | (simp only [GMIR.strict, GMIR.add, GMIR.sub, GMIR.band, GMIR.bor, GMIR.bxor, GMIR.absVal, GMIR.compareVal,
      GMIR.resizeVal, GMIR.choose, GMIR.shift, GMIR.rotate, GMIR.funnel, GMIR.reverseVal, GMIR.Count.eval,
      GMIR.extractBits, GMIR.ScalarFolds.val_ite, GMIR.ScalarFolds.bit_iff, GMIR.Refines, Bool.false_eq_true,
      ite_true, ite_false, BitVec.reduceToNat, Nat.reduceLT, Nat.reduceMod, Nat.reduceSub, Nat.reduceDiv]
     first
     | exact GMIR.ScalarFolds.smulh_wide _ _
     | exact (GMIR.ScalarFolds.smulh_wide _ _).symm
     | (scalarArith; done)
     | (scalarBytes; done)
     | (scalarBits; done)))
