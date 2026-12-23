import GMIR.Transfer
import Lean

/-!
Folds of operations that have a result on a range of operands only (Phase 2.7, B2 and B3).

`integration/proof.py` writes a proof with `rangeCases` and `rangeFold` for a local statement with a
bit field whose offset or size comes from a register (`dynamicField`), or with a fixed-point
multiplication with the scale zero. Both sides then become functions on natural numbers or on bits.

`rangeFold` proves a statement or fails. It cannot make a wrong statement true.
-/

namespace GMIR.RangeFolds

variable {w v : Nat}

/-- The bits of an unsigned field in the range. -/
theorem unsigned_bit (x : BitVec w) (o s i : Nat) (h : o + s ≤ w) :
    ((x >>> o).setWidth s |>.setWidth w).getLsbD i = (decide (i < s) && x.getLsbD (o + i)) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases l : i < s
  · have : i < w := by omega
    simp [l, this]
  · simp [l]

/-- The bits of a signed field in the range. Above the field they are its top bit. -/
theorem signed_bit (x : BitVec w) (o s i : Nat) (hs : 0 < s) (hi : i < w) :
    ((x >>> o).setWidth s |>.signExtend w).getLsbD i = x.getLsbD (o + min i (s - 1)) := by
  rw [BitVec.getLsbD_signExtend, BitVec.msb_setWidth, decide_eq_true hi, decide_eq_true hs,
    Bool.true_and, Bool.true_and]
  by_cases l : i < s
  · have m : min i (s - 1) = i := by omega
    simp [l, m]
  · have m : min i (s - 1) = s - 1 := by omega
    simp [l, m]

/-- An arithmetic shift reads the bit `n + i`, or the top bit. -/
theorem ashr_bit (x : BitVec w) (n i : Nat) (hi : i < w) :
    (x.sshiftRight n).getLsbD i = x.getLsbD (min (n + i) (w - 1)) := by
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases l : n + i < w
  · have m : min (n + i) (w - 1) = n + i := by omega
    have g : ¬w ≤ i := by omega
    simp [l, m, g]
  · have m : min (n + i) (w - 1) = w - 1 := by omega
    have g : ¬w ≤ i := by omega
    simp [l, m, g]

/-- A literal with the bits below `n` and no other bits. -/
theorem mask_bit {w m i : Nat} (h : 2 ^ (m + 1).log2 = m + 1) :
    (BitVec.ofNat w m).getLsbD i = (decide (i < w) && decide (i < (m + 1).log2)) := by
  have e : m = 2 ^ (m + 1).log2 - 1 := by omega
  rw [BitVec.getLsbD_ofNat]
  congr 1
  conv => lhs; rw [e]
  exact Nat.testBit_two_pow_sub_one ..

theorem fix_poison_left (op : FixOp) (n : Nat) (edge : Bool) (b : Value w) (r : Value 1) :
    op.value n edge .poison b r = .poison := by cases b <;> cases r <;> rfl

theorem fix_poison_right (op : FixOp) (n : Nat) (edge : Bool) (a : Value w) (r : Value 1) :
    op.value n edge a .poison r = .poison := by cases a <;> cases r <;> rfl

/-- A multiplication with the scale zero: no rounding direction, and the wrapped product if it fits. -/
theorem fix_zero (signed sat edge : Bool) (a b : BitVec w) (r : BitVec 1) :
    (⟨signed, false, sat⟩ : FixOp).value 0 edge (.val a) (.val b) (.val r) =
      if fitsIn w signed (readInt signed a * readInt signed b) then .val (a * b)
      else if sat then .val (BitVec.ofInt w
        (if readInt signed a * readInt signed b < lowest w signed then lowest w signed else highest w signed))
      else .poison := by
  have wrap : BitVec.ofInt w (readInt signed a * readInt signed b) = a * b := by
    cases signed
    · apply BitVec.eq_of_toNat_eq
      simp only [readInt, Bool.false_eq_true, ite_false, BitVec.toNat_mul]
      rw [← Int.natCast_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    · simp only [readInt, ite_true, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  have order : lowest w signed ≤ highest w signed :=
    Int.le_trans (readInt_bounds signed a).1 (readInt_bounds signed a).2
  rw [← wrap]
  simp only [FixOp.value, FixOp.rounded_scale_zero, FixOp.fits, fitsIn, Bool.false_and, ite_true,
    Bool.false_eq_true, ite_false]
  by_cases l : lowest w signed ≤ readInt signed a * readInt signed b <;>
    by_cases h : readInt signed a * readInt signed b ≤ highest w signed <;> cases sat <;> cases edge <;>
    simp [l, h] <;> (try congr 1) <;> (try split) <;> omega

end GMIR.RangeFolds

open Lean Elab Tactic in
/-- Split on one condition of the target. -/
elab "rangeSplit" : tactic => liftMetaTactic fun g => do
  let some (a, b) ← Meta.splitIfTarget? g | failure
  return [a.mvarId, b.mvarId]

/-- Compare two bits whose positions are terms of linear arithmetic. -/
macro "rangeBits" : tactic => `(tactic| first
  | (congr 1; omega)
  | grind)

/-- Prove one goal of a local statement after the case split on the inputs.
The short steps use `with_reducible`: without it they calculate shifts by a literal and do not end. -/
macro "rangeFold" : tactic => `(tactic| (
  simp only [GMIR.dynamicField, GMIR.fieldRange, GMIR.bitField, GMIR.shift, GMIR.add, GMIR.sub, GMIR.strict,
    GMIR.band, GMIR.bor, GMIR.bxor, GMIR.resizeVal, GMIR.compareVal, GMIR.choose, GMIR.requireBit,
    GMIR.extractBits, GMIR.insertBits, GMIR.Refines, GMIR.RangeFolds.fix_zero, GMIR.RangeFolds.fix_poison_left,
    GMIR.RangeFolds.fix_poison_right, Bool.false_eq_true,
    ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
  repeat' (first | (with_reducible trivial) | (rangeSplit <;> try dsimp only))
  all_goals try simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.zero_mod] at *
  all_goals first
    | (with_reducible trivial)
    | with_reducible rfl
    | (exfalso; omega)
    | (simp only [Int.mul_comm]; done)
    | (simp only [BitVec.mul_comm, Int.mul_comm] at *; first | done | contradiction)
    | (apply BitVec.eq_of_getLsbD_eq
       intro i hi
       try simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
       try simp (discharger := first | omega | decide) only [GMIR.RangeFolds.mask_bit, Nat.reduceAdd,
         Nat.reduceLog2, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
       simp (discharger := omega) only [GMIR.RangeFolds.unsigned_bit, GMIR.RangeFolds.signed_bit,
         GMIR.RangeFolds.ashr_bit, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
         BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
       rangeBits)))
