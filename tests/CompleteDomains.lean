import GMIR.FPFold
import GMIR.FPInteger
import GMIR.FPProgram
import GMIR.FixedPoint
import GMIR.Flags
import GMIR.BitRange

/- Independent arithmetic specifications for the semantic regression suite. -/
namespace CompleteDomains
open GMIR

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private def length (n : Nat) := if n = 0 then 0 else n.log2 + 1
private def nibble (n : Nat) : Value 4 := .val (BitVec.ofNat 4 n)

theorem signalingNaNClass : FPBits.classBit (BitVec.ofNat 32 0x7f800001) = 1 := by
  fpSplit

theorem counts : ∀ x : BitVec 8,
    let n := x.toNat
    let l := nibble (8 - length n)
    let t := nibble (if n = 0 then 8 else (n &&& (256 - n)).log2)
    Count.leading.eval (.val x) = l ∧ Count.trailing.eval (.val x) = t ∧
    Count.leadingNZ.eval (.val x) = (if n = 0 then .poison else l) ∧
    Count.trailingNZ.eval (.val x) = (if n = 0 then .poison else t) ∧
    Count.sign.eval (.val x) = nibble (7 - length (min n (255 - n))) ∧
    Count.population.eval (.val x) = nibble ((List.range 8).countP n.testBit) := by
  decide +kernel

theorem truncations : ∀ x : BitVec 8,
    (SaturatingTrunc.signed.eval (.val x) : Value 4) =
      .val (BitVec.ofInt 4 (min 7 (max (-8) x.toInt))) ∧
    (SaturatingTrunc.signedToUnsigned.eval (.val x) : Value 4) =
      .val (BitVec.ofInt 4 (min 15 (max 0 x.toInt))) ∧
    (SaturatingTrunc.unsigned.eval (.val x) : Value 4) =
      .val (BitVec.ofNat 4 (min 15 x.toNat)) := by
  decide +kernel

theorem fields : ∀ (i : Fin 6) (x : BitVec 8),
    let n := x.toNat / 2 ^ i.val % 8
    bitField false i.val 3 (.val x) = .val (BitVec.ofNat 8 n) ∧
    bitField true i.val 3 (.val x) = .val (BitVec.ofInt 8 (if n < 4 then n else (n : Int) - 8)) := by
  decide +kernel

/-- The image of the rounding bit is exactly the set with error below one unit,
    including the effects of saturation and the two readings of edge overflow. -/
theorem fixed {w : Nat} (op : FixOp) (scale : Nat) (edge : Bool) (a b : BitVec w) (z : Value w)
    (hd : (op.div && readInt op.signed b == 0) = false) :
    let x := readInt op.signed a
    let y := readInt op.signed b
    let (n, d) := op.ratio scale x y
    (∃ u : BitVec 1, op.value scale edge (.val a) (.val b) (.val u) = z) ↔
      ∃ r : Int, (r * d - n).natAbs < d.natAbs ∧
        (if op.sat then Value.val (BitVec.ofInt w (min (highest w op.signed) (max (lowest w op.signed) r)))
         else if fitsIn w op.signed r then .val (BitVec.ofInt w r)
         else if edge && op.fits w scale true false x y then
           .val (BitVec.ofInt w (op.rounded scale true x y + op.rounded scale false x y - r))
         else .poison) = z := by
  have nz : (op.ratio scale (readInt op.signed a) (readInt op.signed b)).2 ≠ 0 := by
    cases h : op.div <;> simp [FixOp.ratio, h] at hd ⊢
    · have pos : (0 : Int) < 2 ^ scale := Int.pow_pos (by decide)
      omega
    · exact hd
  have bound : lowest w op.signed ≤ highest w op.signed := by
    have pos : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    have half : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    cases h : op.signed <;> simp [lowest, highest] <;> omega
  have clamp (r : Int) : min (highest w op.signed) (max (lowest w op.signed) r) =
      max (lowest w op.signed) (min r (highest w op.signed)) := by omega
  have bits (p : BitVec 1 → Prop) : (∃ u, p u) ↔ p 0 ∨ p 1 := by
    constructor
    · rintro ⟨u,h⟩
      rcases (by decide +kernel : ∀ u : BitVec 1, u = 0 ∨ u = 1) u with rfl | rfl
      · exact .inl h
      · exact .inr h
    · exact fun h => h.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
  dsimp only
  simp only [bits, within_unit nz, or_and_right, exists_or, exists_eq_left, clamp]
  have cancel (a b : Int) : a + b - a = b := by omega
  simp [cancel, FixOp.value, hd, FixOp.rounded, FixOp.fits]

theorem fixedZero {w : Nat} (op : FixOp) (scale : Nat) (edge : Bool) (a b : BitVec w)
    (h : op.div = true) (zero : readInt op.signed b = 0) (u : BitVec 1) :
    op.value scale edge (.val a) (.val b) (.val u) = .poison := by
  simp [FixOp.value, h, zero]

open FloatingFold FPBits

/-- Both binary16 and bf16 (exactly embedded in binary32) use truncation of
    the magnitude in units of the least subnormal. Infinity exceeds either range. -/
theorem conversion {v : Nat} (x : BitVec v) (w : Nat) (s : Bool) :
    let m := if inf x then 2 ^ w else units x / scale v
    let n : Int := if x.msb then -(m : Int) else m
    let y := sat w s n
    truncateFP (w := w) s (.val x) =
        (if nan x then .poison else if readInt s y = n then .val y else .poison) ∧
    saturatingInteger w s x = (if nan x then 0 else y) := by
  rw [FPConvert.truncate_eq, FPConvert.integer_eq]
  have trunc : toInt w 0 x = signed x.msb (if inf x then 2 ^ w else units x / scale v) := by
    simp [toInt, roundQuotient]
  simp only [saturatingInteger, trunc, signed, readInt, FPConvert.number]
  generalize (if x.msb then _ else _) = n
  by_cases hn : nan x = true <;> simp [hn]
  by_cases h : (if s then (sat w s n).toInt else ((sat w s n).toNat : Int)) = n <;> simp only [h, ↓reduceIte]

/-- At every integer and half-integer rounding boundary, comparisons and ties
    are the ones obtained by squaring. Includes zero, negative inputs and NaNs. -/
theorem squareRoot (f : FPFormat) (bits : BitVec 16) :
    let x := bits.toNat
    let n := 4 * (f.units x * f.one)
    ∃ p, (∀ c : Nat, (p < 2*c ↔ n < c*c) ∧ (p = 2*c ↔ n = c*c)) ∧
      f.rootExact x =
        (if f.isNaN x then none else if f.isZero x then some x else if f.sign x = 1 then none
         else if f.isInf x then some x else some (f.round false p 4)) := by
  intro x n
  refine ⟨rootProxy n, rootProxy_order n, ?_⟩
  simp [FPFormat.rootExact, FPFormat.root, FPFormat.roundSign_eq _ (by decide : 0 < 2), n]

end CompleteDomains

namespace CompleteDomains
open GMIR

/-- Widening bf16 into the upper half of binary32 preserves every class
    (including the quiet bit), the sign and the exact finite magnitude. -/
theorem bfloatDecode (x : BitVec 16) :
    let y := x.setWidth 32 <<< 16
    FPBits.classBit y = FPFormat.bfloat.classBit x.toNat ∧
    FPFormat.single.sign y.toNat = FPFormat.bfloat.sign x.toNat ∧
    FPFormat.single.units y.toNat = FPFormat.bfloat.units x.toNat * 65536 ∧
    FPFormat.single.units y.toNat / FPFormat.single.one =
      FPFormat.bfloat.units x.toNat / FPFormat.bfloat.one := by
  intro y
  have val : y.toNat = x.toNat * 65536 := by
    rw [show y = _ from FPConvert.bfloatTo_eq x, BitVec.toNat_ofNat]
    have lt := x.isLt
    omega
  have sign : FPFormat.single.sign y.toNat = FPFormat.bfloat.sign x.toNat := by
    simp only [val, FPFormat.sign, FPFormat.single, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub]
    omega
  have exp : FPFormat.single.exponent y.toNat = FPFormat.bfloat.exponent x.toNat := by
    simp only [val, FPFormat.exponent, FPFormat.single, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub]
    omega
  have frac : FPFormat.single.fraction y.toNat = FPFormat.bfloat.fraction x.toNat * 65536 := by
    simp only [val, FPFormat.fraction, FPFormat.single, FPFormat.bfloat, Nat.reducePow]
    omega
  have quiet : FPFormat.single.quietBit y.toNat = FPFormat.bfloat.quietBit x.toNat := by
    unfold FPFormat.quietBit
    rw [frac]
    change _ * 65536 / 4194304 = _ / 64
    omega
  have units : FPFormat.single.units y.toNat = FPFormat.bfloat.units x.toNat * 65536 := by
    simp only [FPFormat.units, frac, exp]
    split
    · rfl
    rw [Nat.mul_right_comm, Nat.add_mul _ _ 65536]
    rfl
  refine ⟨?_, sign, units, ?_⟩
  · rw [classBit_single]
    simp [FPFormat.classBit, exp, sign, quiet, frac, Nat.mul_eq_zero, show FPFormat.single.top = FPFormat.bfloat.top from rfl]
  · rw [units, show FPFormat.single.one = FPFormat.bfloat.one * 65536 from rfl]
    exact Nat.mul_div_mul_right _ _ (by decide)

/-- Every possible one-bit fixed point direction, for either reading and all
    widths. The definedness condition uses the same arithmetic as the value. -/
theorem fixedRuns {w : Nat} (op : FixOp) (scale : Nat) (edge : Bool)
    (a b : BitVec w) (r : BitVec 1) :
    op.runs scale edge (.val a) (.val b) (.val r) = .val 1 ↔
      ∃ x, op.value scale edge (.val a) (.val b) (.val r) = .val x := by
  have pos (n d : Int) (hd : 0 < d) : roundInt false n d ≤ roundInt true n d := by
    have h := (round_floor (n := n) hd).1
    have j := (round_ceil (n := n) hd).1
    apply Int.le_of_not_gt
    intro hn
    have := Int.mul_lt_mul_of_pos_right hn hd
    omega
  have ordered (n d : Int) (hd : d ≠ 0) : roundInt false n d ≤ roundInt true n d := by
    rcases Int.lt_or_gt_of_ne hd with h | h
    · have pair := pos (-n) (-d) (by omega)
      rwa [round_neg, round_neg] at pair
    · exact pos n d h
  rw [FixOp.runs_one]
  simp [operandInts]
  simp only [FixOp.value]
  generalize readInt op.signed a = x
  generalize readInt op.signed b = y
  by_cases trap : op.div = true ∧ y = 0
  · simp [trap.1, trap.2]
  have hd : (op.ratio scale x y).2 ≠ 0 := by
    cases h : op.div <;> simp [FixOp.ratio, h] at trap ⊢
    · have pos : (0 : Int) < 2 ^ scale := Int.pow_pos (by decide)
      omega
    · exact trap
  have le := ordered (op.ratio scale x y).1 _ hd
  change op.rounded scale false x y ≤ op.rounded scale true x y at le
  simp only [Bool.and_eq_true, beq_iff_eq, trap, ite_false, FixOp.fits, fitsIn]
  generalize (r == 1#1) = u
  cases edge <;> cases op.sat <;> cases u <;> simp <;>
    (repeat' split) <;> try grind

/-- The size must be positive. The last selected bit must exist even when
    the offset and size do not fit in their common register after addition. -/
theorem registerField {w v : Nat} (signed : Bool) (x : BitVec w) (o s : BitVec v) :
    let result := dynamicField signed (.val x) (.val o) (.val s)
    if 0 < s.toNat ∧ o.toNat + s.toNat ≤ w then
      ∃ y, result = .val y ∧ ∀ i, i < w →
        y.getLsbD i = if i < s.toNat then x.getLsbD (o.toNat + i)
                       else signed && x.getLsbD (o.toNat + s.toNat - 1)
    else result = .poison := by
  dsimp only
  split
  · have h : fieldRange w o.toNat s.toNat = true := fieldRange_iff.mpr (by omega)
    rw [dynamicField_eq _ _ _ _ h]
    exact bitField_bit _ _ _ _ h
  · apply dynamicField_out
    rw [Bool.eq_false_iff, ne_eq, fieldRange_iff]
    omega

private def checkedPair (w : Nat) (signed : Bool) (n : Int) : Value w × Value 1 :=
  let lo : Int := if signed then -(2 ^ (w-1)) else 0
  (.val (BitVec.ofInt w n), .val (BitVec.ofBool (decide (n < lo ∨ lo + 2^w ≤ n))))

/-- Compare both projections to mathematical arithmetic. The flag is the
    failure of the corresponding nuw or nsw condition. -/
theorem overflowPairs : ∀ (i : Fin 4) (x y : BitVec (i.val + 1)),
    let w := i.val + 1
    let a : Int := x.toNat
    let b : Int := y.toNat
    Overflow.uadd.eval (.val x) (.val y) = checkedPair w false (a + b) ∧
    Overflow.usub.eval (.val x) (.val y) = checkedPair w false (a - b) ∧
    Overflow.umul.eval (.val x) (.val y) = checkedPair w false (a * b) ∧
    Overflow.sadd.eval (.val x) (.val y) = checkedPair w true (x.toInt + y.toInt) ∧
    Overflow.ssub.eval (.val x) (.val y) = checkedPair w true (x.toInt - y.toInt) ∧
    Overflow.smul.eval (.val x) (.val y) = checkedPair w true (x.toInt * y.toInt) := by
  decide +kernel

/-- Division and remainder agree with quotient truncated toward zero and
    the residual on every defined operand pair of widths one through four. -/
theorem divisionPairs : ∀ (i : Fin 4) (x y : BitVec (i.val + 1)),
    let w := i.val + 1
    let q := x.toInt.tdiv y.toInt
    let u := x.toNat / y.toNat
    y.toNat ≠ 0 →
      divRem false x y = (BitVec.ofNat w u, BitVec.ofNat w (x.toNat - u * y.toNat)) ∧
      (x.toInt ≠ -(2^i.val) ∨ y.toInt ≠ -1 →
        divRem true x y = (BitVec.ofInt w q, BitVec.ofInt w (x.toInt - q * y.toInt))) := by
  decide +kernel

#print axioms registerField
#print axioms dynamicField_source
#print axioms dynamicField_offset
#print axioms dynamicField_size
#print axioms overflowPairs
#print axioms Overflow.poison
#print axioms divisionPairs
#print axioms Flags.add_nuw_iff
#print axioms Flags.add_nsw_iff
#print axioms Flags.sub_nuw_iff
#print axioms Flags.sub_nsw_iff
#print axioms Flags.mul_nuw_iff
#print axioms Flags.mul_nsw_iff
#print axioms Flags.udiv_exact_iff
#print axioms Flags.sdiv_exact_iff
#print axioms Flags.or_disjoint_iff
#print axioms Flags.trunc_nuw_iff
#print axioms Flags.trunc_nsw_iff
#print axioms Flags.zext_nneg_iff
#print axioms signalingNaNClass
#print axioms counts
#print axioms truncations
#print axioms fields
#print axioms fixed
#print axioms fixedZero
#print axioms fixedRuns
#print axioms conversion
#print axioms squareRoot
#print axioms bfloatDecode

end CompleteDomains
