import GMIR.Float
import GMIR.Joint
import GMIR.MaskFolds
import GMIR.Quote
/- Reconstruct kernel proofs for scalar candidates outside the fixed registry. -/
open Lean GMIR

open Lean.Elab Lean.Meta

private theorem unsignedRemainder {w : Nat} (x y : BitVec w) :
    x - (x / y) * y = x % y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.mul_comm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_udiv]
  rw [Nat.add_mod_mod, Nat.mod_add_div, BitVec.toNat_mod_cancel]

private theorem signedRemainder {w : Nat} (x y : BitVec w) :
    x - x.sdiv y * y = x.srem y := by
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases x.msb <;> cases y.msb <;>
    simp only [← unsignedRemainder, BitVec.neg_mul, BitVec.mul_neg, BitVec.neg_add,
      BitVec.neg_neg, BitVec.sub_eq_add_neg] <;> rfl

theorem carryLt {w : Nat} (x y : Value w) :
    compareVal .ult (Op.add.eval x y) x = (Overflow.uadd.eval x y).2 := by
  cases x <;> cases y <;> try rfl
  rename_i a b
  exact congrArg Value.val (show BitVec.ofBool ((a+b).ult a) =
    BitVec.ofBool (a.uaddOverflow b) from (sumAndCarry a b).2)

theorem umulhOne {w : Nat} (a : Value w) (h : 0 < w) (ha : (a != .poison) = true) :
    Op.umulh.eval a (.val 1#w) = .val 0 := by
  cases a with
  | poison => contradiction
  | val x =>
    simp [Op.eval, strict, BitVec.toNat_one h, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x.isLt]

theorem unsignedSatNat {w a : Nat} (h : 0 < w) :
    (sat w false a).toNat = min a (2^w - 1) := by
  have he : 2 * (2 : Int)^(w-1) = 2^w := by
    rw [← Int.pow_succ', Nat.sub_add_cancel h]
  simp [sat, he, BitVec.toNat_ofInt]
  have hw : (0 : Int) < 2^w := by exact_mod_cast Nat.two_pow_pos w
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have : (2 : Int)^w = ((2^w : Nat) : Int) := by simp
  omega

theorem uaddsatAssoc {w : Nat} (a b c : Value w) (h : 0 < w) :
    Op.uaddsat.eval (Op.uaddsat.eval a b) c =
      Op.uaddsat.eval a (Op.uaddsat.eval b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  simp only [Op.eval, strict, Value.val.injEq, ← Int.natCast_add]
  apply BitVec.eq_of_toNat_eq
  simp only [unsignedSatNat h]
  omega

theorem oneCases (x : Value 1) :
    x = .val 0 ∨ x = .val 1 ∨ x = .poison := by
  have h : ∀ b : BitVec 1, b = 0 ∨ b = 1 := by decide
  cases x <;> simp
  exact h _

theorem andOneNat {w : Nat} (x : BitVec w) :
    (x &&& 1#w).toNat = if x.getLsbD 0 then 1 else 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases w <;> cases h : x.getLsbD 0 <;> simp_all

theorem lowBitCases {w : Nat} (x : BitVec w) :
    x &&& 1#w = if x.getLsbD 0 then 1#w else 0#w := by
  apply BitVec.eq_of_toNat_eq
  rw [andOneNat]
  cases w <;> cases h : x.getLsbD 0 <;> simp_all

private theorem lowBitLeft {w : Nat} (x : BitVec w) :
    1#w &&& x = if x.getLsbD 0 then 1#w else 0#w := by
  rw [BitVec.and_comm, lowBitCases]

private theorem lowAdd {w : Nat} (x y : BitVec w) (h : 0 < w) :
    (x + y).setWidth 1 = x.setWidth 1 ^^^ y.setWidth 1 := by
  rw [BitVec.setWidth_add _ _ h]
  exact (by decide : ∀ a b : BitVec 1, a + b = a ^^^ b) _ _

theorem selfShift {w : Nat} (x : BitVec w) :
    resizeVal (w := 1) false (shift (· <<< ·) (.val x) (.val x)) =
    if x.toNat < w then .val 0 else .poison := by
  simp only [shift]
  split
  · simp only [resizeVal,Bool.false_eq_true,ite_false,Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 := by omega
    subst i
    by_cases h : x = 0
    · simp [h]
    · have hn : 0 < x.toNat := Nat.pos_of_ne_zero (fun he => h (BitVec.eq_of_toNat_eq he))
      simp [BitVec.getLsbD_shiftLeft, Nat.not_le.mpr hn]
  · rfl

theorem bitMask (n w : Nat) (h : n = 2^(n+1).log2-1) (i : Nat) :
    (BitVec.ofNat w n).getLsbD i = (decide (i < w) && decide (i < (n+1).log2)) := by
  generalize (n+1).log2 = k at *
  subst n
  simp [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

theorem allSub {w : Nat} (n : Nat) (x : BitVec w) (h : n = 2^w-1) :
    BitVec.ofNat w n - x = ~~~x := by
  subst n
  rw [← BitVec.allOnes_sub_eq_not]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,hj]

theorem castSub {w k : Nat} (x y : BitVec w) (h : k ≤ w) :
    BitVec.setWidth k (x-y) = x.setWidth k - y.setWidth k := by
  rw [BitVec.sub_eq_add_neg,BitVec.setWidth_add _ _ h,BitVec.sub_eq_add_neg]
  rw [BitVec.setWidth_neg_of_le h]

theorem xorBoolOne (b : Bool) :
    BitVec.ofBool b ^^^ 1#1 = BitVec.ofBool (!b) := by
  cases b <;> decide

theorem ofBoolCongr (x y : Bool) (h : x = true ↔ y = true) :
    BitVec.ofBool x = BitVec.ofBool y := congrArg _ (Bool.eq_iff_iff.mpr h)

theorem extOne (x : BitVec 32) :
    BitVec.signExtend 32 (BitVec.setWidth 1 x) = -(x &&& 1#32) := by
  rw [BitVec.setWidth_one, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide

theorem boolExt {w : Nat} (b : Bool) :
    BitVec.signExtend w (BitVec.ofBool b) =
      if b then BitVec.allOnes w else 0 := by
  cases b <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    simp [BitVec.getLsbD_signExtend,hj] <;> grind

theorem boolZext {w : Nat} (b : Bool) :
    BitVec.setWidth w (BitVec.ofBool b) = if b then 1 else 0 := by
  cases b <;> simp [BitVec.ofBool,BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt]

theorem ultExt {w v : Nat} (x y : BitVec w) (h : w ≤ v) :
    (x.setWidth v).ult (y.setWidth v) = x.ult y := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult_iff_toNat_lt,BitVec.toNat_setWidth_of_le h]

theorem lowAnd {w : Nat} (x : BitVec w) : (x &&& 1#w) = BitVec.setWidth w (x.setWidth 1) := by
  rw [BitVec.setWidth_one,BitVec.and_one_eq_setWidth_ofBool_getLsbD]

theorem signedBit {w : Nat} (x : BitVec w) (n : Nat) (h : n = 2^(w-1)) (hw : 0 < w) :
    (x &&& BitVec.ofNat w n == 0#w) = (0#w).sle x := by
  subst n
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,BitVec.sle_iff_toInt_le,BitVec.toInt_zero]
  rw [BitVec.toInt_eq_msb_cond x]
  have bit : (x &&& BitVec.ofNat w (2^(w-1)) = 0#w) ↔ x.msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    constructor
    · intro e
      have a := congrArg (fun b : BitVec w => b.getLsbD (w-1)) e
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_ofNat,Nat.testBit_two_pow] at a
      simpa [show w-1 < w by omega] using a
    · intro e
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_ofNat,Nat.testBit_two_pow]
      grind
  rw [bit]
  have hlt := x.isLt
  cases x.msb <;> simp
  exact_mod_cast hlt

private theorem flipSign {w : Nat} (x : BitVec w) :
    BitVec.intMin w + x = BitVec.intMin w ^^^ x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have noCarry : BitVec.carry i (BitVec.intMin w) x false = false := by
    induction i with
    | zero => rw [BitVec.carry_zero]
    | succ i ih =>
      rw [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_intMin]
      simp [show i+1 ≠ w by omega]
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, noCarry]
  simp

theorem flipTop (x : BitVec 32) : 2147483648#32 + x = 2147483648#32 ^^^ x :=
  flipSign x

theorem flipTopRight (x : BitVec 32) : x + 2147483648#32 = x ^^^ 2147483648#32 := by
  rw [BitVec.add_comm,flipTop,BitVec.xor_comm]

theorem signFill {w : Nat} (x : BitVec w) (n : Nat) (h : n+1 = w) :
    x.sshiftRight n = if x.msb then BitVec.allOnes w else 0 := by
  subst w
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_sshiftRight]
  cases hm : x.msb <;> simp [hj,← Nat.not_lt] <;>
    simp [BitVec.msb_eq_getLsbD_last] at hm <;> grind

theorem signShift {w : Nat} (x : BitVec w) (n : Nat) (h : n+1 = w) :
    x >>> n = if x.msb then 1 else 0 := by
  subst w
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases hz : j = 0
  · subst j
    cases hm : x.msb <;> simp [BitVec.msb_eq_getLsbD_last] at hm <;> simp [hm]
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]
    split <;> simp [hz]

theorem notCompare {w : Nat} (x y : BitVec w) :
    1#1 ^^^ 1#1 &&& BitVec.ofBool (x.slt y) =
      BitVec.ofBool ((1#1).ule (BitVec.ofBool (y.sle x))) := by
  rw [BitVec.sle_eq_not_slt]
  cases x.slt y <;> decide

theorem zeroCompare (b : Bool) :
    1#1 = BitVec.ofBool ((0#1).ule (BitVec.ofBool b)) := by
  cases b <;> decide

theorem smallSign (x : BitVec 32) :
    BitVec.signExtend 8 (x.setWidth 1) = BitVec.setWidth 8 (-(x &&& 1#32)) := by
  rw [BitVec.setWidth_one,BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide

theorem narrowCmp (x : BitVec 32) :
    (BitVec.setWidth 32 (x.setWidth 8) != 255#32) = (x &&& 255#32).slt 255#32 := by
  have e : x &&& 255#32 = BitVec.setWidth 32 (x.setWidth 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, bitMask 255 32 (by decide)]
    simp [BitVec.getLsbD_setWidth,hj,show (255+1).log2 = 8 by decide,Bool.and_comm]
  rw [e]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,Ne,← BitVec.toNat_inj,BitVec.slt_iff_toInt_lt,
    BitVec.toInt_eq_msb_cond,BitVec.msb_eq_decide,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
  simp
  omega

theorem maskedDouble (x y : BitVec 32) :
    (x &&& 2147483647#32) * (y &&& 2#32) = x * (y &&& 2#32) := by
  have e : y &&& 2#32 = if y.getLsbD 1 then 2#32 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb : (2#32).getLsbD j = decide (1 = j) := by
      rw [show 2#32 = BitVec.ofNat 32 (2^1) by decide,BitVec.getLsbD_ofNat,Nat.testBit_two_pow]
      simp [hj]
    split <;> simp only [BitVec.getLsbD_and,hb] <;> grind
  rw [e]
  split
  · rw [show 2#32 = BitVec.twoPow 32 1 by decide]
    rw [BitVec.mul_twoPow_eq_shiftLeft,BitVec.mul_twoPow_eq_shiftLeft]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and, bitMask 2147483647 32 (by decide),
      show (2147483647+1).log2 = 31 by decide]
    grind
  · simp

theorem sameSign {w : Nat} (x : BitVec w) (h : (-x).slt 0#w = x.slt 0#w) : -x = x := by
  by_cases hm : x = BitVec.intMin w
  · rw [hm,BitVec.neg_intMin]
  simp only [BitVec.slt_eq_decide, BitVec.toInt_neg_of_ne_intMin hm,BitVec.toInt_zero,decide_eq_decide] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_neg_of_ne_intMin hm]
  omega

theorem loNot {w : Nat} (x : BitVec w) :
    1#w ^^^ BitVec.setWidth w (x.setWidth 1) = 1#w - (x &&& 1#w) := by
  rw [lowAnd,BitVec.setWidth_one]
  cases w <;> cases x.getLsbD 0 <;> simp [BitVec.ofBool]

theorem loOr {w : Nat} (x y : BitVec w) :
    1#w ^^^ (BitVec.setWidth w (x.setWidth 1) ||| BitVec.setWidth w (y.setWidth 1)) =
      1#w - (1#w &&& (x ||| y)) := by
  rw [← BitVec.setWidth_or,← BitVec.setWidth_or,loNot,BitVec.and_comm]

theorem loAbsorb (x : BitVec 32) :
    1#32 ^^^ x &&& 1#32 ||| 4026515457#32 - (x &&& 1#32) = 4026515457#32 - (x &&& 1#32) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide

theorem timesFive {w : Nat} (x : BitVec w) (n : Nat) (h : n+1 = w) :
    5#w * (x >>> n) = 5#w &&& x.sshiftRight n := by
  rw [signShift x n h,signFill x n h]
  split <;> simp

theorem constantBits (j : Nat) :
    (65280#32).getLsbD j = (decide (8 ≤ j) && decide (j < 16)) ∧
    (15360#32).getLsbD j = (decide (10 ≤ j) && decide (j < 14)) ∧
    (18#32).getLsbD j = (decide (j = 4) || decide (j = 1)) ∧
    (16#32).getLsbD j = decide (j = 4) ∧
    (2#32).getLsbD j = decide (j = 1) ∧
    (2147483648#32).getLsbD j = decide (j = 31) := by
  by_cases h : j < 32
  · let i : Fin 32 := ⟨j,h⟩
    rw [show j = i.val from rfl]
    generalize i = k
    revert k
    decide
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)] <;> omega

theorem refinesRefl {w : Nat} (a : Value w) : Refines a a := by
  cases a <;> trivial

theorem addLeftComm {w : Nat} (a b c : BitVec w) : a + (b + c) = b + (a + c) := by ac_rfl

-- Preserve poison on both sides when the original shift count is out of range.
private theorem shiftedComplement {w v : Nat} (c k : BitVec w) (n : Value v)
    (h : c = BitVec.allOnes w) (one : k = 1) :
    Op.sub.eval (shift (· <<< ·) (.val c) n) (.val k) =
      Op.xor.eval (.val c) (shift (· <<< ·) (.val k) n) := by
  subst c
  subst k
  cases n with
  | poison => rfl
  | val x =>
    simp only [Op.eval, sub, bxor, shift]
    split
    · simp only [strict, BitVec.allOnes_xor, BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg]
      simp only [← BitVec.neg_one_eq_allOnes, BitVec.shiftLeft_neg]
      rfl
    · rfl

private theorem addShiftedOnes {w v : Nat} (c : BitVec w) (n : Value v)
    (h : c = BitVec.allOnes w) :
    Op.add.eval (.val c) (shift (· <<< ·) (.val c) n) =
      Op.xor.eval (.val c) (shift (· <<< ·) (.val 1#w) n) := by
  rw [← shiftedComplement c 1#w n h rfl]
  subst c
  cases shift (· <<< ·) (.val (BitVec.allOnes w)) n <;>
    simp [Op.eval, GMIR.add, sub, strict, BitVec.add_comm, BitVec.sub_eq_add_neg,
      BitVec.neg_one_eq_allOnes]

private theorem shiftRoundTrip {w v : Nat} (c : BitVec w) (x : Value w) (n : Value v)
    (h : c = BitVec.allOnes w) :
    Op.and.eval x (shift (· >>> ·) (.val c) n) =
      shift (· >>> ·) (shift (· <<< ·) x n) n := by
  subst c
  cases n <;> cases x <;> simp only [Op.eval, band, shift, strict] <;> try rfl
  rename_i n x
  by_cases hn : n.toNat < w
  · simp only [hn, ite_true, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_shiftLeft, Bool.and_comm, show ¬ n.toNat + i < n.toNat by omega]
  · simp [hn]

private theorem atZero {w : Nat} (x : BitVec w) :
    ((0#w).ult x = true ↔ x ≠ 0#w) := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_zero]
  exact Nat.pos_iff_ne_zero.trans (not_congr (by simp [← BitVec.toNat_inj]))

private theorem belowOne {w : Nat} (x : BitVec w) (h : 0 < w) :
    (x.ult 1#w = true ↔ x = 0#w) := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_one h, Nat.lt_one_iff]
  simp [← BitVec.toNat_inj]

private theorem fullMask {w : Nat} (c x : BitVec w) (h : c = BitVec.allOnes w) :
    x &&& c = x ∧ c ^^^ x = ~~~x ∧ x ^^^ c = ~~~x ∧ c - x = ~~~x := by
  subst c
  simp [BitVec.allOnes_sub_eq_not]

private theorem compareNot {w : Nat} (x y : BitVec w) :
    x.ult (~~~y) = y.ult (~~~x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult_iff_toNat_lt, BitVec.toNat_not]
  omega

private theorem maskArithmetic {w : Nat} (c x y : BitVec w) (h : c = BitVec.allOnes w) :
    c ^^^ (y - x) = x + c - y ∧ x + (c ^^^ y) = x + c - y := by
  subst c
  rw [BitVec.allOnes_xor, BitVec.allOnes_xor, BitVec.not_eq_neg_add,
    BitVec.not_eq_neg_add, BitVec.neg_sub, ← BitVec.neg_one_eq_allOnes]
  simp only [BitVec.sub_eq_add_neg]
  constructor <;> ac_rfl

private theorem lowSum {w : Nat} (x y : BitVec w) (hw : 0 < w) :
    1#w &&& (x + y) = 1#w &&& (x ^^^ y) := by
  simp only [BitVec.and_comm (1#w), lowAnd, BitVec.setWidth_add _ _ hw,
    BitVec.setWidth_xor, BitVec.add_eq_xor]

-- Reassociate before splitting inputs. Each operand may be a partial
-- computation, for example a shift with a variable amount.
private theorem addAC {w : Nat} (x y z : Value w) :
    Op.add.eval (Op.add.eval x y) z = Op.add.eval x (Op.add.eval y z) ∧
    Op.add.eval x (Op.add.eval y z) = Op.add.eval y (Op.add.eval x z) := by
  cases x <;> cases y <;> cases z <;>
    simp [Op.eval, GMIR.add, strict, BitVec.add_assoc, addLeftComm]

private theorem addComm {w : Nat} (x y : Value w) :
    Op.add.eval x y = Op.add.eval y x := by
  cases x <;> cases y <;> simp [Op.eval, GMIR.add, strict, BitVec.add_comm]

private theorem subFromOnes {w : Nat} (c : BitVec w) (x : Value w)
    (h : c = BitVec.allOnes w) :
    Op.sub.eval (.val c) x = Op.xor.eval (.val c) x := by
  subst c
  cases x <;> simp [Op.eval, sub, bxor, strict, BitVec.allOnes_sub_eq_not]

private theorem signArithmetic {w : Nat} (c : BitVec w) (x : Value w)
    (h : c = BitVec.intMin w) :
    Op.add.eval (.val c) x = Op.xor.eval (.val c) x ∧
    Op.add.eval x (.val c) = Op.xor.eval (.val c) x ∧
    Op.sub.eval x (.val c) = Op.xor.eval (.val c) x ∧
    Op.xor.eval x (.val c) = Op.xor.eval (.val c) x := by
  subst c
  cases x with
  | poison => exact ⟨rfl,rfl,rfl,rfl⟩
  | val x =>
    simp only [Op.eval, GMIR.add, sub, bxor, strict, BitVec.sub_eq_add_neg,
      BitVec.neg_intMin, BitVec.add_comm x, BitVec.xor_comm x, flipSign, and_self]

private theorem reverseCmp {w : Nat} (x y : Value w) :
    compareVal .ugt x y = compareVal .ult y x ∧
    compareVal .sgt x y = compareVal .slt y x ∧
    compareVal .eq x y = compareVal .eq y x ∧
    compareVal .ne x y = compareVal .ne y x := by
  cases x <;> cases y <;> simp [compareVal, BEq.comm, bne_comm]

private theorem reorder {w : Nat} (op : Op) (x y z : Value w)
    (h : op = .and ∨ op = .xor ∨ op = .or ∨ op = .smax ∨ op = .smin ∨
      op = .umax ∨ op = .umin) :
    op.eval x (op.eval y z) = op.eval y (op.eval x z) := by
  cases x <;> cases y <;> cases z <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Op.eval, band, bxor, bor, strict, BitVec.slt_iff_toInt_lt,
      BitVec.ult_iff_toNat_lt]
  all_goals first | ac_rfl | (repeat' split
                              all_goals first | rfl | apply BitVec.eq_of_toNat_eq; omega
                                                    | apply BitVec.eq_of_toInt_eq; omega)

theorem selectRight {w : Nat} (op : Op) (c : Value 1) (a x y : Value w) :
    choose c (op.eval a x) (op.eval a y) = op.eval a (choose c x y) := by
  cases c with
  | poison => cases op <;> cases a <;> rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectLeft {w : Nat} (op : Op) (c : Value 1) (a x y : Value w) :
    choose c (op.eval x a) (op.eval y a) = op.eval (choose c x y) a := by
  cases c with
  | poison => cases op <;> cases a <;> rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectRotateLeft {w v : Nat} (l : Bool) (c : Value 1) (x y : Value w) (a : Value v) :
    choose c (rotate l x a) (rotate l y a) = rotate l (choose c x y) a := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectRotateRight {w v : Nat} (l : Bool) (c : Value 1) (a : Value w) (x y : Value v) :
    choose c (rotate l a x) (rotate l a y) = rotate l a (choose c x y) := by
  cases c with
  | poison => cases a <;> rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectCompare {w : Nat} (p : Pred) (c : Value 1) (x y a : Value w) :
    choose c (compareVal p x a) (compareVal p y a) = compareVal p (choose c x y) a := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectShift {w v : Nat} (f : BitVec w → Nat → BitVec w) (c : Value 1)
    (x y : Value w) (a : Value v) :
    choose c (shift f x a) (shift f y a) = shift f (choose c x y) a := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectCast {w v : Nat} (s : Bool) (c : Value 1) (x y : Value w) :
    choose c (resizeVal s x) (resizeVal s y) = resizeVal (w := v) s (choose c x y) := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectCount {w v : Nat} (op : Count) (c : Value 1) (x y : Value w) :
    choose c (Count.eval op x) (Count.eval op y) = (Count.eval op (choose c x y) : Value v) := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectReverse {w : Nat} (op : Bool) (c : Value 1) (x y : Value w) :
    choose c (reverseVal op x) (reverseVal op y) = (reverseVal op (choose c x y) : Value w) := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectSat {w v : Nat} (op : SaturatingTrunc) (c : Value 1) (x y : Value w) :
    choose c (SaturatingTrunc.eval op x) (SaturatingTrunc.eval op y) = (SaturatingTrunc.eval op (choose c x y) : Value v) := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem selectAbs {w : Nat} (c : Value 1) (x y : Value w) :
    choose c (absVal x) (absVal y) = absVal (choose c x y) := by
  cases c with
  | poison => rfl
  | val b => simp only [choose]; split <;> rfl

theorem ofBoolOne (b : Bool) : BitVec.ofBool b = 1#1 ↔ b := by cases b <;> decide
theorem refinesEq {w : Nat} {x y : Value w} (h : x = y) : Refines x y := by subst y; cases x <;> trivial

theorem satSigned {w : Nat} (x : BitVec w) : sat w true x.toInt = x := by
  simp [sat,Int.min_eq_left (show x.toInt ≤ 2^(w-1)-1 by have := x.toInt_lt; omega), Int.max_eq_right x.le_toInt]

theorem satUnsigned {w : Nat} (x : BitVec w) (h : 0 < w) : sat w false x.toNat = x := by
  have p : (2:Int)*2^(w-1) = 2^w := by
    cases w <;> simp_all [Int.pow_succ, Int.mul_comm]
  have hx : (x.toNat : Int) < 2^w := by exact_mod_cast x.isLt
  simp [sat,p,Int.min_eq_left (show (x.toNat : Int) ≤ 2^w-1 by omega)]

theorem satAtMax {w : Nat} (n : Int) (h : 2 * 2^(w-1) - 1 ≤ n) :
    sat w false n = BitVec.ofInt w (max 0 (2 * 2^(w-1) - 1)) := by
  simp [sat, Int.min_eq_right h]

theorem satNonpositive (w : Nat) (n : Nat) : sat w false (-↑n) = 0#w := by
  simp [sat,Int.max_eq_left (show min (-(n:Int)) (2*2^(w-1)-1) ≤ 0 from
    Int.le_trans (Int.min_le_left _ _) (by omega))]

theorem satZero (s : Bool) (w : Nat) (h : 0 < w) : sat w s 0 = 0#w := by
  cases s
  · simpa using satUnsigned (0#w) h
  · simpa using satSigned (0#w)

theorem overflowZero {w : Nat} (x : BitVec w) :
    x.uaddOverflow 0#w = false ∧ x.saddOverflow 0#w = false ∧
    x.usubOverflow 0#w = false ∧ x.ssubOverflow 0#w = false ∧
    x.umulOverflow 0#w = false ∧ x.smulOverflow 0#w = false ∧
    x.usubOverflow x = false ∧ x.ssubOverflow x = false := by
  have hu := x.isLt
  have hs := BitVec.toInt_lt (x := x)
  have hl := x.le_toInt
  have hz := BitVec.toInt_lt (x := 0#w)
  have hn := BitVec.le_toInt (0#w)
  simp [BitVec.uaddOverflow,BitVec.saddOverflow,BitVec.usubOverflow,BitVec.ssubOverflow,
        BitVec.umulOverflow,BitVec.smulOverflow] at *
  omega

theorem unsignedMulOne {w : Nat} (x : BitVec w) (h : 0 < w) :
    x.umulOverflow 1#w = false := by
  simp [BitVec.umulOverflow,BitVec.toNat_one h,x.isLt]

theorem signedMulOne {w : Nat} (x : BitVec w) (h : 1 < w) :
    x.smulOverflow 1#w = false := by
  simp [BitVec.smulOverflow,BitVec.toInt_one h,BitVec.toInt_lt,BitVec.le_toInt]

theorem zeroCarry {w : Nat} (a b : Value w) :
    Carry.uadd.eval a b (.val 0#1) = Overflow.uadd.eval a b ∧
    Carry.usub.eval a b (.val 0#1) = Overflow.usub.eval a b ∧
    Carry.sadd.eval a b (.val 0#1) = Overflow.sadd.eval a b ∧
    Carry.ssub.eval a b (.val 0#1) = Overflow.ssub.eval a b := by
  cases a with
  | poison => cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | val x =>
    cases b with
    | poison => exact ⟨rfl,rfl,rfl,rfl⟩
    | val y =>
      have ha : ((↑(x + y).toNat : Int) != ↑x.toNat + ↑y.toNat) = x.uaddOverflow y := by
        by_cases h : x.uaddOverflow y
        · have := (x + y).isLt
          rw [h, bne_iff_ne]
          simp [BitVec.uaddOverflow] at h
          omega
        · simp [BitVec.toNat_add_of_not_uaddOverflow h, h]
      have hs : ((↑(x - y).toNat : Int) != ↑x.toNat - ↑y.toNat) = x.usubOverflow y := by
        by_cases h : x.usubOverflow y
        · rw [h, bne_iff_ne]
          simp [BitVec.usubOverflow] at h
          omega
        · rw [BitVec.toNat_sub_of_not_usubOverflow h, Bool.eq_false_iff.mpr h]
          simp [BitVec.usubOverflow] at h
          simp [Int.ofNat_sub h]
      have hsa : ((x + y).toInt != x.toInt + y.toInt) = x.saddOverflow y := by
        by_cases h : x.saddOverflow y
        · have := (x + y).toInt_lt
          have := (x + y).le_toInt
          rw [h, bne_iff_ne]
          simp [BitVec.saddOverflow] at h
          omega
        · simp [BitVec.toInt_add_of_not_saddOverflow h, h]
      have hss : ((x - y).toInt != x.toInt - y.toInt) = x.ssubOverflow y := by
        by_cases h : x.ssubOverflow y
        · have := (x - y).toInt_lt
          have := (x - y).le_toInt
          rw [h, bne_iff_ne]
          simp [BitVec.ssubOverflow] at h
          omega
        · simp [BitVec.toInt_sub_of_not_ssubOverflow h, h]
      have diff (i j : Int) : BitVec.ofInt w (i - j) = BitVec.ofInt w i - BitVec.ofInt w j := by
        rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
      simp only [Carry.eval, Overflow.eval, uaddo, add, strict, show ((0#1).toNat : Int) = 0 by rfl,
        Int.add_zero, BitVec.ofInt_add, diff, BitVec.ofInt_toInt,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, ha, hs, hsa, hss]
      simp

private theorem polyZero {w : Nat} (x y : BitVec w) (h : y = 0) : polynomialProduct x y = 0 := by
  subst y
  unfold polynomialProduct
  generalize List.range w = l
  induction l with
  | nil => rfl
  | cons i l ih => simp at ih ⊢; exact ih

private theorem polyOne {w : Nat} (x y : BitVec w) (h : y = 1) : polynomialProduct x y = x.toNat := by
  subst y
  unfold polynomialProduct
  have h (n : Nat) (hn : 0 < n) (hw : n ≤ w) :
      (List.range n).foldl (fun acc i =>
        if (1 : BitVec w).getLsbD i then acc ^^^ (x.toNat <<< i) else acc) 0 = x.toNat := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hz : n = 0
      · subst n
        simp [BitVec.getLsbD_one, show 0 < w by omega]
      · rw [ih (by omega) (by omega)]
        simp [hz]
  cases w with
  | zero => simp; omega
  | succ w => exact h _ (by omega) (Nat.le_refl _)

private theorem unsignedDistance {w : Nat} (x y : Value w) :
    Op.sub.eval (Op.umax.eval x y) (Op.umin.eval x y) = Op.abdu.eval x y := by
  cases x <;> cases y <;> simp [Op.eval, strict, sub, BitVec.ult_iff_toNat_lt]
  split <;> apply BitVec.eq_of_toNat_eq <;>
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] <;> omega

private theorem selectAbsSgt {w : Nat} (x : Value w) (k z : BitVec w)
    (hk : k = BitVec.allOnes w) (hz : z = 0) (hw : 0 < w) :
    choose (compareVal .sgt x (.val k)) x (Op.sub.eval (.val z) x) = absVal x := by
  subst k z
  simp only [Op.eval]
  cases x <;> simp [compareVal,choose,sub,strict,absVal,BitVec.slt_iff_toInt_lt, ofBoolOne, hw]
  split <;> split <;> first | rfl | omega

private theorem swappedBit {w : Nat} (x : BitVec w) (n i : Nat) (hw : 8*n ≤ w) (hi : i < 8*n) :
    ((List.range n).foldl (fun (b : BitVec w) j =>
      (b <<< 8) ||| ((x >>> (8*j)) &&& 255)) (0 : BitVec w)).getLsbD i =
    x.getLsbD (8*(n-1-i/8)+i%8) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have mask : ((255 : BitVec w)).getLsbD i = decide (i < 8) := by
      rw [show (255 : BitVec w) = BitVec.ofNat w (2^8-1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      simp [show i < w by omega]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, mask, show i < w by omega, decide_true, Bool.true_and]
    by_cases h : i < 8
    · simp [h]
      congr 1
      omega
    · simp only [h, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false]
      rw [ih (i-8) (by omega) (by omega)]
      congr 1
      omega

private theorem countExtended {w v u : Nat} (x : Value w) (h : w ≤ v) :
    Count.population.eval (resizeVal false x : Value v) =
      (Count.population.eval x : Value u) := by
  cases x with
  | poison => rfl
  | val a =>
    simp only [resizeVal, Bool.false_eq_true, ite_false, Count.eval, Value.val.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_cpop_setWidth_eq_of_le h]

private theorem countReversed {w u : Nat} (x : Value w) :
    Count.population.eval (reverseVal false x) = (Count.population.eval x : Value u) := by
  cases x <;> simp [Count.eval, reverseVal, BitVec.cpop_reverse]

private theorem sameBitCount {w : Nat} (x y : BitVec w) (i j n : Nat)
    (h : ∀ k < n, x.getLsbD (i+k) = y.getLsbD (j+k)) :
    x.cpopNatRec (i+n) 0 + y.cpopNatRec j 0 = y.cpopNatRec (j+n) 0 + x.cpopNatRec i 0 := by
  induction n with
  | zero => exact Nat.add_comm _ _
  | succ n ih =>
    specialize ih (fun k hk => h k (by omega))
    rw [← Nat.add_assoc, ← Nat.add_assoc j, BitVec.cpopNatRec_succ, BitVec.cpopNatRec_succ,
        BitVec.cpopNatRec_add, BitVec.cpopNatRec_add, h n (by omega)]
    omega

private theorem countSwapped {w u : Nat} (x : Value w) (h : w % 8 = 0) :
    Count.population.eval (reverseVal true x) = (Count.population.eval x : Value u) := by
  cases x with
  | poison => rfl
  | val a =>
    let b := (List.range (w / 8)).foldl (fun (b : BitVec w) i =>
      (b <<< 8) ||| ((a >>> (8*i)) &&& 255)) 0
    suffices b.cpop = a.cpop from congrArg (fun v : BitVec w => Value.val (v.setWidth u)) this
    -- The first n swapped bytes and the remaining low bytes partition the input.
    have inv (n : Nat) (hn : 8*n ≤ w) :
        b.cpopNatRec (8*n) 0 + a.cpopNatRec (w-8*n) 0 = a.cpopNatRec w 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        specialize ih (by omega)
        have step := sameBitCount b a (8*n) (w-8*(n+1)) 8 (by
          intro k hk
          rw [show b.getLsbD (8*n+k) = _ from swappedBit a (w/8) (8*n+k) (by omega) (by omega)]
          congr 1
          omega)
        rw [show w-8*(n+1)+8 = w-8*n by omega] at step
        rw [← Nat.mul_succ] at step
        rw [step, Nat.add_comm, ih]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_cpop, BitVec.toNat_cpop]
    simpa [show 8*(w/8) = w by omega] using inv (w/8) (by omega)

private def carryless : {w : Nat} → GMIR.Expr w → Bool
  | _, .bin .clmul .. | _, .bin .clmulh .. | _, .bin .clmulr .. => true
  | _, _ => false

private def permuted : {w : Nat} → GMIR.Expr w → Bool
  | _, .reverse .. | _, .rotateBy .. | _, .funnelShift .. | _, .count _ (.reverse ..) => true
  | _, _ => false

private def pieceExpr : {w : Nat} → GMIR.Expr w → Bool
  | _, .part .. | _, .merge .. => true
  | _, _ => false

private def overflowExpr : {w : Nat} → GMIR.Expr w → Bool
  | _, .overflow .. | _, .wrapped .. => true
  | _, _ => false

private def orderExpr : {w : Nat} → GMIR.Expr w → Bool
  | _, .input _ | _, .lit _ => true
  | _, .bin op a b =>
    [.umin,.umax,.smin,.smax,.uaddsat,.saddsat,.usubsat,.ssubsat,
     .abdu,.abds].contains op && orderExpr a && orderExpr b
  | _, .shlSat _ a b | _, .cmp3 _ a b | _, .cmp _ a b => orderExpr a && orderExpr b
  | _, .select c a b => orderExpr c && orderExpr a && orderExpr b
  | _, _ => false

-- Split boolean extensions only in total mask expressions. Splitting through
-- a partially evaluated shift or select can exhaust the per-job budget.
private def maskExpr : {w : Nat} → GMIR.Expr w → Bool
  | _, .input _ | _, .lit _ => true
  | _, .bin _ a b | _, .cmp _ a b => maskExpr a && maskExpr b
  | _, .resize _ a => maskExpr a
  | _, _ => false

-- Bound a variable operand by the bits it could set. The final overlap
-- check then reduces to a closed computation on masks.
private theorem disjointAnd {w : Nat} (a b m : BitVec w) (h : a &&& m = 0) :
    a &&& (b &&& m) = 0 := by
  rw [BitVec.and_comm b, ← BitVec.and_assoc, h]
  simp

private theorem disjointShift {w : Nat} (a b : BitVec w) (n : Nat)
    (h : a &&& (BitVec.allOnes w <<< n) = 0) : a &&& (b <<< n) = 0 := by
  simpa only [BitVec.allOnes_shiftLeft_and_shiftLeft, BitVec.and_comm (b <<< n)]
    using disjointAnd a (b <<< n) _ h

private theorem disjointExtend {w v : Nat} (a : BitVec w) (b : BitVec v)
    (h : (BitVec.allOnes w).setWidth v &&& b = 0) : a.setWidth v &&& b = 0 := by
  rw [BitVec.and_comm] at h ⊢
  simpa only [← BitVec.setWidth_and, BitVec.and_allOnes] using disjointAnd b (a.setWidth v) _ h

theorem disjointOps {w : Nat} (e : Env) (he : e.Sound)
    (hg : (Guard.masks w 0 1 false).holds e)
    (op : Op) (h : op = .add ∨ op = .xor ∨ op = .or) :
    op.eval (e.read w 0) (e.read w 1) = bor (e.read w 0) (e.read w 1) := by
  cases ha : e.read w 0 <;> cases hb : e.read w 1
  · have m := disjoint (ha ▸ he w 0) (hb ▸ he w 1) (eq_of_beq hg)
    rcases h with rfl | rfl | rfl
    · exact congrArg Value.val (BitVec.add_eq_or_of_and_eq_zero _ _ m)
    · exact congrArg Value.val (disjointXor m)
    · rfl
  all_goals rcases h with rfl | rfl | rfl <;> rfl

theorem knownMask {w : Nat} (e : Env) (he : e.Sound) (op : Op)
    (h : op = .and ∨ op = .or)
    (hg : (Guard.conj (if op == .and then .masks w 0 1 true else .masks w 1 0 true)
      (.defined w 1)).holds e) :
    op.eval (e.read w 0) (e.read w 1) = e.read w 0 := by
  obtain ⟨hm, hd⟩ := Bool.and_eq_true_iff.mp hg
  cases hb : e.read w 1
  · cases ha : e.read w 0
    · rcases h with rfl | rfl
      · exact congrArg Value.val (contained (hb ▸ he w 1) (ha ▸ he w 0) (eq_of_beq hm))
      · have bits := contained (ha ▸ he w 0) (hb ▸ he w 1) (eq_of_beq hm)
        apply congrArg Value.val
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        have hh := congrArg (·.getLsbD i) bits
        simp at hh ⊢
        grind
    · rcases h with rfl | rfl <;> rfl
  · simp [Guard.holds, hb] at hd

-- Inspect only an actual low-bit test. Unfolding arbitrary shifts or
-- additions under a mask can exhaust recursion before other tactics run.
private def lowBitTest : {w : Nat} → GMIR.Expr w → Bool
  | _, .resize _ (.bin .and (.lit m) _) | _, .bin .and (.lit m) _ => m == 1
  | _, .select (.resize ..) .. => true
  | _, _ => false

def proveCandidate (r : Rule) (id : Nat) : TermElabM Unit := do
  let name := Name.mkSimple s!"case_{id}"
  let goal := mkApp (mkConst ``Rule.Valid) (toExpr r)
  let env := mkIdent `e
  let mut casesStx := #[]
  for (w,i) in r.inputs.zipIdx do
    if r.guard matches .defined .. | .conj .. then
      casesStx := casesStx.push (← `(tactic| all_goals
        -- Split only lanes read by this output. Unused lanes otherwise
        -- double the number of goals before the relevant guard is reached.
        try
          conv => pattern GMIR.Env.read $env $(quote w) $(quote i)
          cases hc : GMIR.Env.read $env $(quote w) $(quote i) <;> try simp_all [hc]))
    else if w == 1 then
      casesStx := casesStx.push (← `(tactic| all_goals
        rcases oneCases (GMIR.Env.read $env 1 $(quote i)) with h | h | h <;> try rw [h]))
    else casesStx := casesStx.push (← `(tactic| all_goals cases GMIR.Env.read $env $(quote w) $(quote i)))
  if r.outputs.any (fun o => (o.src matches .division ..) || (o.dst matches .division ..)) then
    casesStx := casesStx.push (← `(tactic| all_goals try (solve
      | exact refinesRefl _
      | simp only [Op.eval, GMIR.sub, strict, Refines, Bool.false_eq_true, ite_false, ite_true,
          unsignedRemainder, signedRemainder])))
  let mut lowCases := #[← `(tactic| skip)]
  if r.outputs.any (fun o => o.width == 1 &&
      (o.dst matches .resize _ (.bin .add ..)) && maskExpr o.dst) then
    lowCases := lowCases.push (← `(tactic| all_goals try (solve
      | simp (disch := decide) only [Op.eval, strict, bor, bxor, GMIR.add, resizeVal,
          Bool.false_eq_true, ite_false, Refines, lowAdd]
        all_goals rfl)))
  if r.inputs.length == 1 && r.outputs.any (fun o =>
      lowBitTest o.src && !(o.dst matches .bin .and _ (.bin .add ..))) then
    -- Reduce all uses to the same bit before splitting. Each branch must
    -- still prove the complete value, including any poison from shifts.
    lowCases := lowCases.push (← `(tactic| all_goals try (solve
      | simp only [Op.eval, strict, BitVec.reduceAnd, BitVec.reduceOr, bor, bxor, band,
          GMIR.add, sub, resizeVal, Bool.false_eq_true, ite_false, ite_true]
        try trivial
        rename_i x
        simp (disch := decide) only [lowBitCases, lowBitLeft, BitVec.setWidth_one,
          BitVec.carry_zero, BitVec.getLsbD_add, BitVec.getLsbD_sub, BitVec.getLsbD_not,
          BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and]
        cases x.getLsbD 0 <;> apply refinesEq <;> decide)))
  -- Splitting all nested conditionals is expensive for unrelated mixed-width casts.
  let mut orderCases := #[← `(tactic| skip)]
  if r.outputs.all (fun o => orderExpr o.src && orderExpr o.dst) then
    orderCases := orderCases.push (← `(tactic| all_goals try (solve | simp (disch := decide) [Refines, Op.eval, strict, shift, threeWay,
      satSigned, satUnsigned, satZero, satNonpositive, show sat 1 true (-1) = 1#1 by decide,
      show sat 1 false (-1) = 0#1 by decide, show sat 1 false 1 = 1#1 by decide])))
    orderCases := orderCases.push (← `(tactic| all_goals try (solve
      | simp (disch := omega) [Refines, Op.eval, strict, satAtMax] <;> decide)))
    orderCases := orderCases.push (← `(tactic| all_goals try (solve
      | apply refinesEq
        simp [Op.eval, strict, compareVal, choose, ofBoolOne,
          BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le,
          BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]
        try
          rename_i a b
          have la := BitVec.le_toInt a
          have ha := BitVec.toInt_lt (x := a)
          have lb := BitVec.le_toInt b
          have hb := BitVec.toInt_lt (x := b)
        try
          rename_i x
          have lo := BitVec.le_toInt x
          have hi := BitVec.toInt_lt (x := x)
          have hu := BitVec.isLt x
        repeat' split
        all_goals try simp at *
        all_goals try intro h
        all_goals try (solve | apply BitVec.eq_of_toInt_eq; simp; omega
                             | apply BitVec.eq_of_toNat_eq; simp; omega)
        all_goals first | omega | apply BitVec.eq_of_toInt_eq; omega | apply BitVec.eq_of_toNat_eq; omega)))
  let mut polyCases := #[← `(tactic| skip)]
  if r.outputs.any (fun o => carryless o.src || carryless o.dst) then
    polyCases := polyCases.push (← `(tactic| all_goals try (solve
      | simp (disch := decide) [Refines, Op.eval, strict, polyZero, polyOne])))
  let mut pieceCases := #[← `(tactic| skip)]
  if r.outputs.any (fun o => pieceExpr o.src || pieceExpr o.dst) then
    pieceCases := pieceCases.push (← `(tactic| all_goals try (solve
      | simp only [extractBits, resizeVal, Refines, Bool.false_eq_true, ite_false]
        all_goals try trivial
        all_goals apply BitVec.eq_of_getLsbD_eq
        all_goals intro j hj
        all_goals simp (disch := omega) only [Nat.reduceMul, Nat.zero_add, BitVec.getLsbD_of_ge,
          decide_eq_true, decide_eq_false, Bool.not_true, Bool.not_false, Bool.false_and,
          Bool.and_false, Bool.true_and, Bool.or_false, Bool.false_or,
          BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        all_goals grind)))
  let mut permutationCases := #[← `(tactic| skip)]
  if r.outputs.any (fun o => permuted o.src || permuted o.dst) then
    permutationCases := permutationCases.push (← `(tactic| all_goals try (solve
      | simp [Refines, funnel, rotate, BitVec.rotateLeft, BitVec.rotateRight,
          BitVec.rotateLeftAux, BitVec.rotateRightAux, BitVec.ushiftRight_eq_zero, BitVec.or_comm])))
    permutationCases := permutationCases.push (← `(tactic| all_goals try (solve
      | simp only [Refines, Op.eval, band, bor, bxor, strict, rotate, reverseVal, Count.eval,
          Bool.false_eq_true, ite_false, ite_true, BitVec.ctz_eq_reverse_clz, BitVec.reverse_reverse_eq]
        all_goals try trivial
        all_goals apply BitVec.eq_of_getLsbD_eq
        all_goals intro j hj
        all_goals simp (disch := omega) only [swappedBit, BitVec.getLsbD_and, BitVec.getLsbD_or,
          BitVec.getLsbD_xor, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD,
          BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, decide_eq_true, hj, decide_true, Bool.true_and]
        all_goals try split
        all_goals try rfl
        all_goals congr 2 <;> omega)))
  let mut overflowCases := #[← `(tactic| skip)]
  if r.outputs.any (fun o => overflowExpr o.src || overflowExpr o.dst) then
    overflowCases := overflowCases.push (← `(tactic| all_goals try (solve
      | simp (disch := decide) [Refines, Overflow.eval, uaddo, GMIR.add, strict, compareVal, BitVec.add_comm, BitVec.mul_comm,
          overflowZero, unsignedMulOne, signedMulOne]
        all_goals simp [BitVec.usubOverflow, BitVec.ult, BitVec.uaddOverflow, BitVec.saddOverflow,
          BitVec.umulOverflow, BitVec.smulOverflow, Int.add_comm, Nat.add_comm,
          Int.mul_comm, Nat.mul_comm])))
  let mut maskCases := #[← `(tactic| skip)]
  if r.outputs.all (fun o => maskExpr o.src && maskExpr o.dst) then
    maskCases := maskCases.push (← `(tactic| all_goals try (solve
      | simp (disch := decide) only [Refines, Bool.false_eq_true, ite_true, ite_false,
          fullMask, boolExt, boolZext, BitVec.ule_eq_not_ult, compareNot]
        repeat' split
        all_goals try apply ofBoolCongr
        all_goals simp_all [atZero, belowOne, BitVec.xor_eq_zero_iff, BitVec.sub_eq_iff_eq_add,
          beq_iff_eq, bne_iff_ne])))
    maskCases := maskCases.push (← `(tactic| all_goals try (solve
      | simp (disch := decide) only [Refines, maskArithmetic, lowSum])))
  let proof ← `(by
    intro $env he hg o h
    simp only [Guard.holds] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    repeat' first | subst o | rcases h with h | h
    all_goals simp only [GMIR.Expr.eval, GMIR.Pieces.eval, extractBits, divRem]
    all_goals try exact refinesRefl _
    all_goals try (solve | apply refinesEq; simp (disch := decide) only [selectLeft, selectRight,
      selectCompare, selectShift, selectCast, selectAbs, selectCount, selectReverse, selectSat,
      selectRotateLeft, selectRotateRight, zeroCarry, unsignedDistance, selectAbsSgt,
      convertExtended, convertZeroExtended, carryLt, uaddsatAssoc,
      countExtended, countReversed, countSwapped])
    all_goals try (solve
      | apply refinesEq
        first
        | exact (disjointOps $env he hg _ (by decide)).trans (disjointOps $env he hg _ (by decide)).symm
        | exact knownMask $env he _ (by decide) hg
        | symm; exact knownMask $env he _ (by decide) hg)
    all_goals try (solve | apply refinesEq; symm; exact umulhOne _ (by decide) hg)
    all_goals try (solve
      | apply refinesEq
        simp (disch := decide) only [shiftedComplement, addShiftedOnes, shiftRoundTrip, subFromOnes,
          signArithmetic, addAC, addComm, reverseCmp, reorder])
    $casesStx:tactic*
    $pieceCases:tactic*
    $permutationCases:tactic*
    $overflowCases:tactic*
    $polyCases:tactic*
    all_goals try (solve
      | simp [Op.eval, strict, bor, bxor, band, GMIR.add, shift, resizeVal, Refines]
        with_reducible first
          | symm; apply disjointXor
          | symm; apply BitVec.add_eq_or_of_and_eq_zero
        change _ &&& _ = (0 : BitVec _)
        try with_reducible apply disjointExtend
        with_reducible first | apply disjointAnd | apply disjointShift
        decide)
    all_goals try (solve | simp (disch := decide) only [umulhOne, Refines])
    all_goals try (solve | simp [Refines,Op.eval,strict,GMIR.add,bor,band,
      BitVec.add_assoc,BitVec.add_comm,addLeftComm])
    $orderCases:tactic*
    $lowCases:tactic*
    -- Expose the defined-count branch before unfolding Refines. The
    -- replacement must not introduce poison for any in-range source.
    all_goals try (solve
      | rw [selfShift]
        split
        all_goals simp [resizeVal, Op.eval, band, strict, shift, apply_ite]
        all_goals simp [Refines, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
          BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
        all_goals first
          | omega
          | split <;> omega
          | exact Nat.lt_of_le_of_lt Nat.and_le_left (by assumption))
    all_goals try simp only [selfShift]
    all_goals try (split <;> simp only [resizeVal,Refines,Op.eval,band,strict])
    all_goals try simp only [Op.eval,rotate,threeWay,compareVal,absVal,choose,shift,resizeVal,band,bor,bxor,
      GMIR.add,sub,strict]
    $maskCases:tactic*
    all_goals try (solve | simp only [lowBitCases]; split <;> simp [Refines])
    all_goals try simp only [andOneNat,BitVec.toNat_ofBool, Bool.toNat]
    all_goals try simp [strict, choose,
        resizeVal, shift, compareVal, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    all_goals try (solve | simp [Refines, BitVec.mul_comm, BitVec.add_comm,
      BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm, BitVec.mul_assoc, BitVec.add_assoc,
      BitVec.and_assoc, BitVec.or_assoc, BitVec.xor_assoc])
    all_goals try omega
    all_goals try split <;> simp_all [strict, choose, resizeVal, shift, compareVal, bne_iff_ne]
    all_goals try omega
    all_goals repeat' (split <;> simp_all [strict, choose, shift, resizeVal, bne_iff_ne])
    all_goals try simp [Refines]
    all_goals try omega
    all_goals repeat' (split <;> simp_all [Refines, strict, choose, shift, resizeVal])
    all_goals try simp (disch := decide) only [castSub,BitVec.setWidth_add,allSub,
        BitVec.sub_neg,← BitVec.sub_eq_add_neg,ultExt,signedBit] at *
    all_goals try (solve
      | simp only [xorBoolOne, BitVec.ule_eq_not_ult, Bool.not_not])
    all_goals try (solve
      | apply ofBoolCongr
        simp only [boolExt,boolZext,beq_iff_eq,bne_iff_ne]
        repeat' split
        all_goals simp [BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le, bne_iff_ne] at *
        all_goals omega)
    all_goals try (solve
      | simp only [Bool.eq_false_iff, BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le,
          BitVec.slt_iff_toInt_lt,BitVec.sle_iff_toInt_le,BitVec.toNat_setWidth] at *
        repeat' split
        all_goals omega)
    all_goals try (solve
      | apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
          BitVec.toNat_ushiftRight, BitVec.toNat_sshiftRight,BitVec.toNat_signExtend,
          BitVec.msb_eq_decide,BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
        repeat' split
        all_goals omega)
    all_goals try (solve
      | apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp (disch := decide) only [bitMask,BitVec.getLsbD_not,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_xor,
          BitVec.getLsbD_sshiftRight,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,
          BitVec.getLsbD_signExtend,BitVec.getLsbD_shiftLeft]
        grind (branches := 6))
    all_goals try simp (disch := decide) only [extOne,notCompare,← zeroCompare, loOr,loNot,loAbsorb,
      maskedDouble,timesFive,smallSign,narrowCmp]
    all_goals try (solve
      | intro h
        first
        | apply sameSign
          grind
        | symm
          apply sameSign
          grind
        | rw [BitVec.neg_slt_zero (by decide)] at h
          grind)
    all_goals try simp (disch := decide) only [flipTop,flipTopRight,signFill,signShift]
    all_goals try (solve | simp_all [BitVec.sub_eq_add_neg] <;> grind)
    all_goals try (solve | repeat' split
                           all_goals simp_all [BitVec.sub_eq_add_neg] <;> grind)
    all_goals try (solve
      | try rw [BitVec.add_eq_or_of_and_eq_zero]
        all_goals apply BitVec.eq_of_getLsbD_eq
        all_goals intro j hj
        all_goals simp only [constantBits,BitVec.getLsbD_and,BitVec.getLsbD_or,
          BitVec.getLsbD_xor,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
        all_goals grind)
    all_goals bv_normalize)
  let term ← Term.elabTermEnsuringType proof goal
  Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  addDecl (.thmDecl {name, type := goal, value, levelParams := []})
  let axs ← collectAxioms name
  let extra := axs.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  unless extra.isEmpty do
    throwError "unexpected axioms {extra} in {name}"
  IO.println (Json.mkObj [("dag",r.json), ("index",toJson id),
    ("axioms",toJson (axs.map Name.toString)),
    ("tier",.str "kernel")]).compress

-- Binary64 subnormal units are scaled by 2^1074.
set_option exponentiation.threshold 1074
set_option maxRecDepth 4096
set_option maxErrors 1000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
run_cmd do
  let some path ← IO.getEnv "GMIR_JOBS" | throwError "missing job file"
  let raw ← IO.FS.readFile path
  let .ok (.arr jobs) := Json.parse raw | throwError "bad jobs"
  let probe := (← IO.getEnv "GMIR_PROBE") == some "1"
  for (j,i) in jobs.zipIdx do
    let .ok r := decode j | throwError "bad dag {i}"
    if probe then
      -- Probe results only select jobs for a separate, strict reconstruction.
      let initial ← get
      try
        Command.liftTermElabM <| withCurrHeartbeats <|
          withTheReader Core.Context (fun c => { c with maxHeartbeats := 12000000 }) (proveCandidate r i)
      catch _ =>
        IO.println (Json.mkObj [("index",toJson i), ("diagnostic",.str "inconclusive")]).compress
      set initial
    else
      Command.liftTermElabM (proveCandidate r i)
