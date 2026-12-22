import GMIR.Region
import Lean

/-!
Proof steps for wide integers that a Legalizer splits into words (Phase 2.7, 27B14).

An unmerge gives the digits of a number to the base `2 ^ v`, and a merge is the sum of its digits. The result and the
carry of one step satisfy one linear equation. The step functions below stay opaque, and `wordFacts` adds the equation
of each step that the goal has. Thus a chain of any length is a set of linear equations without a case split, and
`lia` decides it.

The macro `wordFold` proves goals about `Value` after the poison cases are gone. It fails if it cannot close a goal.
The tactic is no part of the trusted statement: the kernel checks its proof.
-/

namespace GMIR.WordFolds

variable {w v : Nat}

def addWord (x y : BitVec w) (c : BitVec 1) : BitVec w := BitVec.ofInt w (x.toNat + (y.toNat + c.toNat))
def addCarry (x y : BitVec w) (c : BitVec 1) : BitVec 1 :=
  BitVec.ofBool (((addWord x y c).toNat : Int) != x.toNat + (y.toNat + c.toNat))
def subWord (x y : BitVec w) (c : BitVec 1) : BitVec w := BitVec.ofInt w (x.toNat - (y.toNat + c.toNat))
def subBorrow (x y : BitVec w) (c : BitVec 1) : BitVec 1 :=
  BitVec.ofBool (((subWord x y c).toNat : Int) != x.toNat - (y.toNat + c.toNat))

theorem uadde (x y : BitVec w) (c : BitVec 1) :
    Carry.uadd.eval (.val x) (.val y) (.val c) = (.val (addWord x y c), .val (addCarry x y c)) := rfl

theorem usube (x y : BitVec w) (c : BitVec 1) :
    Carry.usub.eval (.val x) (.val y) (.val c) = (.val (subWord x y c), .val (subBorrow x y c)) := rfl

/-! A poison operand decides the case before any word is computed. -/

theorem poisonLeft (op : Carry) (y : Value w) (c : Value 1) : op.eval .poison y c = (.poison, .poison) :=
  (Carry.poison op .poison y c).1

theorem poisonRight (op : Carry) (x : Value w) (c : Value 1) : op.eval x .poison c = (.poison, .poison) :=
  (Carry.poison op x .poison c).2.1

theorem poisonCarry (op : Carry) (x y : Value w) : op.eval x y .poison = (.poison, .poison) :=
  (Carry.poison op x y .poison).2.2

theorem wordMod (z : Int) (low : -(2 ^ w : Nat) ≤ z) (high : z < 2 * (2 ^ w : Nat)) :
    (z % (2 ^ w : Nat) = z ∧ 0 ≤ z ∧ z < (2 ^ w : Nat)) ∨ (z % (2 ^ w : Nat) = z - (2 ^ w : Nat) ∧ (2 ^ w : Nat) ≤ z) ∨
      (z % (2 ^ w : Nat) = z + (2 ^ w : Nat) ∧ z < 0) := by
  have pos : (0 : Int) < (2 ^ w : Nat) := by exact_mod_cast Nat.two_pow_pos w
  generalize ((2 ^ w : Nat) : Int) = m at *
  rcases (by omega : z < 0 ∨ 0 ≤ z) with hz | hz
  · refine .inr (.inr ⟨?_, hz⟩)
    rw [← Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rcases (by omega : z < m ∨ m ≤ z) with hm | hm
    · exact .inl ⟨Int.emod_eq_of_lt hz hm, hz, hm⟩
    · refine .inr (.inl ⟨?_, hm⟩)
      rw [← Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The equation of an addition: the exact sum is the word and the carry. -/
theorem addSpec (h : 0 < w) (x y : BitVec w) (c : BitVec 1) :
    (addWord x y c).toNat + 2 ^ w * (addCarry x y c).toNat = x.toNat + y.toNat + c.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hc : c.toNat < 2 := c.isLt
  have hw : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by decide) h
  have low : ((addWord x y c).toNat : Int) = (x.toNat + (y.toNat + c.toNat) : Int) % (2 ^ w : Nat) := by
    rw [addWord, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have cases := wordMod (w := w) (x.toNat + (y.toNat + c.toNat) : Int) (by omega) (by omega)
  rw [addCarry, BitVec.toNat_ofBool]
  by_cases e : ((addWord x y c).toNat : Int) = x.toNat + (y.toNat + c.toNat)
  · simp only [e, bne_self_eq_false, Bool.toNat_false, Nat.mul_zero]; omega
  · simp only [bne_iff_ne.mpr e, Bool.toNat_true, Nat.mul_one]; omega

/-- The equation of a subtraction: the word is the exact difference and the borrow. -/
theorem subSpec (h : 0 < w) (x y : BitVec w) (c : BitVec 1) :
    (subWord x y c).toNat + y.toNat + c.toNat = x.toNat + 2 ^ w * (subBorrow x y c).toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hc : c.toNat < 2 := c.isLt
  have hw : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by decide) h
  have low : ((subWord x y c).toNat : Int) = (x.toNat - (y.toNat + c.toNat) : Int) % (2 ^ w : Nat) := by
    rw [subWord, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have cases := wordMod (w := w) (x.toNat - (y.toNat + c.toNat) : Int) (by omega) (by omega)
  rw [subBorrow, BitVec.toNat_ofBool]
  by_cases e : ((subWord x y c).toNat : Int) = x.toNat - (y.toNat + c.toNat)
  · simp only [e, bne_self_eq_false, Bool.toNat_false, Nat.mul_zero]; omega
  · simp only [bne_iff_ne.mpr e, Bool.toNat_true, Nat.mul_one]; omega

/-! The operations without a carry input are the same steps. The hypothesis `0 < w` holds for each LLVM type. -/

theorem addPlain (h : 0 < w) (x y : BitVec w) : x + y = addWord x y 0#1 := by
  have e := addSpec h x y 0#1
  have hz : (0#1).toNat = 0 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show x.toNat + y.toNat = (addWord x y 0#1).toNat + 2 ^ w * (addCarry x y 0#1).toNat by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (addWord x y 0#1).isLt]

theorem carryPlain (h : 0 < w) (x y : BitVec w) : BitVec.ofBool (x.uaddOverflow y) = addCarry x y 0#1 := by
  have e := addSpec h x y 0#1
  have hz : (0#1).toNat = 0 := rfl
  have hl := (addWord x y 0#1).isLt
  have hc : (addCarry x y 0#1).toNat < 2 := (addCarry x y 0#1).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofBool, BitVec.uaddOverflow]
  generalize (addCarry x y 0#1).toNat = k at *
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true (by omega)]; rfl

theorem subPlain (h : 0 < w) (x y : BitVec w) : x - y = subWord x y 0#1 := by
  have e := subSpec h x y 0#1
  have hz : (0#1).toNat = 0 := rfl
  have hx := x.isLt
  have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show 2 ^ w - y.toNat + x.toNat =
    (subWord x y 0#1).toNat + 2 ^ w * (1 - (subBorrow x y 0#1).toNat) by
      have hb : (subBorrow x y 0#1).toNat < 2 := (subBorrow x y 0#1).isLt
      generalize (subBorrow x y 0#1).toNat = k at *
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (subWord x y 0#1).isLt]

theorem borrowPlain (h : 0 < w) (x y : BitVec w) : BitVec.ofBool (x.usubOverflow y) = subBorrow x y 0#1 := by
  have e := subSpec h x y 0#1
  have hz : (0#1).toNat = 0 := rfl
  have hl := (subWord x y 0#1).isLt
  have hx := x.isLt
  have hc : (subBorrow x y 0#1).toNat < 2 := (subBorrow x y 0#1).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofBool, BitVec.usubOverflow]
  generalize (subBorrow x y 0#1).toNat = k at *
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true (by omega)]; rfl

/-- One step of a merge. The upper part is already a value of the complete width. -/
theorem mergeStep (h : v ≤ w) (x : BitVec v) (y : BitVec w) :
    (x.setWidth w ||| (y <<< v)).toNat = x.toNat + 2 ^ v * (y.toNat % 2 ^ (w - v)) := by
  have hx : x.toNat < 2 ^ w := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)
  have hw : 2 ^ w = 2 ^ v * 2 ^ (w - v) := by rw [← Nat.pow_add]; congr 1; omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx, Nat.shiftLeft_eq,
    Nat.mul_comm y.toNat, hw, Nat.mul_mod_mul_left, Nat.or_comm, Nat.mul_comm (2 ^ v), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.add_comm]

/-! Normal forms without a remainder of a sum. Linear arithmetic needs much time for nested remainders and for
quotients by different powers of one number. A merge below another merge fits, and the quotient for one digit is the quotient for
the digit below it, divided one more time. -/

theorem mergeMod {k : Nat} (h : v ≤ k) (hk : k ≤ w) (x : BitVec v) (y : BitVec w) :
    (x.setWidth w ||| (y <<< v)).toNat % 2 ^ k = x.toNat + 2 ^ v * (y.toNat % 2 ^ (k - v)) := by
  have hx := x.isLt
  have e : 2 ^ k = 2 ^ v * 2 ^ (k - v) := by rw [← Nat.pow_add]; congr 1; omega
  have small : 2 ^ (k - v) ∣ 2 ^ (w - v) := Nat.pow_dvd_pow 2 (by omega)
  rw [mergeStep (by omega), e, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos v), Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_mod_of_dvd _ small]

theorem lastMod {k : Nat} (h : v ≤ k) (hk : k ≤ w) (x : BitVec v) : (x.setWidth w).toNat % 2 ^ k = x.toNat := by
  have small : x.toNat < 2 ^ k := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)
  rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk), Nat.mod_eq_of_lt small]

theorem digitSucc (n k v : Nat) : n / 2 ^ ((k + 1) * v) = n / 2 ^ (k * v) / 2 ^ v := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.succ_mul]

/-! A signed sum with a carry, computed at a larger width. The wide result is the exact value, so its low word is the
result and the loss of a sign extension is the overflow (G_SADDE and G_SSUBE, 27B13). -/

theorem exactAdd (x y : BitVec w) (c : BitVec 1) :
    x.signExtend v + y.signExtend v + c.setWidth v = BitVec.ofInt v (x.toInt + (y.toInt + c.toNat)) := by
  rw [← Int.add_assoc, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_natCast]
  simp only [BitVec.signExtend]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

theorem exactSub (x y : BitVec w) (c : BitVec 1) :
    x.signExtend v - y.signExtend v - c.setWidth v = BitVec.ofInt v (x.toInt - (y.toInt + c.toNat)) := by
  have e : BitVec.setWidth v c = BitVec.ofInt v c.toNat := by
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp
  rw [e, BitVec.signExtend, BitVec.signExtend]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_sub, BitVec.toInt_ofInt, Int.bmod_sub_bmod, Int.sub_bmod_bmod]
  congr 1
  omega

theorem exactWord (h : w ≤ v) (z : Int) : (BitVec.ofInt v z).setWidth w = BitVec.ofInt w z := by
  apply BitVec.eq_of_toNat_eq
  have d : ((2 ^ w : Nat) : Int) ∣ (2 ^ v : Nat) := by exact_mod_cast Nat.pow_dvd_pow 2 h
  have p : (0 : Int) < (2 ^ v : Nat) := by exact_mod_cast Nat.two_pow_pos v
  have q : (0 : Int) < (2 ^ w : Nat) := by exact_mod_cast Nat.two_pow_pos w
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.emod_emod_of_dvd _ d]

theorem exactLoss (h : w < v) (z : Int) (low : -2 ^ w ≤ z) (high : z < 2 ^ w) :
    ((BitVec.ofInt w z).signExtend v != BitVec.ofInt v z) = ((BitVec.ofInt w z).toInt != z) := by
  obtain ⟨n, rfl⟩ : ∃ n, v = n + 1 := ⟨v - 1, by omega⟩
  have half : (2 : Int) ^ w ≤ 2 ^ n := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have lo := BitVec.le_toInt (BitVec.ofInt w z)
  have hi := BitVec.toInt_lt (x := BitVec.ofInt w z)
  have small : (2 : Int) ^ (w - 1) ≤ 2 ^ w := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have cast : ((2 ^ (n + 1) : Nat) : Int) = 2 * 2 ^ n := by rw [Nat.pow_succ]; push_cast; omega
  have keep (t : Int) (a : -2 ^ n ≤ t) (b : t < 2 ^ n) : t.bmod (2 ^ (n + 1)) = t := by
    apply Int.bmod_eq_of_le <;> omega
  have left : ((BitVec.ofInt w z).signExtend (n + 1)).toInt = (BitVec.ofInt w z).toInt := by
    rw [BitVec.signExtend, BitVec.toInt_ofInt]
    exact keep _ (by omega) (by omega)
  have right : (BitVec.ofInt (n + 1) z).toInt = z := by
    rw [BitVec.toInt_ofInt]
    exact keep _ (by omega) (by omega)
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← BitVec.toInt_inj, left, right]

theorem signedRange (h : 0 < w) (x : BitVec w) : -(2 : Int) ^ w ≤ 2 * x.toInt ∧ 2 * x.toInt + 2 ≤ 2 ^ w := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  rw [Nat.add_sub_cancel] at lo hi
  rw [Int.pow_succ]
  omega

theorem exactAddLoss (h : 0 < w ∧ w < v) (x y : BitVec w) (c : BitVec 1) :
    ((BitVec.ofInt w (x.toInt + (y.toInt + c.toNat))).signExtend v != BitVec.ofInt v (x.toInt + (y.toInt + c.toNat))) =
      ((BitVec.ofInt w (x.toInt + (y.toInt + c.toNat))).toInt != x.toInt + (y.toInt + c.toNat)) := by
  have hx := signedRange h.1 x
  have hy := signedRange h.1 y
  have hc : c.toNat < 2 := c.isLt
  exact exactLoss h.2 _ (by omega) (by omega)

theorem exactSubLoss (h : 0 < w ∧ w < v) (x y : BitVec w) (c : BitVec 1) :
    ((BitVec.ofInt w (x.toInt - (y.toInt + c.toNat))).signExtend v != BitVec.ofInt v (x.toInt - (y.toInt + c.toNat))) =
      ((BitVec.ofInt w (x.toInt - (y.toInt + c.toNat))).toInt != x.toInt - (y.toInt + c.toNat)) := by
  have hx := signedRange h.1 x
  have hy := signedRange h.1 y
  have hc : c.toNat < 2 := c.isLt
  exact exactLoss h.2 _ (by omega) (by omega)

open Lean Meta Elab Tactic in
/-- Add the equation of each step in the goal, one time for each step. -/
elab "wordFacts" : tactic => withMainContext do
  let goal ← instantiateMVars (← (← getMainGoal).getType)
  let mut seen : Array Lean.Expr := #[]
  let mut mv ← getMainGoal
  for (names, spec) in [([``addWord, ``addCarry], ``addSpec), ([``subWord, ``subBorrow], ``subSpec)] do
    let steps ← IO.mkRef (#[] : Array (Array Lean.Expr))
    let _ ← Meta.transform goal (pre := fun e => do
      if names.any (e.isAppOfArity · 4) then steps.modify (·.push e.getAppArgs)
      return .continue)
    for args in (← steps.get) do
      let key := mkAppN (mkConst spec) args
      unless seen.contains key do
        seen := seen.push key
        let pos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, args[0]!])
        let fact := mkAppN (mkConst spec) #[args[0]!, pos, args[1]!, args[2]!, args[3]!]
        let (_, next) ← (← mv.assert `step (← inferType fact) fact).intro1P
        mv := next
  replaceMainGoal [mv]

syntax "wordFold" : tactic
macro_rules
  | `(tactic| wordFold) => `(tactic|
    (simp (disch := decide) only [uadde, usube, poisonLeft, poisonRight, poisonCarry, uaddo, add, sub, strict, resizeVal, extractBits, compareVal, Refines,
       addPlain, subPlain, carryPlain, borrowPlain, ite_false, Bool.false_eq_true, ↓reduceIte]
     first
       | done
       | exact True.intro
       | with_reducible rfl
       | (apply BitVec.eq_of_toNat_eq
          wordFacts
          simp (disch := decide) only [↓mergeMod, ↓lastMod, mergeStep, digitSucc, BitVec.toNat_setWidth,
            BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.zero_mul,
            Nat.pow_zero, Nat.div_one, Nat.reduceSub] at *
          simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceMod] at *
          lia)))

end GMIR.WordFolds
