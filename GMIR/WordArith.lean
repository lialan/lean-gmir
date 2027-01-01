import GMIR.BoundedOmega
import GMIR.NarrowWords

/-!
Words of a literal width as natural numbers. A sum, a difference, a carry, a merge, a field and an unsigned comparison
become linear arithmetic with constant divisors, which `omega` decides.
-/
namespace GMIR.WordArith

theorem ofInt_natCast_sub (x y c : BitVec w) (n : Nat) (h : n % 2 ^ w = c.toNat) :
    BitVec.ofInt w ((x.toNat : Int) - (y.toNat + n)) = x - y - c := by
  have e : BitVec.ofInt w (n : Int) = c := by
    rw [BitVec.ofInt_natCast]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h])
  rw [Int.sub_eq_add_neg, Int.neg_add, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_neg, e,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem uadd (x y : BitVec w) (c : BitVec 1) :
    Carry.uadd.eval (.val x) (.val y) (.val c) =
      (.val (x + y + c.setWidth w), .val (BitVec.ofBool (decide (2 ^ w ≤ x.toNat + y.toNat + c.toNat)))) := by
  have z : (x.toNat : Int) + (y.toNat + c.toNat) = ((x.toNat + y.toNat + c.toNat : Nat) : Int) := by omega
  have l : BitVec.ofInt w ((x.toNat + y.toNat + c.toNat : Nat) : Int) = x + y + c.setWidth w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
      ← Nat.add_mod]
  simp only [Carry.eval, z, l]
  congr 3
  have t : (x + y + c.setWidth w).toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ w := by
    rw [← l, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have p := Nat.two_pow_pos w
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, t]
  by_cases h : x.toNat + y.toNat + c.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; omega
  · have := Nat.mod_lt (x.toNat + y.toNat + c.toNat) p; omega

theorem usub (x y : BitVec w) (c : BitVec 1) :
    Carry.usub.eval (.val x) (.val y) (.val c) =
      (.val (x - y - c.setWidth w), .val (BitVec.ofBool (decide (x.toNat < y.toNat + c.toNat)))) := by
  have l := ofInt_natCast_sub x y (c.setWidth w) c.toNat (BitVec.toNat_setWidth ..).symm
  simp only [Carry.eval, l]
  congr 3
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ← l]
  have xl := x.isLt
  have yl := y.isLt
  have p := Nat.two_pow_pos w
  constructor
  · intro h
    apply Nat.lt_of_not_le
    intro g
    apply h
    rw [show (x.toNat : Int) - (y.toNat + c.toNat) = ((x.toNat - (y.toNat + c.toNat) : Nat) : Int) by omega,
      BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · intro h g
    have := (BitVec.ofInt w ((x.toNat : Int) - (y.toNat + c.toNat))).isLt
    omega

/-- The low part and the shifted rest of a merge have no common bit. -/
theorem merge (x : BitVec m) (y : BitVec w) (h : m ≤ w) :
    (x.setWidth w ||| y <<< m).toNat = (x.toNat + 2 ^ m * y.toNat) % 2 ^ w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have a : x.toNat < 2 ^ m := x.isLt
  rw [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm y.toNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))), Nat.pow_add,
    Nat.mul_mod_mul_left,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt a, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt a, Nat.zero_add, Nat.add_comm]

theorem saddOverflow_sign (x y : BitVec w) (h : 0 < w) :
    x.saddOverflow y = (x.slt 0#w == y.slt 0#w && x.slt 0#w != (x + y).slt 0#w) := by
  obtain ⟨p, pos, e1, e2, a, b⟩ := NarrowWords.range x h
  obtain ⟨q, _, f1, _, c, d⟩ := NarrowWords.range y h
  obtain rfl : p = q := e1.symm.trans f1
  simp only [BitVec.saddOverflow, BitVec.slt, BitVec.toInt_add, BitVec.toInt_zero, e1,
    NarrowWords.bmod_cases (x.toInt + y.toInt) p pos (by omega) (by omega) (2 ^ w) (by simpa using e2)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_eq_decide]
  (repeat' split) <;> omega

theorem ssubOverflow_sign (x y : BitVec w) (h : 0 < w) :
    x.ssubOverflow y = (x.slt 0#w != y.slt 0#w && x.slt 0#w != (x - y).slt 0#w) := by
  obtain ⟨p, pos, e1, e2, a, b⟩ := NarrowWords.range x h
  obtain ⟨q, _, f1, _, c, d⟩ := NarrowWords.range y h
  obtain rfl : p = q := e1.symm.trans f1
  simp only [BitVec.ssubOverflow, BitVec.slt, BitVec.toInt_sub, BitVec.toInt_zero, e1,
    NarrowWords.bmod_cases (x.toInt - y.toInt) p pos (by omega) (by omega) (2 ^ w) (by simpa using e2)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_eq_decide]
  (repeat' split) <;> omega

theorem slt_zero (x : BitVec w) : x.slt 0#w = x.msb := by
  rw [BitVec.slt_zero_eq_msb]

theorem and_sign (x y : BitVec w) : (x &&& y).slt 0#w = (x.slt 0#w && y.slt 0#w) := by
  simp only [slt_zero, BitVec.msb_and]

theorem xor_sign (x y : BitVec w) : (x ^^^ y).slt 0#w = (x.slt 0#w ^^ y.slt 0#w) := by
  simp only [slt_zero, BitVec.msb_xor]

theorem half (h : 0 < w) : ((2 ^ w : Nat) : Int) = 2 * 2 ^ (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp [Int.pow_succ, Int.mul_comm]

/-- An exact signed result differs from its word only outside the signed range. -/
theorem signed_exact (z : Int) (h : 0 < w) :
    ((BitVec.ofInt w z).toInt != z) = decide (z < -2 ^ (w - 1) ∨ 2 ^ (w - 1) ≤ z) := by
  have e := half h
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro g
    apply Classical.byContradiction
    intro k
    exact g (by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)])
  · intro g k
    have a := BitVec.toInt_lt (x := BitVec.ofInt w z)
    have b := BitVec.le_toInt (BitVec.ofInt w z)
    omega

theorem sadd (x y : BitVec w) (c : BitVec 1) (h : 0 < w) :
    Carry.sadd.eval (.val x) (.val y) (.val c) =
      (.val (x + y + c.setWidth w), .val (BitVec.ofBool (decide
        (x.toInt + (y.toInt + c.toNat) < -2 ^ (w - 1) ∨ 2 ^ (w - 1) ≤ x.toInt + (y.toInt + c.toNat))))) := by
  simp only [Carry.eval, signed_exact _ h]
  congr 2
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.add_assoc]
  congr 2
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth])

theorem ssub (x y : BitVec w) (c : BitVec 1) (h : 0 < w) :
    Carry.ssub.eval (.val x) (.val y) (.val c) =
      (.val (x - y - c.setWidth w), .val (BitVec.ofBool (decide
        (x.toInt - (y.toInt + c.toNat) < -2 ^ (w - 1) ∨ 2 ^ (w - 1) ≤ x.toInt - (y.toInt + c.toNat))))) := by
  simp only [Carry.eval, signed_exact _ h]
  congr 2
  have k : BitVec.ofInt w (c.toNat : Int) = c.setWidth w :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth])
  rw [Int.sub_eq_add_neg, Int.neg_add, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_neg, k,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem toNat_ofBool_decide (p : Prop) [Decidable p] :
    (BitVec.ofBool (decide p)).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem ofBool_or (a b : Bool) : BitVec.ofBool a ||| BitVec.ofBool b = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl
theorem ofBool_and (a b : Bool) : BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl
theorem ofBool_xor (a b : Bool) : BitVec.ofBool a ^^^ BitVec.ofBool b = BitVec.ofBool (a ^^ b) := by
  cases a <;> cases b <;> rfl
/-- One bit as a condition on its value. -/
theorem bit (c : BitVec 1) : c = BitVec.ofBool (decide (c.toNat = 1)) := by
  revert c; decide
theorem or_bit (c : BitVec 1) (a : Bool) : BitVec.ofBool a ||| c = BitVec.ofBool (a || decide (c.toNat = 1)) := by
  rw [← ofBool_or, ← bit]
theorem and_bit (c : BitVec 1) (a : Bool) : BitVec.ofBool a &&& c = BitVec.ofBool (a && decide (c.toNat = 1)) := by
  rw [← ofBool_and, ← bit]
theorem xor_decide (p q : Prop) [Decidable p] [Decidable q] : (decide p ^^ decide q) = decide (¬(p ↔ q)) := by
  by_cases p <;> by_cases q <;> simp_all
theorem ofBool_eq_one (a : Bool) : (BitVec.ofBool a = 1#1) = (a = true) := by cases a <;> decide
theorem beq_toNat (x y : BitVec w) : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]
theorem bne_toNat (x y : BitVec w) : (x != y) = decide (x.toNat ≠ y.toNat) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj, bne]

theorem ofBool_eq_one' (a : Bool) : (BitVec.ofBool a = (1 : BitVec 1)) = (a = true) := ofBool_eq_one a

theorem uadd_less (x y : BitVec w) : x.uaddOverflow y = (x + y).ult x := by
  have a := x.isLt
  have b := y.isLt
  rw [BitVec.uaddOverflow, BitVec.ult, decide_eq_decide, BitVec.toNat_add]
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem usub_less (x y : BitVec w) : x.usubOverflow y = x.ult y := rfl

theorem poison_left (op : Carry) (y : Value w) (c : Value 1) : op.eval .poison y c = (.poison, .poison) :=
  (Carry.poison op y y c).1
theorem poison_right (op : Carry) (x : Value w) (c : Value 1) : op.eval x .poison c = (.poison, .poison) :=
  (Carry.poison op x x c).2.1
theorem poison_carry (op : Carry) (x y : Value w) : op.eval x y .poison = (.poison, .poison) :=
  (Carry.poison op x y .poison).2.2

theorem ofBool_beq_zero (a : Bool) : (BitVec.ofBool a == 0#1) = !a := by cases a <;> rfl

/-- Comparisons, overflow flags and carries as conditions on natural numbers and integers. -/
syntax "wordConditions" : tactic
macro_rules
  | `(tactic| wordConditions) => `(tactic| (
    try simp only [NarrowWords.lowMask, ofBool_or, ofBool_and, ofBool_xor, or_bit, and_bit, and_sign, xor_sign]
    try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, BitVec.uaddOverflow, BitVec.usubOverflow,
      BitVec.saddOverflow, BitVec.ssubOverflow, beq_toNat, bne_toNat, ← Bool.decide_or, ← Bool.decide_and,
      ← decide_not, xor_decide, ofBool_eq_one, ofBool_eq_one', decide_eq_true_eq]
    try simp (disch := decide) only [BitVec.toInt_eq_toNat_cond, toNat_ofBool_decide, BitVec.toNat_setWidth, merge,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, Int.reducePow,
      Int.reduceNeg]))

/-- Split the innermost conditions until no `if` is left. -/
syntax "wordCases" : tactic
macro_rules
  | `(tactic| wordCases) => `(tactic| repeat' (decideInner <;> try simp only [not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, true_iff, iff_false,
      false_iff, iff_self, ↓reduceIte]))

/-- A masked word is not more than the mask. -/
theorem masked_fits {x m k : BitVec w} (h : m.toNat + k.toNat < 2 ^ w) : (x &&& m).uaddOverflow k = false := by
  have : (x &&& m).toNat ≤ m.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]
  omega

/-- An overflow flag of a masked word and a constant. -/
macro "maskedWords" : tactic => `(tactic| (
  simp (disch := decide) only [*, masked_fits, strict, add, sub, band, bor, bxor, extractBits, resizeVal, shift,
    compareVal, choose, requireBit, Overflow.eval, uaddo, ofBool_beq_zero, ofBool_eq_one', Bool.not_false, ↓reduceIte,
    Refines]))

/-- Replace each overflow flag in the goal by a variable. -/
elab "dropMeaning" : tactic => do
  let flags := [``BitVec.uaddOverflow, ``BitVec.saddOverflow, ``BitVec.usubOverflow, ``BitVec.ssubOverflow,
    ``BitVec.umulOverflow, ``BitVec.smulOverflow]
  let isFlag (e : Lean.Expr) := !e.hasLooseBVars && e.getAppNumArgs == 3 && flags.any e.isAppOf
  repeat
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some e := (← Lean.instantiateMVars (← goal.getType)).find? isFlag | break
    let (_, next) ← goal.generalize #[{ expr := e, xName? := `flag }]
    Lean.Elab.Tactic.replaceMainGoal [next]

/-- Two equal results, one of them below a test of a flag. The meaning of the flag is not necessary. -/
syntax "dropFlag" : tactic
macro_rules
  | `(tactic| dropFlag) => `(tactic| (
    dropMeaning
    wordCases
    all_goals (simp only [Refines, BitVec.reduceToNat, Nat.reduceLT, ↓reduceIte]; done)))

/-- A test of an overflow flag that only guards a result. The definition of the flag stays closed: its evaluation on
wide words takes most of the time of a proof. -/
syntax "guardWords" : tactic
macro_rules
  | `(tactic| guardWords) => `(tactic| (
    simp (disch := decide) only [*, strict, add, sub, band, bor, bxor, extractBits, resizeVal, shift, compareVal, choose,
      requireBit, Overflow.eval, uaddo, Nat.reduceMul, BitVec.reduceToNat, Nat.reduceLT, ofBool_beq_zero, ofBool_eq_one',
      Bool.false_eq_true, ↓reduceIte]
    dropFlag))

/-- Equality of two words with literal widths, as linear arithmetic over the values of the inputs.
A wrong pair gives a false goal. For such a goal `omega` of Lean has no limit, so the last step is `omegaBounded`. -/
syntax "wordArith" : tactic
macro_rules
  | `(tactic| wordArith) => `(tactic| (
    simp (disch := decide) only [*, strict, add, sub, band, bor, bxor, extractBits, resizeVal, shift, compareVal, choose,
      requireBit, Carry.zero, Overflow.eval, uaddo, uadd, usub, WordArith.sadd, WordArith.ssub, poison_left,
      poison_right, poison_carry, BitVec.add_zero, BitVec.sub_zero, Nat.reduceMul,
      BitVec.reduceToNat, Nat.reduceLT, ofBool_beq_zero, ofBool_eq_one', Bool.false_eq_true, ↓reduceIte]
    first
      | (simp only [Refines]; done)
      | (simp only [uadd_less, usub_less, Refines]; done)
      | dropFlag
      | (simp only [Refines]; apply BitVec.eq_of_toNat_eq)
      | (wordConditions; wordCases <;> simp only [Refines] <;> apply BitVec.eq_of_toNat_eq)
    all_goals wordConditions
    all_goals wordCases
    all_goals omegaBounded))
theorem known_zero {x f z : BitVec w} (a : x &&& f = 0) (b : f &&& z = z) : x &&& z = 0 := by
  rw [← b, ← BitVec.and_assoc, a]; simp

theorem known_one {x f o : BitVec w} (a : x &&& f = f) (b : f &&& o = o) : x &&& o = o := by
  rw [← b, ← BitVec.and_assoc, a]

/-- Known bits of an operand decide each bit that a mask selects. -/
theorem known_mask {x m z o r : BitVec w} (a : x &&& z = 0) (b : x &&& o = o) (c : m &&& ~~~(z ||| o) = 0)
    (d : m &&& o = r) : m &&& x = r := by
  subst d
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have a := congrArg (·.getLsbD i) a
  have b := congrArg (·.getLsbD i) b
  have c := congrArg (·.getLsbD i) c
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, hi,
    decide_true, Bool.true_and] at a b c ⊢
  revert a b c
  cases x.getLsbD i <;> cases m.getLsbD i <;> cases z.getLsbD i <;> cases o.getLsbD i <;> decide

theorem known_all {x z : BitVec w} (a : x &&& z = 0) (b : z = BitVec.allOnes w) : x = 0 := by
  subst b; simpa using a

theorem zero_word {y : BitVec w} (h : y = 0) (x : BitVec w) :
    (y ^^^ x = x ∧ x ^^^ y = x) ∧ (y ||| x = x ∧ x ||| y = x) ∧ y + x = x ∧ x + y = x := by
  subst h; simp

/-- A masked word or a zero word from the facts about its bits. -/
syntax "knownWords" : tactic
macro_rules
  | `(tactic| knownWords) => `(tactic| (
    repeat cases ‹_ ∧ _›
    first
      | exact known_mask (known_zero (by assumption) (by assumption)) (known_one (by assumption) (by assumption))
          (by decide) (by decide)
      | (rw [BitVec.and_comm]
         exact known_mask (known_zero (by assumption) (by assumption)) (known_one (by assumption) (by assumption))
          (by decide) (by decide))
      | exact (zero_word (known_all (known_zero (by assumption) (by assumption)) (by decide)) _).1.1
      | exact (zero_word (known_all (known_zero (by assumption) (by assumption)) (by decide)) _).1.2
      | exact (zero_word (known_all (known_zero (by assumption) (by assumption)) (by decide)) _).2.1.1
      | exact (zero_word (known_all (known_zero (by assumption) (by assumption)) (by decide)) _).2.1.2
      | exact (zero_word (known_all (known_zero (by assumption) (by assumption)) (by decide)) _).2.2.1
      | exact (zero_word (known_all (known_zero (by assumption) (by assumption)) (by decide)) _).2.2.2))
end GMIR.WordArith
