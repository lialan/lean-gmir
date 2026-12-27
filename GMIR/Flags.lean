import GMIR.Program

/-!
The meaning of the arithmetic flags in a complete program (I01).

A flagged instruction is `requireBit condition value`: the value, or poison if the
condition fails. The renderer (`flag_tree` in `integration/region_program.py`)
writes the instructions of this file, and `tests/test_flags.py` makes Lean compare
each rendered instruction with the definition here.

Each `_iff` theorem says when the condition holds, in integers and with the words
of LangRef. It holds for each width, so also for width one. For two flags, the
conditions are independent: the result is defined only if both hold.

A flag never gives undefined behavior, and it removes none (`traps_flag`).
Division by zero, a poison divisor and signed division overflow are the subject
of I04. `Expr.traps` decides them before the program reads the value, so the
theorems about `exact` say nothing about an instruction that traps.
-/

namespace GMIR.Flags

variable {w v : Nat}

/-- Disjoint masks establish the promise on an OR of the masked values. -/
theorem maskedDisjoint (x y a b : BitVec w) (h : a &&& b = 0#w) :
    (x &&& a) &&& (y &&& b) = 0#w := by
  rw [BitVec.and_assoc, ← BitVec.and_assoc a, BitVec.and_comm a y,
      BitVec.and_assoc y, h, BitVec.and_zero, BitVec.and_zero]

/-- `x` is a value of the signed type of width `w`. -/
abbrev Signed (w : Nat) (x : Int) : Prop := -2 ^ (w - 1) ≤ x ∧ x < 2 ^ (w - 1)

/-- The condition `c` holds exactly if `p` holds: it guards each value in that way. -/
def Means (e : Env) (c : Expr 1) (p : Prop) : Prop :=
  ∀ {n : Nat} (x : Expr n), (p → (Expr.requireBit c x).eval e = x.eval e) ∧
    (¬p → (Expr.requireBit c x).eval e = .poison)

/-! ## The conditions -/

def fits (op : Overflow) (a b : Expr w) : Expr 1 := .cmp .eq (.overflow op a b) (.lit 0)
def back (signed : Bool) (a : Expr v) (r : Expr w) : Expr 1 := .cmp .eq a (.resize signed r)
def whole (signed : Bool) (a b : Expr w) : Expr 1 :=
  .cmp .eq (.division signed false true a b) (.lit 0)
def natural (a : Expr v) : Expr 1 := .cmp .sge a (.lit 0)
def apart (a b : Expr w) : Expr 1 := .cmp .eq (.bin .and a b) (.lit 0)

/-! ## The flagged instructions, as the renderer writes them -/

def addNUW (a b : Expr w) : Expr w := .requireBit (fits .uadd a b) (.bin .add a b)
def addNSW (a b : Expr w) : Expr w := .requireBit (fits .sadd a b) (.bin .add a b)
def addBoth (a b : Expr w) : Expr w := .requireBit (fits .sadd a b) (addNUW a b)
def subNUW (a b : Expr w) : Expr w := .requireBit (fits .usub a b) (.bin .sub a b)
def subNSW (a b : Expr w) : Expr w := .requireBit (fits .ssub a b) (.bin .sub a b)
def subBoth (a b : Expr w) : Expr w := .requireBit (fits .ssub a b) (subNUW a b)
def mulNUW (a b : Expr w) : Expr w := .requireBit (fits .umul a b) (.bin .mul a b)
def mulNSW (a b : Expr w) : Expr w := .requireBit (fits .smul a b) (.bin .mul a b)
def mulBoth (a b : Expr w) : Expr w := .requireBit (fits .smul a b) (mulNUW a b)
def udivExact (a b : Expr w) : Expr w := .requireBit (whole false a b) (.division false false false a b)
def sdivExact (a b : Expr w) : Expr w := .requireBit (whole true a b) (.division true false false a b)
def truncNUW (w : Nat) (a : Expr v) : Expr w :=
  .requireBit (back false a (.resize false a : Expr w)) (.resize false a)
def truncNSW (w : Nat) (a : Expr v) : Expr w :=
  .requireBit (back true a (.resize false a : Expr w)) (.resize false a)
def truncBoth (w : Nat) (a : Expr v) : Expr w :=
  .requireBit (back true a (.resize false a : Expr w)) (truncNUW w a)
def zextNNEG (w : Nat) (a : Expr v) : Expr w := .requireBit (natural a) (.resize false a)
def orDisjoint (a b : Expr w) : Expr w := .requireBit (apart a b) (.bin .or a b)

/-! ## What each condition means -/

theorem means_of_bool {e : Env} {c : Expr 1} {b : Bool} {p : Prop}
    (h : c.eval e = .val (BitVec.ofBool b)) (i : b = true ↔ p) : Means e c p := by
  intro n x
  simp only [Expr.eval, h, requireBit, choose]
  cases b
  · exact ⟨fun hp => absurd (i.mpr hp) (by decide), fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun hp => absurd (i.mp rfl) hp⟩

/-- Two flags are two independent conditions. -/
theorem Means.both {e : Env} {c d : Expr 1} {p q : Prop} (hc : Means e c p) (hd : Means e d q)
    {n : Nat} (x : Expr n) :
    (p ∧ q → (Expr.requireBit d (.requireBit c x)).eval e = x.eval e) ∧
    (¬(p ∧ q) → (Expr.requireBit d (.requireBit c x)).eval e = .poison) := by
  refine ⟨fun h => ((hd _).1 h.2).trans ((hc x).1 h.1), fun h => ?_⟩
  by_cases hq : q
  · exact ((hd _).1 hq).trans ((hc x).2 fun hp => h ⟨hp, hq⟩)
  · exact (hd _).2 hq

section
variable (e : Env) {a b : Expr w} {x y : BitVec w}

theorem fits_eval (op : Overflow) {o : Bool} (h : (op.eval (a.eval e) (b.eval e)).2 = .val (BitVec.ofBool o)) :
    (fits op a b).eval e = .val (BitVec.ofBool !o) := by
  simp only [fits, Expr.eval, h, compareVal]
  cases o <;> rfl

variable (ha : a.eval e = .val x) (hb : b.eval e = .val y)
include ha hb

/-- `nuw G_ADD`: the unsigned sum fits. -/
theorem add_nuw_iff : Means e (fits .uadd a b) (x.toNat + y.toNat < 2 ^ w) := by
  refine means_of_bool (fits_eval e .uadd (o := x.uaddOverflow y) ?_) ?_
  · simp only [ha, hb, Overflow.eval, uaddo]
  · simp [BitVec.uaddOverflow]

/-- `nsw G_ADD`: the signed sum fits. -/
theorem add_nsw_iff : Means e (fits .sadd a b) (Signed w (x.toInt + y.toInt)) := by
  refine means_of_bool (fits_eval e .sadd (o := x.saddOverflow y) ?_) ?_
  · simp only [ha, hb, Overflow.eval]
  · simp only [BitVec.saddOverflow, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega

/-- `nuw G_SUB`: the unsigned difference is not negative. -/
theorem sub_nuw_iff : Means e (fits .usub a b) (y.toNat ≤ x.toNat) := by
  refine means_of_bool (fits_eval e .usub (o := x.usubOverflow y) ?_) ?_
  · simp only [ha, hb, Overflow.eval]
  · simp [BitVec.usubOverflow]

/-- `nsw G_SUB`: the signed difference fits. -/
theorem sub_nsw_iff : Means e (fits .ssub a b) (Signed w (x.toInt - y.toInt)) := by
  refine means_of_bool (fits_eval e .ssub (o := x.ssubOverflow y) ?_) ?_
  · simp only [ha, hb, Overflow.eval]
  · simp only [BitVec.ssubOverflow, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega

/-- `nuw G_MUL`: the unsigned product fits. -/
theorem mul_nuw_iff : Means e (fits .umul a b) (x.toNat * y.toNat < 2 ^ w) := by
  refine means_of_bool (fits_eval e .umul (o := x.umulOverflow y) ?_) ?_
  · simp only [ha, hb, Overflow.eval]
  · simp [BitVec.umulOverflow]

/-- `nsw G_MUL`: the signed product fits. -/
theorem mul_nsw_iff : Means e (fits .smul a b) (Signed w (x.toInt * y.toInt)) := by
  refine means_of_bool (fits_eval e .smul (o := x.smulOverflow y) ?_) ?_
  · simp only [ha, hb, Overflow.eval]
  · simp only [BitVec.smulOverflow, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    generalize x.toInt * y.toInt = z
    omega

/-- `exact G_UDIV`: the dividend is a multiple of the divisor. -/
theorem udiv_exact_iff : Means e (whole false a b) (y.toNat ∣ x.toNat) := by
  refine means_of_bool (b := x % y == 0) ?_ ?_
  · simp [whole, Expr.eval, ha, hb, strict, divRem, compareVal]
  · rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_umod, Nat.dvd_iff_mod_eq_zero]
    simp

/-- `exact G_SDIV`: the signed quotient is not rounded. -/
theorem sdiv_exact_iff : Means e (whole true a b) (y.toInt ∣ x.toInt) := by
  refine means_of_bool (b := x.srem y == 0) ?_ ?_
  · simp [whole, Expr.eval, ha, hb, strict, divRem, compareVal]
  · rw [beq_iff_eq, ← BitVec.toInt_inj, BitVec.toInt_srem, Int.dvd_iff_tmod_eq_zero]
    simp

/-- `disjoint G_OR`: no bit is set in both operands. -/
theorem or_disjoint_iff : Means e (apart a b) (∀ i, ¬(x.getLsbD i = true ∧ y.getLsbD i = true)) := by
  refine means_of_bool (b := x &&& y == 0) ?_ ?_
  · simp [apart, Expr.eval, ha, hb, Op.eval, band, strict, compareVal]
  · rw [beq_iff_eq]
    refine ⟨fun h i => ?_, fun h => BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩
    · have := congrArg (BitVec.getLsbD · i) h
      simpa using this
    · simpa using h i

end

section
variable (e : Env) {a : Expr v} {x : BitVec v} (ha : a.eval e = .val x)
include ha

/-- `nuw G_TRUNC`: each bit that the truncation removes is zero. -/
theorem trunc_nuw_iff (h : w ≤ v) :
    Means e (back false a (.resize false a : Expr w)) (x.toNat < 2 ^ w) := by
  refine means_of_bool (b := x == (x.setWidth w).setWidth v) ?_ ?_
  · simp [back, Expr.eval, ha, resizeVal, compareVal]
  · rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have : x.toNat % 2 ^ w % 2 ^ v = x.toNat % 2 ^ w :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
        (Nat.pow_le_pow_right (by decide) h))
    rw [this]
    exact ⟨fun q => q ▸ Nat.mod_lt _ (Nat.two_pow_pos w), fun q => (Nat.mod_eq_of_lt q).symm⟩

/-- `nsw G_TRUNC`: the signed value does not change. Each removed bit is the sign of the result. -/
theorem trunc_nsw_iff (h : w ≤ v) :
    Means e (back true a (.resize false a : Expr w)) ((x.setWidth w).toInt = x.toInt) := by
  refine means_of_bool (b := x == (x.setWidth w).signExtend v) ?_ ?_
  · simp [back, Expr.eval, ha, resizeVal, compareVal]
  · rw [beq_iff_eq, ← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le h]
    exact eq_comm

/-- `nneg G_ZEXT`: the operand is not negative as a signed value. -/
theorem zext_nneg_iff : Means e (natural a) (0 ≤ x.toInt) := by
  refine means_of_bool (b := (0 : BitVec v).sle x) ?_ ?_
  · simp [natural, Expr.eval, ha, compareVal]
  · simp [BitVec.sle]

end

/-! ## Poison, undefined behavior and refinement -/

/-- A flag is monotone in the value: a condition on poison is poison, not undefined behavior. -/
theorem poison_condition (e : Env) {c : Expr 1} (h : c.eval e = .poison) (x : Expr w) :
    (Expr.requireBit c x).eval e = .poison := by
  simp only [Expr.eval, h, requireBit, choose]

/-- To drop a flag is a refinement for each operation and each condition. -/
theorem drop (e : Env) (c : Expr 1) (x : Expr w) :
    Refines ((Expr.requireBit c x).eval e) (x.eval e) := by
  simp only [Expr.eval]
  cases c.eval e with
  | poison => trivial
  | val k =>
    simp only [requireBit, choose]
    split
    · cases x.eval e <;> first | trivial | rfl
    · trivial

/-- To add a flag is a refinement only if the condition holds where the value is defined. -/
theorem introduce_wrong (e : Env) {c : Expr 1} {p : Prop} (m : Means e c p) (np : ¬p)
    {x : Expr w} {k : BitVec w} (h : x.eval e = .val k) :
    ¬Refines (x.eval e) ((Expr.requireBit c x).eval e) := by
  rw [(m x).2 np, h]
  exact id

theorem disjoint_eval (x y : BitVec w) (r : Value w) :
    requireBit (compareVal .eq (band (.val x) (.val y)) (.val 0)) r =
      if x &&& y = 0 then r else .poison := by
  simp only [band, strict, compareVal, requireBit, choose]
  by_cases h : x &&& y = 0
  · have k : (x &&& y == 0) = true := beq_iff_eq.mpr h
    rw [k, ite_eq_left h]
    rfl
  · have k : (x &&& y == 0) = false := beq_eq_false_iff_ne.mpr h
    rw [k, ite_eq_right h]
    rfl

/-- Without a common bit, OR is a sum without carries. -/
theorem disjointAdd (a b : Value w) :
    Refines (requireBit (compareVal .eq (band a b) (.val 0)) (bor a b)) (add a b) := by
  cases a <;> cases b <;> try trivial
  rename_i x y
  rw [disjoint_eval]
  split
  · rename_i h
    exact (BitVec.add_eq_or_of_and_eq_zero x y h).symm
  · trivial

theorem disjointXor (a b : Value w) :
    Refines (requireBit (compareVal .eq (band a b) (.val 0)) (bor a b)) (bxor a b) := by
  cases a <;> cases b <;> try trivial
  rename_i x y
  rw [disjoint_eval]
  split
  · rename_i h
    show x ||| y = x ^^^ y
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have k := congrArg (BitVec.getLsbD · i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor] at k ⊢
    revert k
    cases x.getLsbD i <;> cases y.getLsbD i <;> simp
  · trivial

/-- A flag does not change when an instruction traps. -/
theorem traps_flag (e : Env) (c : Expr 1) (x : Expr w) :
    (Expr.requireBit c x).traps e = x.traps e := by
  simp only [Expr.traps]

end GMIR.Flags
