import GMIR.FPCompare
import Lean.Elab.Tactic

/-!
The tactic for rewrites with G_FCMP, G_IS_FPCLASS and G_FCOPYSIGN (Phase 2.9, B1), and with a value flag (C2).

`integration/float_proof.py` writes one theorem for each local statement. After the
poison cases, `fpFold` moves the sign operations out of the comparisons and the
classes, splits on each remaining relation and class, and decides the rest.

A value flag is a guard: `clean b` is poison if the forbidden bit `b` is 1. The split on `b` comes first. If `b` is 1,
the source is poison. Else `b = 0` stays as a fact, and the later splits use it.
-/

namespace GMIR.FPFold
open FPBits RegionCore

/-! The literals that `integration/region_float.py` writes for the sign operations. -/
theorem min16 : (0x8000#16) = BitVec.intMin 16 := rfl
theorem min32 : (0x80000000#32) = BitVec.intMin 32 := rfl
theorem min64 : (0x8000000000000000#64) = BitVec.intMin 64 := rfl
theorem max16 : (0x7fff#16) = ~~~(BitVec.intMin 16) := by decide
theorem max32 : (0x7fffffff#32) = ~~~(BitVec.intMin 32) := by decide
theorem max64 : (0x7fffffffffffffff#64) = ~~~(BitVec.intMin 64) := by decide

theorem ok16 : supported 16 = true := by decide
theorem ok32 : supported 32 = true := by decide
theorem ok64 : supported 64 = true := by decide

theorem order_zero_left {w : Nat} (h : supported w = true) (x : BitVec w) :
    orderBit 0#w x = [8, 1, 4, 0, 2, 0, 0, 0, 8][zeroOrder (classBit x)]! := by
  have z := order_zero h x
  rcases order_cases x 0#w with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;>
    rw [a] at z <;> rw [b, ← z] <;> rfl

theorem minus_zero {w : Nat} (h : supported w = true) (x : BitVec w) :
    orderBit x (BitVec.intMin w) = zeroOrder (classBit x) := by
  have z : orderBit x (BitVec.intMin w) = orderBit x 0#w := by
    have p : 0 < w := by
      rcases Nat.eq_zero_or_pos w with r | r
      · subst r; exact absurd h (by decide)
      · exact r
    have m : key (BitVec.intMin w) = key (0#w) := by
      have a := key_neg p (0#w)
      rw [BitVec.zero_xor] at a
      rw [a]
      simp [key, magnitude]
    have c : classBit (BitVec.intMin w) = 32 ∧ classBit (0#w) = 64 := by
      simp only [supported, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl | rfl <;> decide +kernel
    by_cases n : classBit x ≤ 2
    · simp [orderBit, n]
    · rw [order_key p _ _ (by omega) (by omega), order_key p _ _ (by omega) (by omega), m]
  rw [z, order_zero h]

/-- `x &&& mask` with a mask below the exponent of 1 is not a NaN. -/
theorem small_class {w k : Nat} (x : BitVec w) (n : x.toNat < k)
    (le : k ≤ 2 ^ (w - 1) - 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52)) : 2 < classBit x := by
  have m : magnitude x ≤ x.toNat := Nat.mod_le _ _
  unfold classBit
  dsimp only
  rw [ite_eq_right (by omega)]
  repeat' split
  all_goals decide

/-! ## The guard of a value flag -/

/-- The condition that `integration/float_flags.py` writes for a forbidden bit `b`. -/
def clean (b : Value 1) : Value 1 := requireBit (compareVal .eq (Overflow.uadd.eval b b).2 (.val 0#1)) (add b b)

theorem clean_def (b : Value 1) : requireBit (compareVal .eq (Overflow.uadd.eval b b).2 (.val 0#1)) (add b b) = clean b := rfl
theorem clean_poison : clean .poison = .poison := rfl
theorem clean_one : clean (.val 1#1) = .poison := rfl
theorem clean_zero : clean (.val 0#1) = .val 0#1 := rfl
theorem choose_poison {w : Nat} (x y : Value w) : choose .poison x y = .poison := rfl
theorem choose_zero {w : Nat} (x y : Value w) : choose (.val 0#1) x y = y := rfl

theorem bit_cases (b : BitVec 1) : b = 1#1 ∨ b = 0#1 := by revert b; decide
theorem or_zero (a b : BitVec 1) : a ||| b = 0#1 ↔ a = 0#1 ∧ b = 0#1 := by revert a b; decide
theorem or_one (a b : BitVec 1) : a ||| b = 1#1 ↔ a = 1#1 ∨ b = 1#1 := by revert a b; decide
theorem bool_one (b : Bool) : BitVec.ofBool b = 1#1 ↔ b = true := by cases b <;> decide
theorem bool_zero (b : Bool) : BitVec.ofBool b = 0#1 ↔ b = false := by cases b <;> decide

/-- `nneg`: the signed and the unsigned number of the bits are equal. -/
theorem nonneg {w : Nat} {x : BitVec w} (h : x.slt 0#w = false) : x.toInt = (x.toNat : Int) := by
  have p : 0 ≤ x.toInt := by simpa [BitVec.slt] using h
  have lt := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at p ⊢
  by_cases c : 2 * x.toNat < 2 ^ w
  · rw [ite_eq_left c]
  · rw [ite_eq_right c] at p; omega

/-- The two masks of `nnan`, without and with `ninf`, as the test of `order_cases`. -/
theorem nan_zero {w : Nat} (x : BitVec w) : (classBit x &&& 3 != 0) = false ↔ ¬ classBit x ≤ 2 := by
  rcases class_cases x with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
theorem nan_inf_zero {w : Nat} (x : BitVec w) :
    (classBit x &&& 519 != 0) = false ↔ ¬ classBit x ≤ 2 ∧ (classBit x &&& 516 != 0) = false := by
  rcases class_cases x with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- The shift that puts a bf16 pattern into the upper half of an f32 pattern. -/
theorem upper_half (x : BitVec 32) : shift (· <<< ·) (.val x) (.val 16#32) = .val (x <<< 16#32) := rfl

theorem zero_one : ((0#1 : BitVec 1) = 1) = False := by decide

/-- Evaluate the operations of the goal, and move the sign operations out of the classes and relations. -/
macro "fpEval" : tactic => `(tactic|
  (try simp only [FPBits.compare, FPBits.classify, FPBits.signOp, FPBits.copySign, strict, band, bor, bxor, add, sub,
      compareVal, choose, convert, requireBit, resizeVal, Refines, Value.val.injEq, clean_poison, clean_zero, zero_one, upper_half,
      min16, min32, min64, max16, max32, max64, Bool.false_eq_true, ite_false, ite_true]
   try simp only [class_neg ok16, class_neg ok32, class_neg ok64, class_abs ok16, class_abs ok32, class_abs ok64,
      order_neg ok16, order_neg ok32, order_neg ok64, order_zero ok16, order_zero ok32, order_zero ok64,
      order_zero_left ok16, order_zero_left ok32, order_zero_left ok64, minus_zero ok16, minus_zero ok32,
      minus_zero ok64, order_self, copy_self]))

open Lean Elab Tactic in
/-- Evaluate the class of a literal, or split on the first of these in the goal: a guard, a relation, a class, the
condition of a select. -/
elab "fpSplit" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let closed (n : Name) (k : Nat) (e : Lean.Expr) := e.isAppOfArity n k && !e.hasLooseBVars
  let guard (e : Lean.Expr) := closed ``clean 1 e && (e.getArg! 0).isAppOfArity ``Value.val 2
  let literal (e : Lean.Expr) := closed ``FPBits.classBit 2 e && (e.getArg! 1).isAppOfArity ``BitVec.ofNat 2
  if let some e := t.find? literal then
    let a ← Term.exprToSyntax (e.getArg! 1)
    for c in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] do
      let v := Syntax.mkNumLit (toString c)
      try
        withoutRecover <| evalTactic (←
          `(tactic| (have h : FPBits.classBit $a = $v := by decide +kernel); simp only [h]; clear h))
        return
      catch _ => pure ()
    throwError "no class of a literal"
  else if let some e := t.find? guard then
    let b ← Term.exprToSyntax ((e.getArg! 0).getArg! 1)
    evalTactic (← `(tactic|
      (rcases bit_cases $b with h | h <;> simp only [h] <;> (try simp only [clean_one, choose_poison]) <;>
        (try simp only [or_zero, or_one, bool_zero, bool_one, nan_zero, nan_inf_zero] at h) <;> fpEval <;> (try simp only [nonneg h]))))
  else if let some e := t.find? (closed ``FPBits.orderBit 3) then
    let a ← Term.exprToSyntax (e.getArg! 1)
    let b ← Term.exprToSyntax (e.getArg! 2)
    evalTactic (← `(tactic|
      (rcases FPBits.order_cases $a $b with
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ <;>
        simp only [h1, h2] at * <;> clear h1 h2)))
  else if let some e := t.find? (closed ``FPBits.classBit 2) then
    let a ← Term.exprToSyntax (e.getArg! 1)
    evalTactic (← `(tactic|
      (rcases FPBits.class_cases $a with h | h | h | h | h | h | h | h | h | h <;> simp only [h] at * <;> clear h)))
  else if let some e := t.find? (closed ``ite 5) then
    let c ← Term.exprToSyntax (e.getArg! 1)
    evalTactic (← `(tactic| (by_cases h : $c <;> simp only [h, ite_true, ite_false] <;> fpEval)))
  else
    throwError "no guard, no relation, no class and no condition"

/-- The equation of a rewrite after the poison cases. -/
macro "fpFold" : tactic => `(tactic|
  (fpEval
   first
     | done
     | rfl
     | (repeat' fpSplit
        all_goals first
          | decide
          | rfl
          | (exfalso; omega)
          | (simp_all; done)
          | (simp_all; omega))))

end GMIR.FPFold
