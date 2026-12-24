import GMIR.FPGuard
import Lean.Elab.Tactic

/-!
The tactic for rewrites with G_FCMP, G_IS_FPCLASS and G_FCOPYSIGN (Phase 2.9, B1), and with a value flag (C2).

`integration/float_proof.py` writes one theorem for each local statement. After the
poison cases, `fpFold` moves the sign operations out of the comparisons and the
classes, splits on the condition of each value flag (GMIR/FPGuard.lean) and on each
remaining relation and class, and decides the rest.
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

/-! ## Evaluation -/

/-- The shift that puts a bf16 pattern into the upper half of an f32 pattern. -/
theorem upper_half (x : BitVec 32) : shift (· <<< ·) (.val x) (.val 16#32) = .val (x <<< 16#32) := rfl

/-- Evaluate the operations of the goal, and move the sign operations out of the classes and relations. -/
macro "fpEval" : tactic => `(tactic|
  (try simp only [FPGuard.guarded, FPBits.compare, FPBits.classify, FPBits.signOp, FPBits.copySign, strict, band, bor, bxor, add, sub,
      compareVal, choose, requireBit, resizeVal, Refines, Value.val.injEq, upper_half,
      min16, min32, min64, max16, max32, max64, Bool.false_eq_true, ite_false, ite_true]
   try simp only [class_neg ok16, class_neg ok32, class_neg ok64, class_abs ok16, class_abs ok32, class_abs ok64,
      order_neg ok16, order_neg ok32, order_neg ok64, order_zero ok16, order_zero ok32, order_zero ok64,
      order_zero_left ok16, order_zero_left ok32, order_zero_left ok64, minus_zero ok16, minus_zero ok32,
      minus_zero ok64, order_self, copy_self]))

open Lean Elab Tactic in
/-- Evaluate the class of a literal, or split on the first of these in the goal: a relation, a class, the
condition of a select. -/
elab "fpSplit" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let closed (n : Name) (k : Nat) (e : Lean.Expr) := e.isAppOfArity n k && !e.hasLooseBVars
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
    throwError "no relation, no class and no condition"

/-- Split on each relation and each class of the goal, and decide the rest. -/
macro "fpClose" : tactic => `(tactic|
  (repeat' fpSplit
   all_goals first
     | decide
     | rfl
     | (exfalso; omega)
     | (simp_all; done)
     | (simp_all; omega)))

/-- The equation of a rewrite after the poison cases. -/
macro "fpFold" : tactic => `(tactic|
  (try simp only [FPGuard.guard_select, FPGuard.guard_select']
   fpEval
   first
     | done
     | rfl
     | (fpGuard
        all_goals first
          | exact True.intro
          | rfl
          | (simp only [FPGuard.convert_signed, *]; simp only [convert]; done)
          | fpClose)
     | fpClose))

end GMIR.FPFold
