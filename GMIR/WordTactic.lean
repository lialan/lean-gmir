import GMIR.Joint

/-! Proof tactics for small, registered scalar rules. These operate on
    refinement goals with explicit poison cases and guard hypotheses.
    The executable WordSym equality checker is independent of these tactics. -/
namespace GMIR
variable {w : Nat}

theorem andOrSum (x y : BitVec w) : (x &&& y) + (x ||| y) = x + y := by
  have split : (x &&& y) + (x &&& ~~~y) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; grind
  have join : (x &&& ~~~y) + y = x ||| y := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi] <;> grind
  rw [← join,← BitVec.add_assoc,split]

namespace WordSym

theorem bitEq (x y : BitVec w) :
    x = y ↔ ∀ i, i < w → x.getLsbD i = y.getLsbD i :=
  ⟨by rintro rfl i _; rfl, BitVec.eq_of_getLsbD_eq⟩

theorem subXor (x y : BitVec w) (h : y &&& x = y) : x - y = x ^^^ y := by
  simpa only [h] using subtractMask x y

macro "wordBits" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bitEq, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, BitVec.getLsbD_not] at *
  grind))

macro "wordEval" : tactic => `(tactic| (
  simp [Refines, band, bor, bxor, add, sub, strict,
    BitVec.add_eq_xor, BitVec.sub_eq_xor, andOrSum]))

/-- Rewrite arithmetic to bitwise operations only when the guard and
    input facts establish the side conditions. -/
macro "wordEq" : tactic => `(tactic| (
  simp -failIfUnchanged only [*, Facts.Contains, Bool.and_eq_true, beq_iff_eq] at *
  first
  | grind only
  | (simp -failIfUnchanged (disch := wordBits) only [BitVec.add_eq_or_of_and_eq_zero, subXor]
     all_goals wordBits)
  | grind))

macro "wordRefine" : tactic => `(tactic| (wordEval <;> wordEq))

end WordSym
end GMIR
