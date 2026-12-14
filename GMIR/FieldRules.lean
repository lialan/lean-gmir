import GMIR.Catalog

namespace GMIR
open Expr

theorem extractInsert {w v : Nat} (i : Nat) (h : i + v ≤ w) (a : Value w) (b : Value v) :
    Refines (extractBits i (insertBits i a b)) b := by
  cases a <;> cases b <;> simp [insertBits,extractBits,Refines]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [show i + k < w by omega, show ¬i + k < i by omega,hk]

theorem extractMerge {w : Nat} (a b : Expr w) (e : Env) :
    Refines ((Expr.extract w (.merge (.more a (.last b)) : Expr (2*w)) : Expr w).eval e) (b.eval e) := by
  simp only [Expr.eval, Pieces.eval]
  cases a.eval e <;> cases b.eval e <;> simp [resizeVal,extractBits,Refines]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [show w + k < 2*w by omega, hk]

theorem mergeParts {w : Nat} (a : Expr (2*w)) (e : Env) :
    (Expr.merge (.more (.part a 0 : Expr w) (.last (.part a 1))) : Expr (2*w)).eval e = a.eval e := by
  simp only [Expr.eval, Pieces.eval]
  cases a.eval e <;> simp [resizeVal,extractBits]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases h : k < w
  · simp [h,hk]
  · simp [h,hk, show k - w < w by omega,show k - w < 2*w by omega,show w + (k-w) = k by omega]

def fieldRules (w : Nat) : List Checked :=
  let a : Expr (2*w) := input 0
  let b : Expr w := input 1
  let x : Expr w := input 0
  let parts : Expr (2*w) := merge (.more (part a 0 : Expr w) (.last (part a 1)))
  let pair : Expr (2*w) := merge (.more x (.last b))
  [⟨single [2*w] .always parts a, "mergeParts", by
      apply singleProof
      intro e _ _
      rw [show parts.eval e = a.eval e from mergeParts a e]
      cases a.eval e <;> trivial⟩,
   ⟨single [w,w] .always (extract w pair) b, "extractMerge", by
      apply singleProof
      exact fun e _ _ => extractMerge x b e⟩,
   ⟨single [2*w,w] .always (extract w (insert w a b)) b, "extractInsert", by
      apply singleProof
      exact fun e _ _ => extractInsert w (by omega) (e.read (2*w) 0) (e.read w 1)⟩]

end GMIR
