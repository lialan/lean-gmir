import GMIR.MaskFolds

namespace GMIR
open Expr
variable {w : Nat}

theorem covered {x y : BitVec w} {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : f.one ||| g.one = BitVec.allOnes w) : x ||| y = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (·.getLsbD i) h
  have h2 := congrArg (fun z : BitVec w => z.getLsbD i) hx.2.2
  have h3 := congrArg (fun z : BitVec w => z.getLsbD i) hy.2.2
  simp [hi] at *
  grind

theorem andOrSum (x y : BitVec w) : (x &&& y) + (x ||| y) = x + y := by
  have split : (x &&& y) + (x &&& ~~~y) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; grind
  have join : (x &&& ~~~y) + y = x ||| y := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi] <;> grind
  rw [← join,← BitVec.add_assoc,split]

def coverFolds (w : Nat) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let ab := bin .and a b
  let s := bin .and (bin .xor a b) (bin .xor a c)
  [⟨single [w,w] .always (bin .add ab (bin .or a b)) (bin .add a b), "andOrSum", by
      apply singleProof
      intro e _ _
      simp only [ab,a,b,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> try trivial
      exact andOrSum _ _⟩,
   ⟨single [w,w,w] (.cover w 1 2) (bin .or ab c) (bin .or a c), "coverOr", by
      apply singleProof
      intro e he hg
      simp only [ab,a,b,c,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        simp [Op.eval,band,bor,strict,Refines]
      have h := covered (hb ▸ he w 1) (hc ▸ he w 2) (eq_of_beq hg)
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have := congrArg (·.getLsbD i) h
      simp [hi] at this ⊢
      grind⟩,
   ⟨single [w,w,w] (.masks w 0 1 true) s (bin .and (bin .sub b a) c), "subsetDifference", by
      apply singleProof
      intro e he hg
      simp only [s,a,b,c,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> cases e.read w 2 <;>
        simp [Op.eval,band,bxor,sub,strict,Refines]
      rename_i x y z
      have h := contained (hb ▸ he w 1) (ha ▸ he w 0) (eq_of_beq hg)
      have eq := subtractMask y x
      rw [h] at eq
      rw [eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have := congrArg (·.getLsbD i) h
      simp at this ⊢
      grind⟩,
   ⟨single [w,w,w] (.masks w 2 1 true) (bin .xor ab (bin .and a c))
      (bin .and (bin .sub b c) a), "maskedDifference", by
      apply singleProof
      intro e he hg
      simp only [ab,a,b,c,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        simp [Op.eval,band,bxor,sub,strict,Refines]
      rename_i x y z
      have h := contained (hb ▸ he w 1) (hc ▸ he w 2) (eq_of_beq hg)
      have eq := subtractMask y z
      rw [h] at eq
      rw [eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp
      grind⟩,
   ⟨single [w,w,w] (.conj (.masks w 2 1 true) (.masks w 0 2 true))
      (bin .and (bin .xor a b) c) (bin .sub c a), "nestedDifference", by
      apply singleProof
      intro e he hg
      simp only [a,b,c,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        simp [Op.eval,band,bxor,sub,strict,Refines]
      rename_i x y z
      have h := Bool.and_eq_true_iff.mp hg
      have h1 := contained (hb ▸ he w 1) (hc ▸ he w 2) (eq_of_beq h.1)
      have h2 := contained (hc ▸ he w 2) (ha ▸ he w 0) (eq_of_beq h.2)
      have eq := subtractMask z x
      rw [h2] at eq
      rw [eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have l := congrArg (·.getLsbD i) h1
      have r := congrArg (·.getLsbD i) h2
      simp at l r ⊢
      grind⟩] ++
  ([true,false].map fun useOnes =>
    let g := fun i => if useOnes then Guard.cover w i 2 else Guard.masks w i 2 true
    ⟨single [w,w,w] (.conj (g 0) (g 1)) s (bin .and (bin .sub (lit (BitVec.allOnes w)) a) b),
      "coveredDifference", by
      apply singleProof
      intro e he hg
      simp only [s,a,b,c,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        simp [Op.eval,band,bxor,sub,strict,Refines,allOnesSub]
      have h := Bool.and_eq_true_iff.mp hg
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases useOnes
      · have l := contained (hc ▸ he w 2) (ha ▸ he w 0) (eq_of_beq h.1)
        have r := contained (hc ▸ he w 2) (hb ▸ he w 1) (eq_of_beq h.2)
        have p := congrArg (·.getLsbD i) l
        have q := congrArg (·.getLsbD i) r
        simp [hi] at p q ⊢
        grind
      · have l := covered (ha ▸ he w 0) (hc ▸ he w 2) (eq_of_beq h.1)
        have r := covered (hb ▸ he w 1) (hc ▸ he w 2) (eq_of_beq h.2)
        have p := congrArg (·.getLsbD i) l
        have q := congrArg (·.getLsbD i) r
        simp [hi] at p q ⊢
        grind⟩)

end GMIR
