import GMIR.Cover
import GMIR.Tuples

namespace GMIR
open Expr

def combineOr (w : Nat) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let d : Expr w := input 3
  let x := bin .xor c d
  let src := bin .or (bin .and a b) x
  let m := Guard.masks w 2 1 true
  ([true,false].map fun cover =>
    let g := if cover then Guard.conj (.cover w 1 3) m else .conj m (.masks w 0 3 true)
    ⟨single [w,w,w,w] g src (bin .or x a), "combineOr", by
      apply singleProof
      intro e he hg
      simp only [src,x,a,b,c,d,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        cases hd : e.read w 3 <;> try trivial
      simp only [Op.eval,band,bor,bxor,strict,Refines]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases cover <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,Guard.holds,m,
        Bool.and_eq_true,beq_iff_eq] at hg
      · have h := contained (hb ▸ he w 1) (hc ▸ he w 2) hg.1
        have k := contained (hd ▸ he w 3) (ha ▸ he w 0) hg.2
        have p := congrArg (·.getLsbD i) h
        have q := congrArg (·.getLsbD i) k
        simp at p q ⊢
        grind
      · have h := covered (hb ▸ he w 1) (hd ▸ he w 3) hg.1
        have k := contained (hb ▸ he w 1) (hc ▸ he w 2) hg.2
        have p := congrArg (·.getLsbD i) h
        have q := congrArg (·.getLsbD i) k
        simp [hi] at p q ⊢
        grind⟩) ++
  ([true,false].map fun left =>
    let g := if left then Guard.conj (.ones w 2) (.masks w 3 1 true) else .conj (.ones w 3) m
    let t := if left then bin .sub c d else bin .sub (lit (BitVec.allOnes w)) c
    ⟨single [w,w,w,w] g src (bin .or t a), "combineComplement", by
      apply singleProof
      intro e he hg
      simp only [src,x,a,b,c,d,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        cases hd : e.read w 3 <;> try trivial
      have cc := he w 2
      have dd := he w 3
      rw [hc] at cc
      rw [hd] at dd
      cases left <;> simp only [g,t,Bool.false_eq_true,ite_false,ite_true,Guard.holds,m,
        Bool.and_eq_true,beq_iff_eq,Expr.eval,Op.eval,band,bor,bxor,sub,strict,Refines,c,d,hc,hd] at hg ⊢
      · rw [allOne dd hg.1,allOnesSub]
        have h := contained (hb ▸ he w 1) (hc ▸ he w 2) hg.2
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have p := congrArg (·.getLsbD i) h
        simp [hi] at p ⊢
        grind
      · rw [allOne cc hg.1,allOnesSub]
        have h := contained (hb ▸ he w 1) (hd ▸ he w 3) hg.2
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have p := congrArg (·.getLsbD i) h
        simp [hi] at p ⊢
        grind⟩)

def combineBool (s t : Op)
    (h : ∀ a : BitVec 1, s.eval (.val a) (.val 1) = t.eval (.val 1) (.val a))
    (hp : ∀ a : Value 1, s.eval .poison a = .poison ∧ s.eval a .poison = .poison) : Checked :=
  let a : Expr 1 := input 0
  let b : Expr 1 := input 1
  ⟨single [1,1] (.ones 1 1) (bin s a b) (bin t (lit 1) a), "combineBool", by
    apply singleProof
    intro e he hg
    simp only [a,b,Expr.eval]
    have hh := he 1 1
    cases e.read 1 0 with
    | poison => rw [(hp _).1]; trivial
    | val x =>
      cases hb : e.read 1 1 with
      | poison => rw [(hp _).2]; trivial
      | val y =>
        rw [hb] at hh
        rw [allOne hh (eq_of_beq hg),show BitVec.allOnes 1 = 1 by decide,h]
        exact selfRefines _⟩

def combined := [combineBool .add .sub (by decide) (by intro a; cases a <;> exact ⟨rfl,rfl⟩),
                 combineBool .add .xor (by decide) (by intro a; cases a <;> exact ⟨rfl,rfl⟩),
                 combineBool .xor .add (by decide) (by intro a; cases a <;> exact ⟨rfl,rfl⟩)] ++
  [8,16,32,64].flatMap combineOr

end GMIR
