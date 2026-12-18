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
    ⟨single [w,w,w,w] g src (bin .or x a), "combineOr", by cases cover <;> wordRule w 4⟩) ++
  ([true,false].map fun left =>
    let g := if left then Guard.conj (.ones w 2) (.masks w 3 1 true) else .conj (.ones w 3) m
    let t := if left then bin .sub c d else bin .sub (lit (BitVec.allOnes w)) c
    ⟨single [w,w,w,w] g src (bin .or t a), "combineComplement", by cases left <;> wordRule w 4⟩)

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

def combined :=
  let a : Expr 1 := input 0
  let b : Expr 1 := input 1
  let r := @single 1 [1,1] (.ones 1 1)
  [⟨r (bin .add a b) (bin .sub (lit 1) a), "combineBool", by wordRule 1 2⟩,
   ⟨r (bin .add a b) (bin .xor (lit 1) a), "combineBool", by wordRule 1 2⟩,
   ⟨r (bin .xor a b) (bin .add (lit 1) a), "combineBool", by wordRule 1 2⟩] ++
  [8,16,32,64].flatMap combineOr

end GMIR
