import GMIR.Trailing

namespace GMIR
open Expr
variable {w : Nat}

theorem highZero {x : BitVec w} {f : Facts w} (hx : f.Contains (.val x))
    (h : top f.zero (w - 1)) : x = 0 ∨ x = 1 := by
  by_cases b : x.getLsbD 0
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases z : i = 0
    · subst i; simp [hi,b]
    simp [z,bitZero hx (topBit h hi (by omega))]
  left
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases z : i = 0
  · subst i; simp [b]
  simp [bitZero hx (topBit h hi (by omega))]

def alternative (w : Nat) (high : Bool) :=
  Guard.conj (if high then .high w 1 1 false else .trailing w 2 w 1 true) (.bound 1 w 2 true)

theorem unequal {a : BitVec 1} {b c : BitVec w} {e : Env} {high : Bool} (hw : 0 < w)
    (ha : (e.facts 1 0).Contains (.val a)) (hb : (e.facts w 1).Contains (.val b))
    (hc : (e.facts w 2).Contains (.val c))
    (hg : (alternative w high).holds e) (h : a = 1) : b ≠ c := by
  subst a
  intro eq
  subst c
  have hh := Bool.and_eq_true_iff.mp hg
  have lt : (e.facts 1 0).max < (e.facts w 2).min := of_decide_eq_true hh.2
  have h1 : 1 ≤ (e.facts 1 0).max := upper ha
  have h2 := lower hc
  cases high
  · have := smallSelf b.toNat (trailingBound hc hb hh.1)
    omega
  · rcases highZero hb hh.1 with h0|h0 <;> subst b
    · simp at h2; omega
    · change _ ≤ (1#w).toNat at h2
      rw [BitVec.toNat_one hw] at h2
      omega

def guardedSelect (w : Nat) (hw : 0 < w) (high : Bool) : List Checked :=
  let a : Expr 1 := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let d : Expr w := input 3
  let f : Expr w := input 4
  let s := cmp .eq (select a b c) c
  let g := alternative w high
  let t : Expr 1 := select a (lit 0) (lit 1)
  let check : Checked := ⟨single [1,w,w] g s t, "guardedCompare", by
    apply singleProof
    intro e he hg
    have ha := he 1 0
    have hb := he w 1
    have hc := he w 2
    simp only [a,b,c,s,t,Expr.eval]
    cases h : e.read 1 0 <;> try trivial
    rw [h] at ha
    simp only [choose]
    split
    · rename_i on
      cases p : e.read w 1 <;> cases q : e.read w 2 <;> try trivial
      rw [p] at hb
      rw [q] at hc
      simp [compareVal,Refines,BitVec.ofBool,unequal hw ha hb hc hg on]
    · cases e.read w 2 <;> simp [compareVal,Refines,BitVec.ofBool]⟩
  [check,⟨single [1,w,w,w,w] g (select s d f) (select a f d), "guardedSwap", by
    apply singleProof
    intro e he hg
    have cmpProof : Refines (s.eval e) (t.eval e) := check.proof e he hg _ (List.mem_singleton.mpr rfl)
    simp only [t,Expr.eval] at cmpProof ⊢
    generalize s.eval e = x at cmpProof ⊢
    generalize a.eval e = y at cmpProof ⊢
    cases x <;> cases y <;> try trivial
    rename_i u v
    by_cases l : v = 1#1 <;> simp [choose,l,Refines] at cmpProof <;>
      simp [choose,l,cmpProof,selfRefines]⟩]

def nestedSelect (w : Nat) : Checked :=
  let a : Expr 1 := input 0
  let b : Expr 1 := input 1
  let c : Expr 1 := input 2
  let d : Expr w := input 3
  let f : Expr w := input 4
  ⟨single [1,1,1,w,w] (.conj (.zero 1 1) (.cover 1 0 2))
    (select (select a b c) d f) (select a f d), "nestedSelect", by
    apply singleProof
    intro e he hg
    have h := Bool.and_eq_true_iff.mp hg
    have ha := he 1 0
    have hb := he 1 1
    have hc := he 1 2
    simp only [a,b,c,Expr.eval]
    cases p : e.read 1 0 <;> try trivial
    rw [p] at ha
    rename_i v
    rcases oneBit v with k|k <;> subst v
    · cases q : e.read 1 2 <;> try trivial
      rw [q] at hc
      have eq := covered ha hc (eq_of_beq h.2)
      simp at eq
      rw [eq]
      exact selfRefines _
    · cases q : e.read 1 1 <;> try trivial
      rw [q] at hb
      rw [maskZero _ _ hb (eq_of_beq h.1)]
      exact selfRefines _⟩

def selectRules := [8,16,32,64].map nestedSelect ++
  [true,false].flatMap fun h => guardedSelect 8 (by decide) h ++ guardedSelect 16 (by decide) h ++
    guardedSelect 32 (by decide) h ++ guardedSelect 64 (by decide) h

end GMIR
