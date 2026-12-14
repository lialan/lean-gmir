import GMIR.Bounds

namespace GMIR
open Expr
variable {w : Nat}

theorem disjoint {x y : BitVec w} {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : f.zero ||| g.zero = BitVec.allOnes w) : x &&& y = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (·.getLsbD i) h
  have h2 := congrArg (fun z : BitVec w => z.getLsbD i) hx.2.1
  have h3 := congrArg (fun z : BitVec w => z.getLsbD i) hy.2.1
  simp [hi] at *
  grind

theorem contained {x y : BitVec w} {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : g.zero ||| f.one = BitVec.allOnes w) : y &&& x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (·.getLsbD i) h
  have h2 := congrArg (fun z : BitVec w => z.getLsbD i) hx.2.2
  have h3 := congrArg (fun z : BitVec w => z.getLsbD i) hy.2.1
  simp [hi] at *
  grind

theorem disjointXor {x y : BitVec w} (h : x &&& y = 0) : x ^^^ y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h1 := congrArg (·.getLsbD i) h
  simp at h1 ⊢
  grind

def maskedPair (w : Nat) (g : Guard) (s t : Op) (name : String)
    (proof : ∀ e : Env, e.Sound → g.holds e → ∀ x y : BitVec w,
      e.read w 0 = .val x → e.read w 1 = .val y →
      s.eval (.val x) (.val y) = t.eval (.val x) (.val y)) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  ⟨single [w,w] g (bin s a b) (bin t a b), name, by
    apply singleProof
    intro e he hg
    simp only [a,b,Expr.eval]
    cases ha : e.read w 0 <;> cases hb : e.read w 1
    · rw [proof e he hg _ _ ha hb]
      apply selfRefines
    all_goals cases s <;> trivial⟩

def disjointFolds (w : Nat) : List Checked :=
  let g := Guard.masks w 0 1 false
  let p := Guard.masks w 1 0 true
  let a : Expr w := input 0
  let b : Expr w := input 1
  let ab := bin .and a b
  let u := bin .or a b
  let pair := fun (s t : Op) (hs : s = .add ∨ s = .xor ∨ s = .or)
      (ht : t = .add ∨ t = .xor ∨ t = .or) => maskedPair w g s t "disjointPair" (by
      intro e he hg x y hx hy
      have h := disjoint (hx ▸ he w 0) (hy ▸ he w 1) (eq_of_beq hg)
      have same (op : Op) (ho : op = .add ∨ op = .xor ∨ op = .or) :
          op.eval (.val x) (.val y) = .val (x ||| y) := by
        rcases ho with rfl | rfl | rfl
        · exact congrArg Value.val (BitVec.add_eq_or_of_and_eq_zero x y h)
        · exact congrArg Value.val (disjointXor h)
        · rfl
      exact (same s hs).trans (same t ht).symm)
  [pair .add .xor (by decide) (by decide),pair .xor .add (by decide) (by decide),
   pair .add .or (by decide) (by decide),pair .or .add (by decide) (by decide),
   pair .or .xor (by decide) (by decide),pair .xor .or (by decide) (by decide)] ++
  [⟨single [w,w] g ab (lit 0), "disjointAnd", by
      apply singleProof
      intro e he hg
      simp only [a,b,ab,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> try trivial
      exact disjoint (ha ▸ he w 0) (hb ▸ he w 1) (eq_of_beq hg)⟩,
   ⟨single [w,w] p u a, "subsetOr", by
      apply singleProof
      intro e he hg
      simp only [a,b,u,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> simp [Refines,Op.eval,bor,strict]
      have h := contained (ha ▸ he w 0) (hb ▸ he w 1) (eq_of_beq hg)
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hh := congrArg (·.getLsbD i) h
      simp at hh ⊢
      grind⟩,
   ⟨single [w,w] (.masks w 0 1 true) ab a, "subsetAnd", by
      apply singleProof
      intro e he hg
      simp only [a,b,ab,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> simp [Refines,Op.eval,band,strict]
      exact contained (hb ▸ he w 1) (ha ▸ he w 0) (eq_of_beq hg)⟩,
   ⟨single [w,w] .always (bin .xor ab u) (bin .xor a b), "xorAndOr", by
      apply singleProof
      intro e _ _
      simp only [a,b,ab,u,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> simp [Refines,Op.eval,band,bor,bxor,strict]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp
      grind⟩,
   ⟨single [w,w] .always (bin .sub u ab) (bin .xor a b), "subAndOr", by
      apply singleProof
      intro e _ _
      simp only [a,b,ab,u,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> simp [Refines,Op.eval,band,bor,bxor,sub,strict]
      apply BitVec.sub_eq_iff_eq_add.mpr
      rw [BitVec.add_eq_or_of_and_eq_zero]
      all_goals
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp
        grind⟩]

theorem allOnesSub (x : BitVec w) : BitVec.allOnes w - x = ~~~x := by
  rw [← BitVec.neg_one_eq_allOnes,BitVec.sub_eq_add_neg,BitVec.add_comm,
      ← BitVec.sub_eq_add_neg,BitVec.not_eq_neg_add]

def moreFolds (w : Nat) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let n := lit (BitVec.allOnes w)
  let p := Guard.masks w 1 0 true
  let u := bin .or a b
  let ab := bin .and a b
  let x := bin .xor a b
  let subXor : ∀ e : Env, e.Sound → p.holds e → ∀ l r : BitVec w,
      e.read w 0 = .val l → e.read w 1 = .val r → l - r = l ^^^ r := by
    intro e he hg l r hl hr
    have h := contained (hl ▸ he w 0) (hr ▸ he w 1) (eq_of_beq hg)
    simpa only [h] using subtractMask l r
  [maskedPair w p .sub .xor "subsetSubXor" (by
      intro e he hg l r hl hr
      exact congrArg Value.val (subXor e he hg l r hl hr)),
   maskedPair w p .xor .sub "subsetXorSub" (by
      intro e he hg l r hl hr
      exact congrArg Value.val (subXor e he hg l r hl hr).symm),
   ⟨single [w,w] (.ones w 1) x (bin .sub n a), "xorAllOnes", by
      apply singleProof
      intro e he hg
      simp only [x,a,b,n,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> simp [Refines,Op.eval,bxor,sub,strict]
      have h1 := he w 1
      rw [hb] at h1
      rw [allOne h1 (eq_of_beq hg),allOnesSub]
      simp⟩,
   ⟨single [w,w] (.ones w 1) (bin .add a b) (bin .add n a), "addAllOnes", by
      apply singleProof
      intro e he hg
      simp only [a,b,n,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> simp [Refines,Op.eval,add,strict]
      have h1 := he w 1
      rw [hb] at h1
      rw [allOne h1 (eq_of_beq hg),BitVec.add_comm]⟩,
   ⟨single [w,w] .always (bin .or ab a) a, "orAbsorb", by
      apply singleProof
      intro e _ _
      simp only [a,b,ab,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> simp [Refines,Op.eval,band,bor,strict]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp
      grind⟩,
   ⟨single [w,w] .always (bin .and u a) a, "andAbsorb", by
      apply singleProof
      intro e _ _
      simp only [a,b,u,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> simp [Refines,Op.eval,band,bor,strict]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp
      grind⟩,
   ⟨single [w,w] (.masks w 0 1 false) (bin .or (bin .add a b) a) u, "orDisjointSum", by
      apply singleProof
      intro e he hg
      simp only [a,b,u,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> simp [Refines,Op.eval,bor,add,strict]
      rw [BitVec.add_eq_or_of_and_eq_zero _ _
        (disjoint (ha ▸ he w 0) (hb ▸ he w 1) (eq_of_beq hg))]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp
      grind⟩,
   ⟨single [w,w,w] (.masks w 1 2 false) (bin .and u c) (bin .and a c), "disjointOrAnd", by
      apply singleProof
      intro e he hg
      simp only [a,b,u,c,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        simp [Refines,Op.eval,band,bor,strict]
      have h1 := he w 1
      have h2 := he w 2
      rw [hb] at h1
      rw [hc] at h2
      rw [BitVec.and_or_distrib_right,disjoint h1 h2 (eq_of_beq hg)]
      simp⟩,
   ⟨single [w,w,w] (.masks w 2 1 true) (bin .and u c) c, "subsetOrAnd", by
      apply singleProof
      intro e he hg
      simp only [a,b,u,c,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;>
        simp [Refines,Op.eval,band,bor,strict]
      have h := contained (hb ▸ he w 1) (hc ▸ he w 2) (eq_of_beq hg)
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hh := congrArg (·.getLsbD i) h
      simp at hh ⊢
      grind⟩]

def booleanFolds : List Checked :=
  [maskedPair 1 .always .add .xor "boolAdd" (by
      intros
      exact congrArg Value.val BitVec.add_eq_xor),
   maskedPair 1 .always .xor .add "boolXor" (by
      intros
      exact congrArg Value.val BitVec.add_eq_xor.symm),
   maskedPair 1 .always .xor .sub "boolSub" (by
      intros
      exact congrArg Value.val BitVec.sub_eq_xor.symm),
   maskedPair 1 .always .add .sub "boolAddSub" (by
      intros
      exact congrArg Value.val (BitVec.add_eq_xor.trans BitVec.sub_eq_xor.symm))]

def maskFolds := booleanFolds ++ [1,8,16,32,64].flatMap fun w => disjointFolds w ++ moreFolds w

end GMIR
