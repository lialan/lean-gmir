import GMIR.Catalog

namespace GMIR
open Expr

theorem selfRefines {w : Nat} (x : Value w) : Refines x x := by cases x <;> trivial

theorem allOne {w : Nat} {x : BitVec w} {f : Facts w} (h : f.Contains (.val x))
    (hg : f.one = BitVec.allOnes w) : x = BitVec.allOnes w := by
  have hx : x &&& f.one = f.one := h.2.2
  simpa [hg] using hx

def truncRule (w m k : Nat) (h : k ≤ m) : Checked :=
  let a : Expr w := input 0
  ⟨single [w] .always (resize false (resize false a : Expr m)) (resize false a : Expr k),
    "nestedTrunc", by
      apply singleProof
      intro e _ _
      simp only [Expr.eval,a]
      cases e.read w 0 with
      | poison => trivial
      | val x => exact BitVec.setWidth_setWidth_of_le x h⟩

def splitTrunc (w m k : Nat) (h : k ≤ m) : Checked :=
  let a : Expr w := input 0
  ⟨single [w] .always (resize false a : Expr k) (resize false (resize false a : Expr m)),
    "splitTrunc", by
      apply singleProof
      intro e _ _
      simp only [Expr.eval,a]
      cases e.read w 0 with
      | poison => trivial
      | val x => exact (BitVec.setWidth_setWidth_of_le x h).symm⟩

def casts (small w : Nat) (h : small < w) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr small := input 2
  let x : Expr small := input 0
  let y : Expr small := input 1
  let t : Expr small := resize false a
  let u : Expr small := resize false b
  let p := bin .xor u c
  let q := bin .xor (lit (BitVec.allOnes w)) b
  [⟨single [w,small] .always (shl a (resize false y : Expr w)) (shl a y), "shlZext", by
      apply singleProof
      intro e _ _
      simp only [Expr.eval,a,y]
      cases e.read w 0 <;> cases e.read small 1 <;>
        simp only [resizeVal,shift, Bool.false_eq_true, ite_false,BitVec.toNat_setWidth_of_le (Nat.le_of_lt h)] <;> apply selfRefines⟩,
   ⟨single [small,w] (.low w small) (bin .and (resize true x) b) (resize false x), "maskSext", by
      apply singleProof
      intro e he hg
      have hb := he w 1
      simp only [Guard.holds,Bool.and_eq_true,beq_iff_eq] at hg
      simp only [Expr.eval,x,b]
      cases e.read small 0 <;> cases h' : e.read w 1 <;>
        simp [resizeVal,Op.eval,band,strict,Refines]
      rw [h'] at hb
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hz := congrArg (fun z : BitVec w => z.getLsbD i) hb.2.1
      have ho := congrArg (fun z : BitVec w => z.getLsbD i) hb.2.2
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_signExtend] at *
      simp [hg.1,hg.2,hi] at hz ho ⊢
      by_cases l : i < small
      · simp_all
      · simp [l,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt l)] at hz ⊢
        simp [hz]⟩,
   ⟨single [w,w,small] (.ones small 2) (bin .and t p) (resize false (bin .and q a)), "truncAnd", by
      apply singleProof
      intro e he hg
      have hc := he small 2
      simp only [a,b,c,t,u,p,q,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> cases h' : e.read small 2 <;>
        simp [Op.eval,resizeVal,band,bxor,strict,Refines]
      rw [h'] at hc
      rw [allOne hc (eq_of_beq hg)]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi,show i < w by omega, Bool.and_comm]⟩,
   ⟨single [w,w,small] (.ones small 2) (bin .or t p) (resize false (bin .or q a)), "truncOr", by
      apply singleProof
      intro e he hg
      have hc := he small 2
      simp only [a,b,c,t,u,p,q,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> cases h' : e.read small 2 <;>
        simp [Op.eval,resizeVal,bor,bxor,strict,Refines]
      rw [h'] at hc
      rw [allOne hc (eq_of_beq hg)]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi,show i < w by omega, Bool.or_comm]⟩]

theorem subsetSub {w : Nat} (a b c : BitVec w) (fa fb fc : Facts w)
    (ha : fa.Contains (.val a)) (hb : fb.Contains (.val b)) (hc : fc.Contains (.val c))
    (hx : fa.one ||| fc.zero = BitVec.allOnes w)
    (hy : fb.zero ||| fc.one = BitVec.allOnes w) :
    (a - b) ||| (b ^^^ c) = a ^^^ b := by
  have hbits (i : Nat) (hi : i < w) :
      (b.getLsbD i → c.getLsbD i) ∧ (c.getLsbD i → a.getLsbD i) := by
    have h1 := congrArg (·.getLsbD i) hx
    have h2 := congrArg (·.getLsbD i) hy
    have h3 := congrArg (fun z : BitVec w => z.getLsbD i) ha.2.2
    have h4 := congrArg (fun z : BitVec w => z.getLsbD i) hb.2.1
    have h5 := congrArg (fun z : BitVec w => z.getLsbD i) hc.2.1
    have h6 := congrArg (fun z : BitVec w => z.getLsbD i) hc.2.2
    simp [hi] at *
    grind
  have h := subtractMask a b
  have hab : b &&& a = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    specialize hbits i hi
    simp
    grind
  rw [hab] at h
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  specialize hbits i hi
  simp
  grind

def maskSub (w : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  ⟨single [w,w,w] (.subset w) (bin .or (bin .sub a b) (bin .xor b c)) (bin .xor a b),
    "subsetSub", by
      apply singleProof
      intro e he hg
      have ha := he w 0
      have hb := he w 1
      have hc := he w 2
      simp only [Guard.holds,Bool.and_eq_true,beq_iff_eq] at hg
      simp only [a,b,c,Expr.eval]
      cases xa : e.read w 0 <;> cases xb : e.read w 1 <;> cases xc : e.read w 2 <;>
        simp [Op.eval,sub,bor,bxor,strict,Refines]
      rw [xa] at ha
      rw [xb] at hb
      rw [xc] at hc
      exact subsetSub _ _ _ _ _ _ ha hb hc hg.1 hg.2⟩

def integers : List Checked :=
  [truncRule 32 16 8 (by decide),truncRule 64 16 8 (by decide),
   truncRule 64 32 8 (by decide),truncRule 64 32 16 (by decide),
   truncRule 32 16 7 (by decide),truncRule 32 16 11 (by decide),
   truncRule 32 16 1 (by decide),truncRule 32 16 4 (by decide),
   truncRule 16 8 1 (by decide),truncRule 32 16 12 (by decide),
   truncRule 32 16 13 (by decide),truncRule 64 55 32 (by decide),
   truncRule 32 16 9 (by decide),truncRule 32 8 1 (by decide)] ++
  casts 8 16 (by decide) ++ casts 8 32 (by decide) ++ casts 8 64 (by decide) ++
  casts 16 32 (by decide) ++ casts 16 64 (by decide) ++ casts 32 64 (by decide) ++
  [8,16,32,64].map maskSub

end GMIR
