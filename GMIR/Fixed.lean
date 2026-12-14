import GMIR.Tuples

namespace GMIR
open Expr

theorem highToggle (x : BitVec 64) :
    x ^^^ 0x8000000000000000 = x + 0x8000000000000000 := by
  let m := BitVec.twoPow 64 63
  change x ^^^ m = x + m
  by_cases h : x.getLsbD 63
  · have hm : m &&& x = m := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      by_cases hi : i = 63 <;> simp [m,BitVec.getLsbD_twoPow,hi,h,Ne.symm]
    have eq := subtractMask x m
    rw [hm,BitVec.sub_eq_add_neg,show -m = m by decide] at eq
    exact eq.symm
  · simp at h
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      by_cases hi : i = 63 <;> simp [m,BitVec.getLsbD_twoPow,hi,h,Ne.symm]

def extendMask (n : BitVec 32) (hn : n.msb = false) : Checked :=
  let a : Expr 32 := input 0
  let x := bin .and a (lit n)
  ⟨single [32] .always (resize true x : Expr 64) (resize false x), "positiveExtend", by
    apply singleProof
    intro e _ _
    simp only [a,x,Expr.eval]
    cases e.read 32 0 <;> simp [resizeVal,Op.eval,band,strict,Refines]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_signExtend,BitVec.getLsbD_setWidth]
    by_cases l : i < 32
    · simp [l,hi]
    · simp [l,hn,BitVec.getLsbD_of_ge n i (by omega)]⟩

def fixedCasts : List Checked :=
  let a : Expr 32 := input 0
  let b : Expr 32 := input 1
  let x : Expr 64 := input 0
  let y : Expr 16 := input 0
  let z : Expr 16 := input 1
  let t : Expr 16 := resize false a
  let k : Expr 16 := lit 7
  let n : Expr 32 := lit 16
  let u := shl a n
  let v : Expr 32 := resize false z
  let f := bin .and b (bin .add (lit 0xffffffff) (resize false x))
  [extendMask 3 (by decide),extendMask 7 (by decide),
   ⟨single [32,32] .always (bin .add t (resize false b)) (resize false (bin .add a b)),
      "truncateSum", by
      apply singleProof
      intro e _ _
      simp only [t,a,b,Expr.eval]
      cases e.read 32 0 <;> cases e.read 32 1 <;>
        simp [Op.eval,resizeVal,Refines,add,strict,BitVec.setWidth_add _ _ (by decide : 16 ≤ 32)]⟩,
   ⟨single [32] .always (lshr (resize false t : Expr 8) k)
      (resize false (bin .and (lit 1) (lshr a k))), "extractBit", by
      apply singleProof
      intro e _ _
      simp only [t,a,k,Expr.eval]
      cases e.read 32 0 <;> simp [shift,Op.eval,resizeVal,Refines,band,strict]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h : i = 0 <;> simp [BitVec.getLsbD_ushiftRight,hi,h] <;> omega⟩,
   ⟨single [64,32] .always (resize false f)
       (bin .and (resize false b) (bin .add x (lit 0xffffffffffffffff))), "extendMaskedSum", by
      apply singleProof
      intro e _ _
      simp only [f,x,b,Expr.eval]
      cases e.read 64 0 <;> cases e.read 32 1 <;>
        simp [Op.eval,resizeVal,Refines,band,add,strict]
      rename_i p q
      have h := BitVec.setWidth_add p 0xffffffffffffffff#64 (by decide : 32 ≤ 64)
      rw [BitVec.add_comm 0xffffffff#32, ← show
        (p + 0xffffffffffffffff#64).setWidth 32 = p.setWidth 32 + 0xffffffff#32 from h]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases l : i < 32
      · simp [hi,l]
      · simp [hi,BitVec.getLsbD_of_ge q i (by omega)]⟩,
   ⟨single [16] .always (shl (resize true y : Expr 32) n) (shl (resize false y) n),
       "extendShift", by
      apply singleProof
      intro e _ _
      simp only [n,y,Expr.eval]
      cases e.read 16 0 <;> simp [resizeVal,shift,Refines]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend,show i - 16 < 16 by omega]⟩,
   ⟨single [32,16] .always (bin .or u v) (bin .add v u), "packHalves", by
      apply singleProof
      intro e _ _
      simp only [u,v,a,z,n,Expr.eval]
      cases e.read 32 0 <;> cases e.read 16 1 <;>
        simp [Op.eval,resizeVal,Refines,shift,add,bor,strict]
      rw [BitVec.add_eq_or_of_and_eq_zero,BitVec.or_comm]
      rename_i p q
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      by_cases l : i < 16
      · simp [BitVec.getLsbD_shiftLeft,l]
      · simp [BitVec.getLsbD_of_ge q i (by omega)]⟩]

def fixedSelects : List Checked :=
  let c : Expr 1 := input 0
  let x : Expr 32 := input 1
  let y : Expr 32 := input 2
  let a : Expr 64 := input 1
  let b : Expr 64 := input 2
  let high : Expr 64 := lit 0x8000000000000000
  let k : Expr 32 := lit 0xffffa481
  let inc := bin .add x (lit 1)
  [⟨single [1,32] .always (select c (resize false inc : Expr 64) (resize false x))
      (resize false (bin .add x (select c (lit 1) (lit 0)))), "extendIncrement", by
      apply singleProof
      intro e _ _
      simp only [c,x,inc,Expr.eval]
      cases e.read 1 0 with
      | poison => cases e.read 32 1 <;> trivial
      | val n =>
        by_cases h : n = 1#1 <;> cases e.read 32 1 <;>
          simp [choose,h,Op.eval,resizeVal,Refines,strict,add]⟩,
   ⟨single [1,32] .always (select c (bin .add x k) x) (bin .add x (select c k (lit 0))),
      "selectAddend", by
      apply singleProof
      intro e _ _
      simp only [c,x,k,Expr.eval]
      cases e.read 1 0 with
      | poison => trivial
      | val n =>
        by_cases h : n = 1#1 <;> cases e.read 32 1 <;>
          simp [choose,h,Op.eval,Refines,strict,add]⟩,
   ⟨single [1,32,32] .always (resize true (select c (bin .sub x y) x) : Expr 64)
      (resize true (bin .sub x (select c y (lit 0)))), "selectSubtrahend", by
      apply singleProof
      intro e _ _
      simp only [c,x,y,Expr.eval]
      cases e.read 1 0 with
      | poison => trivial
      | val n =>
        by_cases h : n = 1#1 <;> cases e.read 32 1 <;> cases e.read 32 2 <;>
          simp [choose,h,Op.eval,resizeVal,Refines,strict,sub]⟩,
   ⟨single [1,64,64] .always (select c a (bin .xor b high)) (select c a (bin .add b high)),
      "selectHigh", by
      apply singleProof
      intro e _ _
      simp only [c,a,b,high,Expr.eval,Op.eval]
      cases e.read 64 2 with
      | poison => apply selfRefines
      | val n =>
        simp only [bxor,strict,add,highToggle]
        apply selfRefines⟩]

end GMIR
