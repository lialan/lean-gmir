import GMIR.Bounds

namespace GMIR
open Expr

def narrowFolds (w v k : Nat) (h : k ≤ v) : List Checked :=
  let a : Expr w := input 0
  let b : Expr k := input 1
  let c : Expr k := input 2
  let d : Expr k := input 3
  let t : Expr k := resize false (resize false a : Expr v)
  let s := fun x => bin .add (bin .and x b) c
  let mask : Expr w := resize false (lit (BitVec.allOnes k))
  [⟨single [w,k,k,k] .always (cmp .sge (s t) d) (cmp .sle d (s (resize false a))),
    "compareNarrow", by
      apply singleProof
      intro e _ _
      simp only [s,t,a,b,c,d,Expr.eval]
      cases e.read w 0 <;> cases e.read k 1 <;> cases e.read k 2 <;> cases e.read k 3 <;>
        simp [resizeVal,Refines,compareVal,Op.eval,band,add,strict,BitVec.setWidth_setWidth_of_le _ h]⟩,
   ⟨single [w] .always (resize false t) (bin .and mask a), "maskNarrow", by
      apply singleProof
      intro e _ _
      simp only [t,mask,a,Expr.eval]
      cases e.read w 0 <;> simp [resizeVal,Refines,Op.eval,band,strict,BitVec.setWidth_setWidth_of_le _ h]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]⟩]

def tripleTrunc (w v k l : Nat) (h : k ≤ v) (g : l ≤ k) : Checked :=
  let a : Expr w := input 0
  let t : Expr k := resize false (resize false a : Expr v)
  ⟨single [w] .always (resize false t : Expr l) (resize false a), "tripleTrunc", by
    apply singleProof
    intro e _ _
    simp only [t,a,Expr.eval]
    cases e.read w 0 <;> simp [resizeVal,Refines,BitVec.setWidth_setWidth_of_le _ h,
      BitVec.setWidth_setWidth_of_le _ g]⟩

def lowOne (w : Nat) (reverse : Bool) : Checked :=
  let a : Expr w := input 0
  let t : Expr 1 := resize false a
  let dst := if reverse then bin .and (lit 1) a else bin .and a (lit 1)
  ⟨single [w] .always (resize false t) dst, "lowOne", by
    apply singleProof
    intro e _ _
    cases reverse <;> simp only [t,a,dst,Bool.false_eq_true,ite_false,ite_true,Expr.eval] <;>
      cases e.read w 0 <;> simp [resizeVal,Refines,Op.eval,band,strict] <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      by_cases l : i = 0 <;> simp [l,hi,BitVec.getLsbD_one,Bool.and_comm]⟩

def narrow : List Checked :=
  let a : Expr 32 := input 0
  let b : Expr 32 := input 1
  let t : Expr 16 := resize false a
  let m : Expr 8 := bin .mul (resize false a) (resize false b)
  [⟨single [32,32] .always (resize true m) (sextInReg 8 (bin .mul a b)), "sextMul", by
      apply singleProof
      intro e _ _
      simp only [m,a,b,Expr.eval]
      cases e.read 32 0 <;> cases e.read 32 1 <;>
        simp [Refines,Op.eval,strict,resizeVal,BitVec.setWidth_mul _ _ (by decide : 8 ≤ 32)]⟩,
   ⟨single [32] .always (resize true (resize false t : Expr 8)) (sextInReg 8 a), "sextTwice", by
      apply singleProof
      intro e _ _
      simp only [t,a,Expr.eval]
      cases e.read 32 0 <;> simp [Refines,resizeVal]⟩] ++
  ([1,8].map fun k =>
    ⟨single [32] .always (resize true (resize false a : Expr k)) (sextInReg k a), "sextInReg", by
      apply singleProof
      intro e _ _
      exact selfRefines _⟩) ++
  [lowOne 32 true] ++ ([8,16,32,64].map fun w => lowOne w false) ++
  narrowFolds 64 32 8 (by decide) ++ narrowFolds 32 16 8 (by decide) ++
  narrowFolds 64 16 8 (by decide) ++ narrowFolds 64 32 16 (by decide) ++
  [tripleTrunc 32 16 8 1 (by decide) (by decide),tripleTrunc 64 16 8 1 (by decide) (by decide),
   tripleTrunc 64 32 8 1 (by decide) (by decide),tripleTrunc 64 32 16 1 (by decide) (by decide),
   tripleTrunc 64 32 16 8 (by decide) (by decide)]

end GMIR
