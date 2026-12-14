import GMIR.MaskFolds
import GMIR.Compare

namespace GMIR
open Expr

def truncateMasks (w k : Nat) (h : k < w) (useOr : Bool) : List Checked :=
  let op := if useOr then Op.or else Op.and
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr k := input 2
  let p := bin op (resize false a) (bin .xor (resize false b) c)
  let inv (o : Op) := bin o (lit (BitVec.allOnes w)) b
  let q := bin op (inv .sub) a
  let mask : Expr w := resize false (lit (BitVec.allOnes k))
  [⟨single [w,w,k] (.ones k 2) p (resize false q), "truncateComplement", by
      apply singleProof
      intro e he hg
      simp only [a,b,c,p,q,inv,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> cases hc : e.read k 2 <;> try (cases useOr <;> trivial)
      have hv := he k 2
      rw [hc] at hv
      rw [allOne hv (eq_of_beq hg)]
      cases useOr <;> simp [op,Op.eval,Refines,resizeVal,bor,band,sub,bxor,strict,allOnesSub] <;>
        apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
        simp [hi,show i < w by omega,Bool.or_comm,Bool.and_comm]⟩,
   ⟨single [w,w,k] (.ones k 2) (resize false p) (bin .and (bin op (inv .xor) a) mask),
      "extendComplement", by
      apply singleProof
      intro e he hg
      simp only [a,b,c,p,mask,inv,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> cases hc : e.read k 2 <;> try (cases useOr <;> trivial)
      have hv := he k 2
      rw [hc] at hv
      rw [allOne hv (eq_of_beq hg)]
      cases useOr <;> simp [op,Op.eval,Refines,resizeVal,bor,band,bxor,strict] <;>
        apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> by_cases l : i < k <;>
        simp [hi,l,Bool.or_comm,Bool.and_comm]⟩]

def distributeRight (w : Nat) (useOr : Bool) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let op := if useOr then Op.or else Op.xor
  ⟨single [w,w,w] .always (bin op (ashr a b) (ashr c b)) (ashr (bin op a c) b),
    "distributeRight", by
    apply singleProof
    intro e _ _
    simp only [a,b,c,Expr.eval]
    cases e.read w 0 <;> cases e.read w 1 <;> cases e.read w 2 <;>
      cases useOr <;> try trivial
    all_goals
      rename_i x y z
      by_cases l : y.toNat < w <;>
        simp [op,shift,Op.eval,bor,bxor,strict,l,Refines,BitVec.sshiftRight_or_distrib,
          BitVec.sshiftRight_xor_distrib]⟩

def selectSwap (w : Nat) (ne : Bool) : Checked :=
  let a : Expr 1 := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let d : Expr w := input 3
  let f : Expr w := input 4
  let s := cmp (if ne then .ne else .eq) (select a b c) (if ne then b else c)
  let g := if ne then Guard.ult w 2 1 else Guard.ult w 1 2
  ⟨single [1,w,w,w,w] g (select s d f) (select a f d), "selectSwap", by
    apply singleProof
    intro e he hg
    have cmpProof : Refines (s.eval e) ((select a (lit 0) (lit 1) : Expr 1).eval e) :=
      (selectCmp w ne).proof e he hg _ (List.mem_singleton.mpr rfl)
    simp only [Expr.eval] at cmpProof ⊢
    generalize s.eval e = x at cmpProof ⊢
    generalize a.eval e = y at cmpProof ⊢
    cases x <;> cases y <;> try trivial
    · rename_i u v
      by_cases l : v = 1#1 <;> simp [choose,l,Refines] at cmpProof <;> simp [choose,l,cmpProof,selfRefines]⟩

def rightInverse (w : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  ⟨single [w,w] (.leadingZeros w w) (lshr (shl a b) b) a, "rightInverse", by
    apply singleProof
    intro e he hg
    simp only [a,b,Expr.eval]
    cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> try trivial
    rename_i x y
    by_cases l : y.toNat < w
    · simp [shift,l,Refines]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have := upper (hb ▸ he w 1)
      by_cases l : y.toNat + i < w
      · simp [hi,l,show ¬ y.toNat + i < y.toNat by omega]
      · have z := bitZero (ha ▸ he w 0) (topBit hg hi (by omega))
        simp [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,l,z]
    · simp [shift,l,Refines]⟩

def doubleAdd (w : Nat) (h : 1 < w) : Checked :=
  let a : Expr w := input 0
  ⟨single [w] .always (bin .add a a) (shl a (lit (1 : BitVec w))), "doubleAdd", by
    apply singleProof
    intro e _ _
    simp only [a,Expr.eval]
    have one : (1 : BitVec w).toNat = 1 := BitVec.toNat_one (by omega)
    cases e.read w 0 <;> simp only [Op.eval,shift,add,strict,Refines,one,h,ite_true]
    rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow w 1 = 2#w by apply BitVec.eq_of_toNat_eq; simp [BitVec.twoPow,Nat.shiftLeft_eq],BitVec.mul_two]⟩

def folds : List Checked :=
  ([8,16,32,64].flatMap fun w => [rightInverse w,distributeRight w false,distributeRight w true,
    selectSwap w false,selectSwap w true]) ++
  [doubleAdd 8 (by decide),doubleAdd 16 (by decide),doubleAdd 32 (by decide),doubleAdd 64 (by decide)] ++
  ([true,false].flatMap fun b => truncateMasks 16 8 (by decide) b ++ truncateMasks 32 8 (by decide) b ++
    truncateMasks 32 16 (by decide) b ++ truncateMasks 64 8 (by decide) b ++
    truncateMasks 64 16 (by decide) b ++ truncateMasks 64 32 (by decide) b)

end GMIR
