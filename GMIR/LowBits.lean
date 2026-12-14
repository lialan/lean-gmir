import GMIR.Extended

namespace GMIR
open Expr
variable {w v : Nat}

def lowFolds (w v : Nat) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let t : Expr v := resize false a
  [⟨single [w] (.lowBits w v false) t (lit 0), "truncateZero", by
      apply singleProof
      intro e he hg
      simp only [a,t,Expr.eval]
      cases ha : e.read w 0 <;> simp [Refines,resizeVal]
      have h := he w 0
      rw [ha] at h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi,bitZero h (lowBit hg hi)]⟩,
   ⟨single [w,w] (.lowBits w v true) (resize false (bin .and a b)) t, "truncateAnd", by
      apply singleProof
      intro e he hg
      simp only [a,b,t,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;>
        simp [Refines,resizeVal,Op.eval,band,strict]
      have h := he w 1
      rw [hb] at h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi,bitOne h (lowBit hg hi)]⟩,
   ⟨single [w,w] (.shiftAtLeast w v) (resize false (shl a b) : Expr v)
      (lit 0), "truncateShift", by
      apply singleProof
      intro e he hg
      simp only [a,b,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> try trivial
      have h := he w 1
      rw [hb] at h
      have l := lower h
      simp only [Guard.holds,decide_eq_true_eq] at hg
      simp only [shift]
      split
      · simp [Refines,resizeVal]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hi,BitVec.getLsbD_shiftLeft]; omega
      · trivial⟩]

theorem activeBit {a : BitVec v} {b : BitVec w} {f : Facts v} {g : Facts w}
    (ha : f.Contains (.val a)) (hb : g.Contains (.val b)) (h : top f.zero (v - g.min))
    {i : Nat} (hi : b.toNat ≤ i) : a.getLsbD i = false := by
  by_cases l : i < v
  · have := lower hb
    exact bitZero ha (topBit h l (by omega))
  exact BitVec.getLsbD_of_ge a i (by omega)

theorem rightZero (a b : BitVec w) (s : Bool) (h : ∀ i, b.toNat ≤ i → a.getLsbD i = false) :
    Refines (shift (if s then BitVec.sshiftRight else (· >>> ·)) (.val a) (.val b)) (.val 0) := by
  simp only [shift]
  split
  · have hm : a.msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      exact h _ (by omega)
    cases s <;> simp [Refines,BitVec.sshiftRight_eq_of_msb_false hm] <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp [BitVec.getLsbD_ushiftRight,h (b.toNat + i) (Nat.le_add_right _ _)]
  · trivial

def activeRight (w v : Nat) (s : Bool) : Checked :=
  let a : Expr v := input 0
  let b : Expr w := input 1
  let x : Expr w := if eq : v = w then eq ▸ a else resize false a
  ⟨single [v,w] (.active v w 0) (if s then ashr x b else lshr x b) (lit 0),
   "rightZero", by
    apply singleProof
    intro e he hg
    by_cases eq : v = w
    · subst v
      simp only [x,a,b,dite_eq_left rfl]
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,Expr.eval] <;>
        cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> try trivial
      · exact rightZero _ _ false (fun _ hi => activeBit (ha ▸ he w 0) (hb ▸ he w 1) hg hi)
      · exact rightZero _ _ true (fun _ hi => activeBit (ha ▸ he w 0) (hb ▸ he w 1) hg hi)
    simp only [x,dite_eq_right eq]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,a,b,Expr.eval] <;>
      cases ha : e.read v 0 <;> cases hb : e.read w 1 <;> try trivial
    · apply rightZero _ _ false
      intro i hi
      simp [activeBit (ha ▸ he v 0) (hb ▸ he w 1) hg hi]
    · apply rightZero _ _ true
      intro i hi
      simp [activeBit (ha ▸ he v 0) (hb ▸ he w 1) hg hi]⟩

def activeLeft (w : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  ⟨single [w,w,w] (.active w w 2) (bin .and (shl a b) c) (lit 0), "leftMaskedZero", by
    apply singleProof
    intro e he hg
    simp only [a,b,c,Expr.eval]
    cases e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;> try trivial
    all_goals simp only [shift]; split <;> try trivial
    rename_i x y z _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases l : y.toNat ≤ i
    · simp [activeBit (hc ▸ he w 2) (hb ▸ he w 1) hg l]
    · simp [BitVec.getLsbD_shiftLeft,l]⟩

theorem lowMaskEq (a : BitVec w) :
    a &&& 1#w = (a.setWidth 1).setWidth w := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD,BitVec.setWidth_one]

theorem boundedOnesImpossible (e : Env) (he : e.Sound) (le : w ≤ 2^v - 1) :
    ¬ Guard.holds e (.boundedOnes w v) := by
  intro h
  simp only [Guard.holds,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have z := (he v 1).1
  rw [h.1, BitVec.and_allOnes] at z
  have lt := h.2
  simp [Facts.max,z] at lt
  omega

def toggle (w v : Nat) (hv : v = 1 ∨ w ≤ (BitVec.allOnes v).toNat)
    (f : Expr w → Expr w) (k : BitVec w → BitVec w)
    (hf : ∀ e : Env, ∀ x, e.read w 0 = .val x → (f (input 0)).eval e = .val (k x))
    (hk : ∀ x, (k x).setWidth 1 = x.setWidth 1 ^^^ 1) : Checked :=
  let a : Expr w := input 0
  let b : Expr v := input 1
  let t : Expr v := resize false a
  ⟨single [w,v] (.boundedOnes w v) (resize false (bin .xor t b))
      (bin .and (f a) (lit 1)), "toggleLow", by
    apply singleProof
    intro e he hg
    simp only [Guard.holds,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
    have hb := he v 1
    simp only [a,b,t,Expr.eval]
    cases ha : e.read w 0 <;> cases hy : e.read v 1 <;> try trivial
    rw [hy] at hb
    have h := allOne hb hg.1
    rcases hv with rfl | le
    · rw [hf e _ ha,h]
      simp only [resizeVal,ite_false,Bool.false_eq_true,Op.eval,bxor,band,strict,Refines]
      rw [show (1 : BitVec w) = 1#w from rfl,lowMaskEq,hk]
      rfl
    · have l := upper hb
      rw [h] at l
      omega⟩

def toggleFolds (w v : Nat) (hw : 1 ≤ w) (h : v = 1 ∨ w ≤ (BitVec.allOnes v).toNat) :
    List Checked :=
  let k := BitVec.allOnes w
  have k1 : k.setWidth 1 = 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [k,show i = 0 by omega,show 0 < w by omega]
  have one : (1 : BitVec w).setWidth 1 = 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [show i = 0 by omega,hw]
  [toggle w v h (fun a => bin .add (lit 1) a) (1 + ·)
      (by intros e x hx; simp [Expr.eval,hx,Op.eval,add,strict])
      (by intro x; rw [BitVec.setWidth_add _ _ hw,one,BitVec.add_eq_xor,BitVec.xor_comm]),
   toggle w v h (fun a => bin .sub (lit 1) a) (1 - ·)
      (by intros e x hx; simp [Expr.eval,hx,Op.eval,sub,strict])
      (by intro x; rw [← truncSub _ _ hw,one,BitVec.sub_eq_xor,BitVec.xor_comm]),
   toggle w v h (fun a => bin .sub a (lit k)) (· - k)
      (by intros e x hx; simp [Expr.eval,hx,Op.eval,sub,strict])
      (by intro x; rw [← truncSub _ _ hw,k1,BitVec.sub_eq_xor]),
   toggle w v h (fun a => bin .sub (lit k) a) (k - ·)
      (by intros e x hx; simp [Expr.eval,hx,Op.eval,sub,strict])
      (by intro x; rw [← truncSub _ _ hw,k1,BitVec.sub_eq_xor,BitVec.xor_comm]),
   toggle w v h (fun a => bin .add (lit k) a) (k + ·)
      (by intros e x hx; simp [Expr.eval,hx,Op.eval,add,strict])
      (by intro x; rw [BitVec.setWidth_add _ _ hw,k1,BitVec.add_eq_xor,BitVec.xor_comm]),
   toggle w v h (fun a => bin .xor (lit k) a) (k ^^^ ·)
      (by intros e x hx; simp [Expr.eval,hx,Op.eval,bxor,strict])
      (by intro x; rw [BitVec.setWidth_xor,k1,BitVec.xor_comm])]

def lowRules : List Checked :=
  let widths := [8,16,32,64]
  let pairs := [(8,16),(8,32),(8,64),(16,32),(16,64),(32,64)]
  (widths.map activeLeft) ++ (pairs.flatMap fun (v,w) => lowFolds w v) ++
  ((pairs ++ widths.map fun w => (w,w)).flatMap fun (v,w) =>
    [activeRight w v false, activeRight w v true]) ++
  (((widths.map fun w => (1,w)) ++ [(8,16),(8,32),(8,64),(16,32)]).flatMap fun (v,w) =>
    if hw : 1 ≤ w then
      if h : v = 1 ∨ w ≤ (BitVec.allOnes v).toNat then toggleFolds w v hw h else []
    else [])

end GMIR
