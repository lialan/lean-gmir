import GMIR.Combine

namespace GMIR
open Expr
variable {w : Nat}

theorem trailingBound {x y : BitVec w} {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : bottom f.one g.max) : 2 ^ y.toNat - 1 ≤ x.toNat := by
  have mask : x.setWidth y.toNat = BitVec.allOnes y.toNat := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have he := bitOne hx (lowBit h (Nat.lt_of_lt_of_le hi (upper hy)))
    simp [hi,he]
  have eq := congrArg BitVec.toNat mask
  rw [BitVec.toNat_setWidth,BitVec.toNat_allOnes] at eq
  exact eq ▸ Nat.mod_le _ _

theorem smallSelf (n : Nat) (h : 2 ^ n - 1 ≤ n) : n ≤ 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.two_pow_succ] at h
    have := Nat.lt_two_pow_self (n := k)
    omega

theorem tinyShift {x y : BitVec w} {f g : Facts w} (hw : 1 < w)
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : f.zero ||| g.one = BitVec.allOnes w) (ht : bottom f.one g.max) :
    x = y ∧ (y = 0 ∨ y = 1) := by
  have bound := trailingBound hx hy ht
  have le : x.toNat ≤ y.toNat := by
    rw [← contained hy hx h,BitVec.toNat_and]
    exact Nat.and_le_right
  have := smallSelf y.toNat (by omega)
  have ge := Nat.lt_two_pow_self (n := y.toNat)
  constructor
  · exact BitVec.eq_of_toNat_eq (by omega)
  rcases Nat.eq_zero_or_pos y.toNat with h0|h1
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa))
  · exact .inr (BitVec.eq_of_toNat_eq (by change y.toNat = (1#w).toNat; rw [BitVec.toNat_one (by omega)]; omega))

def trailingFolds (w : Nat) (hw : 1 < w) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let d : Expr w := input 3
  let x := lshr a b
  [⟨single [w,w,w] (.trailing w 1 w 2 false) (bin .and (bin .add a b) c)
      (bin .and a c), "addTrailing", by
      apply singleProof
      intro e he hg
      simp only [a,b,c,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> cases hc : e.read w 2 <;> try trivial
      rename_i p q r
      have hf := he w 1
      have hr := he w 2
      rw [hb] at hf
      rw [hc] at hr
      have h := upper hr
      have hz : q.setWidth r.toNat = 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hi,bitZero hf (lowBit hg (Nat.lt_of_lt_of_le hi h))]
      have hl : r.toNat ≤ w := Nat.le_trans h (of_decide_eq_true (Bool.and_eq_true_iff.mp hg).1)
      have heq := BitVec.setWidth_add p q hl
      simp [hz] at heq
      simp only [Op.eval,add,band,strict,Refines]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      by_cases l : i < r.toNat
      · have hk := congrArg (·.getLsbD i) heq
        simp [l] at hk
        simp [hk]
      · have lt := Nat.lt_two_pow_self (n := i)
        have hk : r.getLsbD i = false := Nat.testBit_lt_two_pow (by omega)
        simp [hk]⟩,
   ⟨single [w,w,w,w] (.trailComplement w 3 1) (bin .and x (bin .or c d))
      (bin .and x c), "maskTrailing", by
      apply singleProof
      intro e he hg
      simp only [a,b,c,d,x,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;> cases e.read w 2 <;>
        cases hd : e.read w 3 <;> try trivial
      all_goals try solve | simp only [shift]; split <;> trivial
      rename_i p q r s
      have hf := he w 1
      have hs := he w 3
      rw [hb] at hf
      rw [hd] at hs
      have h := lower hf
      simp only [shift]
      split
      · simp only [Op.eval,bor,band,strict,Refines]
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        by_cases l : q.toNat + i < w
        · have hz := bitZero hs (lowBit (i := i) (x := (e.facts w 3).zero)
            (n := w - (e.facts w 1).min) hg (by omega))
          simp [hz]
        · simp [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge p _ (Nat.le_of_not_gt l)]
      · trivial⟩] ++
  ([true,false].map fun left =>
    ⟨single [w,w] (.conj (.masks w 0 1 true) (.trailing w 0 w 1 true))
      (shl a b) (if left then shl b (lit (1#w)) else bin .add a b), "tinyShift", by
      apply singleProof
      intro e he hg
      simp only [a,b,Expr.eval]
      cases ha : e.read w 0 <;> cases hb : e.read w 1 <;> try trivial
      have hf := he w 0
      have hs := he w 1
      rw [ha] at hf
      rw [hb] at hs
      have h := Bool.and_eq_true_iff.mp hg
      obtain ⟨eq,alt⟩ := tinyShift hw hf hs (eq_of_beq h.1) h.2
      have hw' : 0 < w := by omega
      cases left <;> rcases alt with k|k <;>
        simp [Expr.eval,ha,hb,eq,k,Op.eval,add,strict,shift,BitVec.toNat_one hw',hw,hw',
          shiftOne,Refines]⟩)

def trailingRules := trailingFolds 8 (by decide) ++ trailingFolds 16 (by decide) ++
  trailingFolds 32 (by decide) ++ trailingFolds 64 (by decide)

end GMIR
