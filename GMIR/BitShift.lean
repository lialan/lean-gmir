import GMIR.GuardedSelect

namespace GMIR
open Expr

def bitAdds : List Checked :=
  let a : Expr 1 := input 0
  let b : Expr 32 := input 1
  let s := bin .add (resize false a) b
  [⟨single [1,32] (.conj (.high 32 1 1 false) (.bound 1 32 1 false)) s (shl b a),
    "boundedBitAdd", by
      apply singleProof
      intro e he hg
      have ha := he 1 0
      have hb := he 32 1
      simp only [a,b,s,Expr.eval]
      cases p : e.read 1 0 <;> cases q : e.read 32 1 <;> try trivial
      rw [p] at ha
      rw [q] at hb
      rename_i x y
      have h := Bool.and_eq_true_iff.mp hg
      have le : x.toNat ≤ y.toNat :=
        Nat.le_trans (upper ha) (Nat.le_trans (of_decide_eq_true h.2) (lower hb))
      rcases oneBit x with k|k <;> rcases highZero hb h.1 with l|l <;> subst x y <;>
        first | trivial | contradiction | exact absurd le (by decide)⟩,
   ⟨single [1,32] (.low 32 1) s (shl (lit 1) a), "bitAdd", by
      apply singleProof
      intro e he hg
      have hb := he 32 1
      simp only [a,b,s,Expr.eval]
      cases e.read 1 0 <;> cases q : e.read 32 1 <;> try trivial
      rw [q] at hb
      rename_i x y
      have eq := (maskBridge _ _ y hb.1).mp hb.2
      simp only [Guard.holds,Bool.and_eq_true,beq_iff_eq] at hg
      simp [hg.1,hg.2] at eq
      rw [← eq]
      rcases oneBit x with k|k <;> subst x <;> trivial⟩]

def bitXors : List Checked :=
  let a : Expr 1 := input 0
  let b : Expr 8 := input 1
  let c : Expr 8 := input 2
  let s := bin .xor (resize false a) b
  [⟨single [1,8] (.ones 8 1) s (shl (lit (BitVec.allOnes 8)) a), "bitXor", by
      apply singleProof
      intro e he hg
      have hb := he 8 1
      simp only [a,b,s,Expr.eval]
      cases e.read 1 0 <;> cases q : e.read 8 1 <;> try trivial
      rw [q] at hb
      rename_i x y
      rw [allOne hb (eq_of_beq hg)]
      rcases oneBit x with k|k <;> subst x <;> trivial⟩,
   ⟨single [1,8] (.conj (.high 8 1 1 true) (.trailing 8 1 1 0 true)) s (shl b a),
    "boundedBitXor", by
      apply singleProof
      intro e he hg
      have ha := he 1 0
      have hb := he 8 1
      simp only [a,b,s,Expr.eval]
      cases p : e.read 1 0 <;> cases q : e.read 8 1 <;> try trivial
      rw [p] at ha
      rw [q] at hb
      rename_i x y
      rcases oneBit x with k|k <;> subst x
      · simp [Op.eval,bxor,strict,shift,resizeVal,Refines]
      have h := Bool.and_eq_true_iff.mp hg
      have eq : y = BitVec.allOnes 8 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_allOnes,decide_eq_true hi]
        by_cases z : i = 0
        · subst i
          have hm : 0 < (e.facts 1 0).max := upper ha
          exact bitOne hb (lowBit h.2 hm)
        exact bitOne hb (topBit (n := 7) h.1 hi (by omega))
      rw [eq]
      trivial⟩,
   ⟨single [1,8,8] (.conj (.masks 8 2 1 true) (.high 8 1 2 false))
      (bin .and s c) (bin .and (shl (lit 1) a) c), "maskedBitXor", by
      apply singleProof
      intro e he hg
      have hb := he 8 1
      have hc := he 8 2
      simp only [a,b,c,s,Expr.eval]
      cases e.read 1 0 <;> cases q : e.read 8 1 <;> cases r : e.read 8 2 <;> try trivial
      rw [q] at hb
      rw [r] at hc
      rename_i x y z
      have h := Bool.and_eq_true_iff.mp hg
      have eq := contained hb hc (eq_of_beq h.1)
      have dist (v : BitVec 8) : (v ^^^ y) &&& z = (v &&& z) ^^^ z := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        have hh := congrArg (·.getLsbD i) eq
        simp at hh ⊢
        grind
      simp only [Op.eval,band,bxor,strict,resizeVal,Bool.false_eq_true,ite_false,
        dist]
      rcases oneBit x with k|k <;> rcases highZero hc h.2 with l|l <;> subst x z <;> trivial⟩]

end GMIR
