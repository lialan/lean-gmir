import GMIR.Bounds

namespace GMIR
open Expr
variable {w : Nat}

theorem productTest (a b c : BitVec w) :
    (a*b+c == 0) = (c == (0-a)*b) := by
  have h : a*b+c = 0 ↔ c = (0-a)*b := by grind
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using h

def productCmp (w : Nat) (ne : Bool) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let d : Expr w := input 3
  let p := if ne then Pred.ne else Pred.eq
  let s := bin .add (bin .mul a b) c
  let t := bin .mul (bin .sub d a) b
  ⟨single [w,w,w,w] (.zero w 3) (cmp p s d) (cmp p c t), "productCmp", by
    apply singleProof
    intro e he hg
    have hd := he w 3
    simp only [a,b,c,d,s,t,Expr.eval]
    cases e.read w 0 <;> cases e.read w 1 <;> cases e.read w 2 <;>
      cases h : e.read w 3 <;> try trivial
    rw [h] at hd
    rw [maskZero _ _ hd (eq_of_beq hg)]
    rename_i x y z _
    cases ne <;> simp only [p,Bool.false_eq_true,ite_false,ite_true,Op.eval,strict,
      add,sub,compareVal,Refines,bne,productTest]⟩

theorem sortedDiff {x y : BitVec w} {f g : Facts w} (hx : f.Contains (.val x))
    (hy : g.Contains (.val y)) (h : f.max < g.min) : x ≠ y := by
  have l := lower hy
  have u := upper hx
  intro eq
  subst y
  omega

theorem onlyAbs (x : BitVec w) :
    (if (-x).slt x then x else -x) = (if x.slt 0 then -x else x) := by
  by_cases h : x = BitVec.intMin w
  · simp [h,BitVec.neg_intMin]
  simp only [BitVec.slt_iff_toInt_lt,BitVec.toInt_neg_of_ne_intMin h,
             show (0 : BitVec w).toInt = 0 by simp]
  split <;> split <;> first | rfl | apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_neg_of_ne_intMin h]; omega

theorem maxAbs {x y : BitVec w} (hw : 0 < w) {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : top g.zero f.max) (le : f.max ≤ g.min) :
    (if (x-y).slt y then y else x-y) = (if y.slt 0 then -y else y) := by
  have l := lower hy
  have u := upper hx
  by_cases zero : x.toNat = 0
  · have eq : x = 0#w := BitVec.eq_of_toNat_eq zero
    rw [eq,BitVec.zero_sub]
    exact onlyAbs y
  have msb : y.msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    exact bitZero hy (topBit h (by omega) (by omega))
  have ym := BitVec.msb_eq_false_iff_two_mul_lt.mp msb
  have xm := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega : 2 * x.toNat < 2 ^ w)
  have t : ¬ x.ssubOverflow y := by
    simp [BitVec.ssubOverflow, -BitVec.toInt_sub,BitVec.toInt_eq_toNat_of_msb msb,BitVec.toInt_eq_toNat_of_msb xm]
    have hpow := Nat.two_pow_pred_mul_two hw
    have cast : (2 : Int) ^ (w - 1) = ↑((2 : Nat) ^ (w - 1)) := by simp
    rw [cast]
    omega
  simp only [BitVec.slt_iff_toInt_lt,BitVec.toInt_sub_of_not_ssubOverflow t,
    BitVec.toInt_eq_toNat_of_msb msb,BitVec.toInt_eq_toNat_of_msb xm,
    show (0 : BitVec w).toInt = 0 by simp]
  split <;> split <;> first | rfl | omega

def rangeAbs (w : Nat) (hw : 0 < w) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  ⟨single [w,w] (.absRange w) (bin .smax (bin .sub a b) b) (abs b), "rangeAbs", by
    apply singleProof
    intro e he hg
    have ha := he w 0
    have hb := he w 1
    simp only [Guard.holds,Bool.and_eq_true,decide_eq_true_eq] at hg
    simp only [a,b,Expr.eval]
    cases h : e.read w 0 <;> cases k : e.read w 1 <;> try trivial
    rw [h] at ha
    rw [k] at hb
    exact maxAbs hw ha hb hg.1 hg.2⟩

def minMax (w : Nat) (min : Bool) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let s := select (cmp .sgt a b) (if min then b else a) (if min then a else b)
  ⟨single [w,w] .always s (bin (if min then .smin else .smax) a b), "minMax", by
    apply singleProof
    intro e _ _
    cases min <;> simp only [s,a,b,Expr.eval,Bool.false_eq_true,ite_true,ite_false] <;>
      cases e.read w 0 <;> cases e.read w 1 <;> try trivial
    all_goals
      rename_i x y
      simp only [compareVal,Op.eval,strict,choose]
      cases h : y.slt x <;> cases k : x.slt y <;>
        simp [Refines,BitVec.ofBool] <;>
        simp only [BitVec.slt,decide_eq_true_eq,decide_eq_false_iff_not] at h k <;>
        apply BitVec.eq_of_toInt_eq <;> omega⟩

def selectXor (w : Nat) : Checked :=
  let a : Expr 1 := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let d : Expr w := input 3
  ⟨single [1,w,w,w] .always (select a (bin .xor b c) (bin .xor b d))
      (bin .xor (select a c d) b), "selectXor", by
    apply singleProof
    intro e _ _
    simp only [a,b,c,d,Expr.eval,Op.eval,choose]
    cases e.read 1 0 <;> simp only [choose]
    · split <;> cases e.read w 1 <;> cases e.read w 2 <;> cases e.read w 3 <;>
        simp [bxor,strict,Refines,BitVec.xor_comm]
    · cases e.read w 1 <;> trivial⟩

def cmpXor (w : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  ⟨single [w,w,w] (.zero w 2) (cmp .ne (bin .xor a b) c) (cmp .ne a b), "cmpXor", by
    apply singleProof
    intro e he hg
    have hc := he w 2
    simp only [a,b,c,Expr.eval]
    cases e.read w 0 <;> cases e.read w 1 <;> cases h : e.read w 2 <;> try trivial
    rw [h] at hc
    rw [maskZero _ _ hc (eq_of_beq hg)]
    rename_i x y _
    have hx : (x ^^^ y == 0) = (x == y) := by
      apply Bool.eq_iff_iff.mpr
      simp [BitVec.xor_eq_zero_iff]
    simp only [Op.eval,bxor,strict,compareVal,bne,hx,Refines]⟩

def selectCmp (w : Nat) (ne : Bool) : Checked :=
  let a : Expr 1 := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let s := cmp (if ne then .ne else .eq) (select a b c) (if ne then b else c)
  let g := if ne then Guard.ult w 2 1 else Guard.ult w 1 2
  ⟨single [1,w,w] g s (select a (lit 0) (lit 1)), "selectCmp", by
    apply singleProof
    intro e he hg
    have hb := he w 1
    have hc := he w 2
    cases ne <;> simp only [s,b,c,a,g,Guard.holds,Bool.false_eq_true,ite_true,ite_false,
        decide_eq_true_eq,Expr.eval] at hg ⊢ <;> cases e.read 1 0 <;> try trivial
    all_goals
      simp only [choose]
      split <;> cases h : e.read w 1 <;> cases k : e.read w 2 <;> try simp [compareVal,Refines,BitVec.ofBool,bne]
    all_goals
      rw [h] at hb
      rw [k] at hc
      first | have diff := sortedDiff hb hc hg | have diff := sortedDiff hc hb hg
      simp [diff]⟩

def comparisons : List Checked :=
  ([8,16,32,64].flatMap fun w =>
    [minMax w false,minMax w true,selectXor w,cmpXor w,selectCmp w false,selectCmp w true]) ++
  [rangeAbs 8 (by decide),rangeAbs 16 (by decide),rangeAbs 32 (by decide),
   rangeAbs 64 (by decide)] ++
  ([27,8,16,32,64,13].map fun w => productCmp w false) ++
  ([4,8,16,32,64].map fun w => productCmp w true)

end GMIR
