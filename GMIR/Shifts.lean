import GMIR.Bounds
import GMIR.Overflow

namespace GMIR
open Expr

def maskedRight (w v : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr v := input 1
  let c : Expr w := input 2
  ⟨single [w,v,w] (.ashrMask w v) (bin .and (ashr a b) c) (lshr a b),
    "maskedRight", by
      apply singleProof
      intro e he hg
      have hb := he v 1
      have hc := he w 2
      simp only [Guard.holds,Bool.and_eq_true] at hg
      simp only [a,b,c,Expr.eval,Op.eval,band]
      cases e.read w 0 <;> cases h : e.read v 1 <;> try trivial
      rename_i x y
      by_cases hy : y.toNat < w
      case neg => simp only [shift,hy,ite_false,strict]; trivial
      cases k : e.read w 2 <;> simp only [shift,hy,ite_true,strict] <;> try trivial
      rename_i z
      rw [h] at hb
      rw [k] at hc
      have lo := lower hb
      have hi := upper hb
      apply BitVec.eq_of_getLsbD_eq
      intro i l
      rw [BitVec.getLsbD_and,BitVec.getLsbD_sshiftRight,BitVec.getLsbD_ushiftRight]
      by_cases small : y.toNat + i < w
      · rw [bitOne hc (lowBit hg.2 (by omega : i < _))]
        simp [small,Nat.not_le.mpr l]
      · rw [bitZero hc (topBit hg.1 l (by omega)),BitVec.getLsbD_of_ge x _ (by omega)]
        simp⟩

def maskedLeft (w : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  ⟨single [w,w,w] (.shlMask w) (shl (bin .and a b) c) (shl a c), "maskedLeft", by
    apply singleProof
    intro e he hg
    have hb := he w 1
    have hc := he w 2
    simp only [Guard.holds] at hg
    simp only [a,b,c,Expr.eval,Op.eval,band]
    cases e.read w 0 <;> cases h : e.read w 1 <;> cases k : e.read w 2 <;>
      simp only [strict,shift] <;> try trivial
    split <;> try trivial
    rename_i x y z hz
    rw [h] at hb
    rw [k] at hc
    have lo := lower hc
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and]
    by_cases l : i < z.toNat
    · simp [l]
    · rw [bitOne hb (lowBit hg (by omega : i - z.toNat < _)),Bool.and_true]⟩

theorem amount {w : Nat} (hw : 8 ≤ w) (bound : w ≤ 64) (even : w % 2 = 0)
    (y z : BitVec w) (fy fz : Facts w) (hy : fy.Contains (.val y)) (hz : fz.Contains (.val z))
    (h : bottom fz.one fy.max) (k : bottom fy.zero (w - fz.min))
    (lt : z.toNat < w) : y.toNat = 0 ∨ z.toNat = w - 1 := by
  have lo := lower hz
  have hi := upper hy
  have small : y.toNat < 8 := by
    apply Classical.byContradiction
    intro h'
    have hz8 : z.setWidth 8 = BitVec.allOnes 8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i l
      rw [BitVec.getLsbD_setWidth,bitOne hz (lowBit h (by omega : i < _))]
      rw [BitVec.getLsbD_allOnes]
      simp [l]
    have u := congrArg BitVec.toNat hz8
    simp [BitVec.toNat_setWidth] at u
    omega
  by_cases zero : y.toNat = 0
  · exact .inl zero
  have odd := bitOne hz (lowBit h (by omega : 0 < _))
  have odd' : z.toNat % 2 = 1 := by
    simpa [BitVec.getLsbD,Nat.testBit] using odd
  right
  apply Classical.byContradiction
  intro h'
  have heq : y.setWidth 3 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i l
    rw [BitVec.getLsbD_setWidth,bitZero hy (lowBit k (by omega : i < _))]
    simp
  have u := congrArg BitVec.toNat heq
  simp [BitVec.toNat_setWidth] at u
  omega

def doubleRight (w : Nat) (hw : 8 ≤ w) (bound : w ≤ 64) (even : w % 2 = 0) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  ⟨single [w,w,w] (.doubleShift w) (lshr (ashr a b) c) (lshr a c), "doubleRight", by
    apply singleProof
    intro e he hg
    have hb := he w 1
    have hc := he w 2
    simp only [Guard.holds,Bool.and_eq_true] at hg
    simp only [a,b,c,Expr.eval]
    cases e.read w 0 <;> cases h : e.read w 1 <;> try trivial
    rename_i x y
    by_cases hy : y.toNat < w
    case neg => simp only [shift,hy,ite_false]; trivial
    cases k : e.read w 2 <;> simp only [shift,hy,ite_true] <;> try trivial
    rename_i z
    split <;> try trivial
    rename_i l
    rw [h] at hb
    rw [k] at hc
    rcases amount hw bound even y z _ _ hb hc hg.1 hg.2 l with zero | last
    · rw [zero,BitVec.sshiftRight_zero]
      trivial
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight]
    by_cases lt : z.toNat + i < w
    · rw [show z.toNat + i = w - 1 by omega, BitVec.getLsbD_sshiftRight,
          BitVec.msb_eq_getLsbD_last]
      simp [show ¬w ≤ w - 1 by omega]
      intro hlt
      rw [show y.toNat = 0 by omega,Nat.zero_add]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega),BitVec.getLsbD_of_ge _ _ (by omega)]⟩

def shifts :=
  [maskedRight 16 8,maskedRight 32 8,maskedRight 32 16,maskedRight 64 8,
   maskedRight 64 16,maskedRight 64 32,
   doubleRight 8 (by decide) (by decide) (by decide),
   doubleRight 16 (by decide) (by decide) (by decide),
   doubleRight 32 (by decide) (by decide) (by decide),
   doubleRight 64 (by decide) (by decide) (by decide)] ++
  [8,16,32,64].flatMap fun w => [maskedRight w w,maskedLeft w]

theorem sat_high {w : Nat} (x : Int) (h : 2 * (2 : Int)^(w-1) - 1 ≤ x) :
    sat w false x = BitVec.allOnes w := by
  have hp : 0 < (2 : Int)^(w-1) := Int.pow_pos (by decide)
  simp only [sat, Bool.false_eq_true, ↓reduceIte, Int.min_eq_right h,
    Int.max_eq_right (by omega : (0 : Int) ≤ 2 * 2^(w-1) - 1)]
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ w =>
    simp only [Nat.succ_sub_one]
    rw [show (2 : Int) * 2^w - 1 = 2^(w+1) - 1 by rw [Int.pow_succ, Int.mul_comm]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes, show (2 : Int)^(w+1) = ↑((2 : Nat)^(w+1)) by simp]
    have pos : 0 < 2^(w+1) := Nat.two_pow_pos _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem sat_or_high {w : Nat} (x y : Nat) (k : Int) (hk : 0 ≤ k)
    (h : 2 * (2 : Int)^(w-1) - 1 ≤ y * k) :
    sat w false (↑(x ||| y) * k) = BitVec.allOnes w :=
  sat_high _ (Int.le_trans h (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr Nat.right_le_or) hk))

end GMIR
