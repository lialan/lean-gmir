import GMIR.Region

/-! Low bits retained by the mask after widening a scalar operation. -/
namespace GMIR.MaskedCasts

variable {w v u : Nat}

/-- Expose the truncation so that arithmetic can be pushed through it. -/
theorem low (k : Nat) (m : BitVec w) (h : m = (BitVec.allOnes k).setWidth w) (x : BitVec w) :
    x &&& m = (x.setWidth k).setWidth w := by
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    decide_eq_true hi, Bool.true_and, Bool.and_comm]

theorem lowSigned (x : BitVec w) (h : w ≤ v) : (x.signExtend v).setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, Nat.lt_of_lt_of_le hi h]
  grind

theorem logical (x : BitVec w) (n : Nat) (h : w ≤ v) :
    ((x.setWidth v) >>> n).setWidth w = x >>> n := by
  rw [← BitVec.setWidth_ushiftRight h, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem signed (x : BitVec w) (n : Nat) (h : w ≤ v) (hv : v ≤ u) :
    (((x.signExtend u).setWidth v).sshiftRight n).setWidth w = x.sshiftRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_signExtend]
  grind

theorem narrowAShr (x : BitVec w) (n : Nat) (h : w ≤ v) :
    ((x.signExtend v).sshiftRight n).setWidth w = x.sshiftRight n := by
  simpa only [BitVec.setWidth_eq] using signed x n h (Nat.le_refl v)

end GMIR.MaskedCasts
