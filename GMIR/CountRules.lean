import GMIR.Catalog

namespace GMIR

def countRules (w : Nat) : List Checked :=
  let a : Expr w := .input 0
  let count (op : Count) : Expr w := .count op a
  [⟨single [w] .always (count .leadingNZ) (count .leading), "dropLeadingZeroPoison", by
      apply singleProof
      exact fun e _ _ => (Count.dropZeroPoison (v := w) (e.read w 0)).1⟩,
   ⟨single [w] .always (count .trailingNZ) (count .trailing), "dropTrailingZeroPoison", by
      apply singleProof
      exact fun e _ _ => (Count.dropZeroPoison (v := w) (e.read w 0)).2⟩]

namespace Count

theorem masked {w : Nat} (n : Nat) (h : n ≤ w) (x : BitVec w) :
    (x &&& (BitVec.allOnes n).setWidth w).cpop.toNat = (x.setWidth n).cpop.toNat := by
  rw [← BitVec.toNat_cpop_setWidth_eq_of_le (x := x.setWidth n) h]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, hi, Bool.and_comm]

theorem resized {w v : Nat} (x : BitVec w) (h : w < 2^v) :
    (x.cpop.setWidth v).toNat = x.cpop.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt x.toNat_cpop_le h)]

/-- Setting the first discarded bit makes a wide count stop at the narrow
width, including when all the low bits are zero. -/
theorem trailingSentinel {w : Nat} (n : Nat) (h : n < w) (x : BitVec w) :
    (x ||| BitVec.twoPow w n).ctz.toNat = (x.setWidth n).ctz.toNat := by
  have nz : x ||| BitVec.twoPow w n ≠ 0#w := by
    intro hz
    have := congrArg (fun b : BitVec w => b.getLsbD n) hz
    simp [h] at this
  rw [BitVec.toNat_ctz_of_ne_zero nz]
  apply Nat.trailingZeros_eq_of_testBit
  · change (x ||| BitVec.twoPow w n).getLsbD (x.setWidth n).ctz.toNat = true
    by_cases z : x.setWidth n = 0#n
    · simp [z, h]
    · have t := BitVec.getLsbD_true_ctz_of_ne_zero z
      simp only [BitVec.getLsbD_setWidth, Bool.and_eq_true] at t
      simp [t.2]
  · intro i hi
    change (x ||| BitVec.twoPow w n).getLsbD i = false
    have bound : i < n := by
      by_cases z : x.setWidth n = 0#n
      · simpa [z] using hi
      · have lt := BitVec.ctz_lt_iff_ne_zero.mpr z
        simp [BitVec.lt_def] at lt
        omega
    have t := BitVec.getLsbD_false_of_lt_ctz hi
    simp [bound] at t
    simp [BitVec.getLsbD_twoPow, Nat.ne_of_gt bound, t]
end Count
end GMIR
