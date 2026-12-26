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
end Count
end GMIR
