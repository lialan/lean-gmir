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

/-- The full count fits in the low word when the two widths sum to less
than the number of values representable by one word. -/
theorem merged {w n : Nat} (x y : BitVec w) (j : Nat) (hn : n = w + w)
    (hj : j = w) (h : n < 2^w) :
    (x.setWidth n ||| y.setWidth n <<< j).cpop = (x.cpop + y.cpop).setWidth n := by
  subst n j
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  have hx := x.toNat_cpop_le
  have hy := y.toNat_cpop_le
  rw [BitVec.toNat_cpop_append, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega),
      Nat.add_comm]

/-- Assemble adjacent byte counts through successive pairwise widening sums. -/
theorem pairedShift {w m n : Nat} (x : BitVec w) (i j : Nat) (hn : n = m + m)
    (hj : j = i + m) :
    (((x >>> i).setWidth m).cpop.setWidth n + ((x >>> j).setWidth m).cpop.setWidth n) =
      ((x >>> i).setWidth n).cpop := by
  subst n j
  rw [BitVec.add_comm, ← BitVec.cpop_append]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  split
  · simp [*]
  · simp [hk, show k - m < m by omega, show i + m + (k - m) = i + k by omega]

theorem paired {w m n : Nat} (x : BitVec w) (j : Nat) (hn : n = m + m) (hj : j = m) :
    ((x.setWidth m).cpop.setWidth n + ((x >>> j).setWidth m).cpop.setWidth n) =
      (x.setWidth n).cpop := by
  simpa using pairedShift (m := m) x 0 j hn (by omega)

open _root_.BitVec in
/-- Adding all ones propagates a carry from the lowest set bit upwards.
For zero the mask covers the entire word. -/
theorem trailingMask {w : Nat} (x y : BitVec w) (hy : y = allOnes w) :
    ((x ^^^ y) &&& (x + y)).cpop = x.ctz := by
  subst y
  have bound : x.ctz.toNat ≤ w := by
    by_cases hx : x = 0
    · simp [hx]
    · have h := ctz_lt_iff_ne_zero.mpr hx
      simp [lt_def] at h
      omega
  have bit : ∀ i, i < w → i = x.ctz.toNat → x.getLsbD i = true := by
    intro i hi e
    subst i
    apply getLsbD_true_ctz_of_ne_zero
    intro h
    simp [h] at hi
  have carries (i : Nat) (hi : i ≤ w) :
      BitVec.carry i x (allOnes w) false = decide (x.ctz.toNat < i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [carry_succ, ih (by omega)]
      have ilt : i < w := by omega
      rcases Nat.lt_trichotomy i x.ctz.toNat with h|h|h
      · simp [-getLsbD_eq_getElem, ilt, getLsbD_false_of_lt_ctz h, show ¬x.ctz.toNat < i + 1 by omega,
              show ¬x.ctz.toNat < i by omega]
      · subst i
        simp [-getLsbD_eq_getElem, ilt, bit _ ilt rfl]
      · simp [ilt, h, show x.ctz.toNat < i + 1 by omega]
  have mask : (x ^^^ allOnes w) &&& (x + allOnes w) = (allOnes x.ctz.toNat).setWidth w := by
    apply eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_and, getLsbD_add hi, carries i (by omega)]
    rcases Nat.lt_trichotomy i x.ctz.toNat with h|h|h
    · simp [-getLsbD_eq_getElem, hi, getLsbD_false_of_lt_ctz h, h, show ¬x.ctz.toNat < i by omega]
    · subst i
      simp [-getLsbD_eq_getElem, hi, bit _ hi rfl]
    · simp [hi, h, show ¬i < x.ctz.toNat by omega]
  apply eq_of_toNat_eq
  rw [mask, toNat_cpop_setWidth_eq_of_le bound, cpop_allOnes]
  simp
end Count
end GMIR
