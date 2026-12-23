import GMIR.Region

/-!
Proof steps for truth values with more than one bit, and for comparisons whose signed and unsigned orders are equal
(Phase 2.7, 27B08 and 27B13).

The lemmas are about bit vectors of any width. The tactics that use them are in integration/pairs.py and
integration/families/_orders.py. They are no part of a trusted statement: the kernel checks each proof.
-/

namespace GMIR.TruthFolds

variable {w v : Nat}

/-! ## The bit of a wide truth value -/

theorem truthMask (h : 0 < w) (z : BitVec w) : z &&& 1#w = (z.setWidth 1).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  have two : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt two, Nat.and_one_is_mod, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.pow_one,
    Nat.mod_eq_of_lt (show z.toNat % 2 < 2 ^ w by omega)]

theorem truthWide (h : 0 < w) (c : BitVec 1) : (c.setWidth w).setWidth v = c.setWidth v := by
  apply BitVec.eq_of_toNat_eq
  have two : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by decide) h
  have hc : c.toNat < 2 := c.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show c.toNat < 2 ^ w by omega)]

theorem truthBit (c : BitVec 1) : c.setWidth 1 = c := BitVec.setWidth_eq c

/-! ## The loss of a product, computed at twice the width -/

theorem umulLoss (h : w + w ≤ v) (x y : BitVec w) :
    (((x.setWidth v * y.setWidth v).setWidth w).setWidth v != x.setWidth v * y.setWidth v) = x.umulOverflow y := by
  have hx := x.isLt
  have hy := y.isLt
  have up : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
  have small : x.toNat * y.toNat < 2 ^ v :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx hy) (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) h)
  have pos := Nat.two_pow_pos w
  have low := Nat.mod_lt (x.toNat * y.toNat) pos
  have value : (x.setWidth v * y.setWidth v).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.toNat < 2 ^ v by omega),
      Nat.mod_eq_of_lt (show y.toNat < 2 ^ v by omega), Nat.mod_eq_of_lt small]
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, value,
    Nat.mod_eq_of_lt (show x.toNat * y.toNat % 2 ^ w < 2 ^ v by omega), BitVec.umulOverflow, decide_eq_true_eq]
  constructor
  · intro ne
    rcases Nat.lt_or_ge (x.toNat * y.toNat) (2 ^ w) with lt | ge
    · exact absurd (Nat.mod_eq_of_lt lt) ne
    · exact ge
  · intro ge e
    omega

theorem smulLoss (h : 0 < w ∧ w + w ≤ v) (x y : BitVec w) :
    (((x.signExtend v * y.signExtend v).setWidth w).signExtend v != x.signExtend v * y.signExtend v) = x.smulOverflow y := by
  obtain ⟨pos, h⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
  have cast : ∀ k : Nat, (((2 : Nat) ^ (k + 1) : Nat) : Int) = 2 * 2 ^ k := fun k => by
    rw [Nat.pow_succ]; push_cast; omega
  have hi := BitVec.toInt_mul_toInt_le (x := x) (y := y)
  have lo := BitVec.le_toInt_mul_toInt (x := x) (y := y)
  have grow : (2 : Int) ^ ((n + 1) * 2 - 2) < 2 ^ m := by
    exact_mod_cast Nat.pow_lt_pow_right (a := 2) (by decide) (show (n + 1) * 2 - 2 < m by omega)
  have wide : (2 : Int) ^ n ≤ 2 ^ m := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (show n ≤ m by omega)
  have less : (0 : Int) ≤ 2 ^ ((n + 1) * 2 - 2) := Int.le_of_lt (Int.pow_pos (by decide))
  have half : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have keep : ∀ (k : Nat) (t : Int), -2 ^ k ≤ t → t < 2 ^ k → t.bmod (2 ^ (k + 1)) = t := fun k t a b => by
    have c := cast k
    apply Int.bmod_eq_of_le <;> omega
  have ext : ∀ z : BitVec (n + 1), (z.signExtend (m + 1)).toInt = z.toInt := fun z => by
    have a := BitVec.le_toInt z
    have b := BitVec.toInt_lt (x := z)
    rw [Nat.add_sub_cancel] at a b
    rw [BitVec.signExtend, BitVec.toInt_ofInt]
    exact keep m _ (by omega) (by omega)
  have value : (x.signExtend (m + 1) * y.signExtend (m + 1)).toInt = x.toInt * y.toInt := by
    rw [BitVec.toInt_mul, ext, ext]
    exact keep m _ (by omega) (by omega)
  have low : ((x.signExtend (m + 1) * y.signExtend (m + 1)).setWidth (n + 1)).toInt =
      (x.toInt * y.toInt).bmod (2 ^ (n + 1)) := by
    rw [← value, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd]
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toInt_inj, ext, value, low]
  simp only [BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq, Nat.add_sub_cancel]
  constructor
  · intro ne
    rcases (by omega : (2 : Int) ^ n ≤ x.toInt * y.toInt ∨ x.toInt * y.toInt < -2 ^ n ∨
        (-2 ^ n ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ n)) with c | c | c
    · exact .inl c
    · exact .inr c
    · exact absurd (keep n _ c.1 c.2) ne
  · intro out e
    have c := cast n
    have a := Int.le_bmod (x := x.toInt * y.toInt) (m := 2 ^ (n + 1)) (Nat.two_pow_pos _)
    have b := Int.bmod_lt (x := x.toInt * y.toInt) (m := 2 ^ (n + 1)) (Nat.two_pow_pos _)
    omega

theorem mulLow (h : w ≤ v) (x y : BitVec w) : (x.setWidth v * y.setWidth v).setWidth w = x * y := by
  apply BitVec.eq_of_toNat_eq
  have d := Nat.pow_dvd_pow 2 h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ d, Nat.mul_mod, Nat.mod_mod]

theorem smulLow (h : w ≤ v) (x y : BitVec w) : (x.signExtend v * y.signExtend v).setWidth w = x * y := by
  apply BitVec.eq_of_toInt_eq
  have d : 2 ^ w ∣ 2 ^ v := Nat.pow_dvd_pow 2 h
  have low : ∀ z : BitVec v, (z.setWidth w).toInt = z.toInt.bmod (2 ^ w) := fun z => by
    rw [BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd d]
  have ext : ∀ z : BitVec w, (z.signExtend v).toInt.bmod (2 ^ w) = z.toInt.bmod (2 ^ w) := fun z => by
    rw [BitVec.signExtend, BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd d]
  rw [low, BitVec.toInt_mul, Int.bmod_bmod_of_dvd d, Int.bmod_mul_bmod.symm, Int.mul_bmod_bmod.symm, ext, ext,
    Int.bmod_mul_bmod, Int.mul_bmod_bmod, BitVec.toInt_mul]

/-! ## Equal orders -/

theorem ofBoolOne (b : Bool) : (BitVec.ofBool b = 1#1) = (b = true) := by cases b <;> decide

/-- The same for the numeral in `choose` (GMIR/Region.lean). -/
theorem ofBoolOne' (b : Bool) : (BitVec.ofBool b = (1 : BitVec 1)) = (b = true) := ofBoolOne b

theorem sltWide (h : w < v) (x y : BitVec w) : (x.setWidth v).slt (y.setWidth v) = x.ult y := by
  have big : 2 * 2 ^ w ≤ 2 ^ v := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) h
  have hx := x.isLt
  have hy := y.isLt
  have value : ∀ z : BitVec w, (z.setWidth v).toInt = z.toNat := fun z => by
    have hz := z.isLt
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), ite_eq_left_of_eq_true]
    simp only [eq_iff_iff, iff_true]
    omega
  simp only [BitVec.slt, BitVec.ult, value, Int.ofNat_lt]

theorem sleWide (h : w < v) (x y : BitVec w) : (x.setWidth v).sle (y.setWidth v) = x.ule y := by
  rw [BitVec.sle_eq_not_slt, sltWide h, BitVec.ule_eq_not_ult]

theorem signsEqual {x y : BitVec w} (h : (0#w).sle (x ^^^ y) = true) : x.msb = y.msb := by
  rw [BitVec.sle_eq_not_slt, BitVec.slt_zero_eq_msb, BitVec.msb_xor] at h
  cases a : x.msb <;> cases b : y.msb <;> simp_all

theorem sltSame {x y : BitVec w} (h : (0#w).sle (x ^^^ y) = true) : x.slt y = x.ult y := by
  rw [BitVec.slt_eq_ult, signsEqual h]
  simp

theorem sleSame {x y : BitVec w} (h : (0#w).sle (x ^^^ y) = true) : x.sle y = x.ule y := by
  rw [BitVec.sle_eq_ule, signsEqual h]
  simp

/-- The same for the operands in the other order. -/
theorem sltSame' {x y : BitVec w} (h : (0#w).sle (x ^^^ y) = true) : y.slt x = y.ult x :=
  sltSame (by rwa [BitVec.xor_comm])

theorem sleSame' {x y : BitVec w} (h : (0#w).sle (x ^^^ y) = true) : y.sle x = y.ule x :=
  sleSame (by rwa [BitVec.xor_comm])

/-- Close a goal about one or more comparisons. Each condition of a `samesign` becomes a hypothesis. -/
syntax "orderFold" : tactic
macro_rules
  | `(tactic| orderFold) => `(tactic|
    (simp (disch := decide) only [GMIR.requireBit, bxor, strict, resizeVal, compareVal, choose, sltWide, sleWide, truthWide,
       truthBit, ofBoolOne, ofBoolOne', Bool.false_eq_true, ite_true, ite_false, ↓reduceIte]
     -- Both sides can have the same condition, so the split comes before the cases of `Refines`.
     repeat' split
     all_goals try simp only [Refines]
     all_goals first
       | done
       | exact True.intro
       | with_reducible rfl
       | (exfalso; simp_all; done)
       | (rename_i h
          simp only [sltSame h, sleSame h, sltSame' h, sleSame' h]
          done)
       | (simp_all [Refines, sltSame, sleSame, sltSame', sleSame', BitVec.ule_eq_not_ult]; done)))

end GMIR.TruthFolds
