import GMIR.Traps

/-!
Equations for divisions that both sides of a rewrite can run (I04).

A local statement with divisions that can trap is `guardRule` (GMIR/Traps.lean).
After the poison cases, its goals are equations between bit vectors under the
conditions of the source, and the conditions of the target. `divisionCases`
gives these goals and `divisionFold` closes them with the equations of this
file. The equations hold for each width. Bit vector division has a value for
each operand, so most of them need no condition.
-/

namespace GMIR.DivisionFolds
variable {w v : Nat}

/-! ## The remainder from the quotient -/

theorem umod_eq (x y : BitVec w) : x % y = x - x / y * y := by
  have h : x / y * y + x % y = x := by
    apply BitVec.eq_of_toNat_eq
    have d := Nat.div_add_mod x.toNat y.toNat
    have m : x.toNat / y.toNat * y.toNat + x.toNat % y.toNat = x.toNat := by
      rw [Nat.mul_comm]; exact d
    have lt := x.isLt
    have le : x.toNat / y.toNat * y.toNat ≤ x.toNat := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le lt), m, Nat.mod_eq_of_lt lt]
  exact (BitVec.eq_sub_iff_add_eq.2 (by rw [BitVec.add_comm]; exact h))

theorem srem_eq (x y : BitVec w) : x.srem y = x - x.sdiv y * y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv, Int.sub_bmod_bmod, ← Int.sub_bmod_bmod,
    Int.bmod_mul_bmod, Int.sub_bmod_bmod, Int.mul_comm, ← Int.tmod_def, ← BitVec.toInt_srem,
    BitVec.toInt_bmod_cancel]

/-! ## A division in a wider type -/

theorem udiv_wide (h : w ≤ v) (x y : BitVec w) : (x.setWidth v / y.setWidth v).setWidth w = x / y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_setWidth_of_le h, BitVec.toNat_setWidth_of_le h,
    BitVec.toNat_udiv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem umod_wide (h : w ≤ v) (x y : BitVec w) : (x.setWidth v % y.setWidth v).setWidth w = x % y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_setWidth_of_le h, BitVec.toNat_setWidth_of_le h,
    BitVec.toNat_umod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]

theorem toInt_narrow (h : w ≤ v) (x : BitVec v) : (x.setWidth w).toInt = x.toInt.bmod (2 ^ w) := by
  rw [BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h)]

theorem sdiv_wide (h : w ≤ v) (x y : BitVec w) :
    ((x.signExtend v).sdiv (y.signExtend v)).setWidth w = x.sdiv y := by
  apply BitVec.eq_of_toInt_eq
  rw [toInt_narrow h, BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le h, BitVec.toInt_signExtend_of_le h,
    Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h), BitVec.toInt_sdiv]

theorem srem_wide (h : w ≤ v) (x y : BitVec w) :
    ((x.signExtend v).srem (y.signExtend v)).setWidth w = x.srem y := by
  apply BitVec.eq_of_toInt_eq
  rw [toInt_narrow h, BitVec.toInt_srem, BitVec.toInt_signExtend_of_le h, BitVec.toInt_signExtend_of_le h,
    ← BitVec.toInt_srem, BitVec.toInt_bmod_cancel]

/-! The conditions of the wider division follow from those of the narrow one. -/

theorem zext_zero (h : w ≤ v) (y : BitVec w) : y.setWidth v = 0#v ↔ y = 0#w := by
  constructor
  · intro e
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_setWidth_of_le h] at this
    simpa using this
  · rintro rfl; simp

theorem sext_inj (h : w ≤ v) (x y : BitVec w) : x.signExtend v = y.signExtend v ↔ x = y := by
  constructor
  · intro e
    apply BitVec.eq_of_toInt_eq
    have := congrArg BitVec.toInt e
    rwa [BitVec.toInt_signExtend_of_le h, BitVec.toInt_signExtend_of_le h] at this
  · rintro rfl; rfl

theorem sext_zero (h : w ≤ v) (y : BitVec w) : y.signExtend v = 0#v ↔ y = 0#w := by
  have z : (0#w).signExtend v = 0#v := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le h]
    simp
  rw [← z, sext_inj h]

theorem sext_ones (k : 0 < w) (h : w ≤ v) (y : BitVec w) :
    y.signExtend v = BitVec.allOnes v ↔ y = BitVec.allOnes w := by
  have z : (BitVec.allOnes w).signExtend v = BitVec.allOnes v := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le h, BitVec.toInt_allOnes, BitVec.toInt_allOnes]
    simp [k, Nat.lt_of_lt_of_le k h]
  rw [← z, sext_inj h]

/-- The same with the literal that a statement has. -/
theorem sext_ones_lit (k : 0 < w) (h : w ≤ v) (y : BitVec w) (m : BitVec v) (ones : m = BitVec.allOnes v) :
    y.signExtend v = m ↔ y = BitVec.allOnes w := by
  subst ones; exact sext_ones k h y

/-- A sign-extended value is never the signed minimum of the wider type. -/
theorem sext_ne_min (h : w < v) (x : BitVec w) : x.signExtend v ≠ BitVec.intMin v := by
  intro e
  have i := congrArg BitVec.toInt e
  rw [BitVec.toInt_signExtend_of_le (Nat.le_of_lt h), BitVec.toInt_intMin] at i
  have p : 2 ^ (v - 1) < 2 ^ v := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt p] at i
  have lo := BitVec.le_toInt x
  have q : 2 ^ (w - 1) < 2 ^ (v - 1) ∨ w = 0 := by
    by_cases z : w = 0
    · exact .inr z
    · exact .inl (Nat.pow_lt_pow_right (by decide) (by omega))
  rcases q with q | rfl
  · have q' : ((2 ^ (w - 1) : Nat) : Int) < ((2 ^ (v - 1) : Nat) : Int) := by exact_mod_cast q
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] at q' i
    omega
  · have r : 0 < 2 ^ (v - 1) := Nat.two_pow_pos _
    have x0 : x.toInt = 0 := by
      have : x = 0#0 := BitVec.eq_of_toNat_eq (by omega)
      subst this; rfl
    omega

theorem sext_ne_min_lit (h : w < v) (x : BitVec w) (m : BitVec v) (min : m = BitVec.intMin v) :
    x.signExtend v = m ↔ False := by
  subst min; exact iff_false_intro (sext_ne_min h x)

/-! ## Powers of two -/

theorem shl_toNat (s : Nat) (h : s < w) : (1#w <<< s).toNat = 2 ^ s := by
  have p : 2 ^ s < 2 ^ w := Nat.pow_lt_pow_right (by decide) h
  have one : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt one, Nat.one_shiftLeft, Nat.mod_eq_of_lt p]

theorem shl_ne_zero (s : Nat) (h : s < w) : 1#w <<< s ≠ 0#w := by
  intro e
  have := congrArg BitVec.toNat e
  rw [shl_toNat s h] at this
  have := Nat.two_pow_pos s
  simp at *

theorem udiv_shl (x : BitVec w) (s : Nat) (h : s < w) : x / 1#w <<< s = x >>> s := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, shl_toNat s h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem mask_toNat (s : Nat) (h : s < w) : (1#w <<< s - 1#w).toNat = 2 ^ s - 1 := by
  have p : 2 ^ s < 2 ^ w := Nat.pow_lt_pow_right (by decide) h
  have one : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have pos := Nat.two_pow_pos s
  rw [BitVec.toNat_sub, shl_toNat s h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt one]
  have : 2 ^ w - 1 + 2 ^ s = 2 ^ w + (2 ^ s - 1) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem umod_shl (x : BitVec w) (s : Nat) (h : s < w) : x % 1#w <<< s = x &&& (1#w <<< s - 1#w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, shl_toNat s h, BitVec.toNat_and, mask_toNat s h, Nat.and_two_pow_sub_one_eq_mod]

/-- The combiner writes the mask as a sum with minus one. -/
theorem umod_shl_add (x m : BitVec w) (s : Nat) (h : s < w) (ones : m = BitVec.allOnes w) :
    x % 1#w <<< s = x &&& (1#w <<< s + m) := by
  subst ones
  rw [umod_shl x s h, BitVec.sub_eq_add_neg, BitVec.neg_one_eq_allOnes]

/-! ## Minus one, equal operands -/

theorem sdiv_ones (x m : BitVec w) (ones : m = BitVec.allOnes w) : x.sdiv m = -x := by
  subst ones
  by_cases z : w = 0
  · subst z; exact BitVec.eq_of_toNat_eq (by omega)
  · apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv, BitVec.toInt_allOnes, BitVec.toInt_neg]
    simp [Nat.pos_of_ne_zero z, Int.tdiv_neg]

theorem srem_ones (x m : BitVec w) (ones : m = BitVec.allOnes w) : x.srem m = 0#w := by
  subst ones
  by_cases z : w = 0
  · subst z; exact BitVec.eq_of_toNat_eq (by omega)
  · apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem, BitVec.toInt_allOnes]
    simp [Nat.pos_of_ne_zero z]

theorem udiv_same (x : BitVec w) (h : x ≠ 0#w) : x / x = 1#w := by
  rw [BitVec.udiv_self]; simp [h]

theorem sdiv_same (x : BitVec w) (h : x ≠ 0#w) : x.sdiv x = 1#w := by
  rw [BitVec.sdiv_self]; simp [h]

/-! ## The complement of a branch condition (`flipRule`) -/

theorem not_ofBool (b : Bool) : BitVec.ofBool b ^^^ 1#1 = BitVec.ofBool (!b) := by cases b <;> rfl

/-! ## Goals of a local statement

The equations of `Expr.eval` on defined operands and on an `if`. Each `if` moves
out of the operations, up to the refinement, where it is a condition. -/

variable {u : Nat} (p : Prop) [Decidable p]

theorem refines_val (a b : BitVec w) : Refines (.val a) (.val b) ↔ a = b := Iff.rfl
theorem refines_poison (b : Value w) : Refines .poison b ↔ True := Iff.rfl
theorem refines_undefined (a : BitVec w) : Refines (.val a) .poison ↔ False := Iff.rfl

theorem refines_if (a b c : Value w) :
    Refines (if p then a else b) c ↔ (p → Refines a c) ∧ (¬p → Refines b c) := by
  by_cases h : p <;> simp [h]

theorem refines_of_if (a b c : Value w) :
    Refines a (if p then b else c) ↔ (p → Refines a b) ∧ (¬p → Refines a c) := by
  by_cases h : p <;> simp [h]

theorem strict_val (f : BitVec w → BitVec w → BitVec w) (a b : BitVec w) :
    strict f (.val a) (.val b) = .val (f a b) := rfl
theorem strict_left (f : BitVec w → BitVec w → BitVec w) (b : Value w) : strict f .poison b = .poison := rfl
theorem strict_right (f : BitVec w → BitVec w → BitVec w) (a : Value w) : strict f a .poison = .poison := by
  cases a <;> rfl
theorem strict_if_left (f : BitVec w → BitVec w → BitVec w) (a b c : Value w) :
    strict f (if p then a else b) c = if p then strict f a c else strict f b c := by split <;> rfl
theorem strict_if_right (f : BitVec w → BitVec w → BitVec w) (a b c : Value w) :
    strict f c (if p then a else b) = if p then strict f c a else strict f c b := by split <;> rfl

theorem compare_val (q : Pred) (a b : BitVec w) : compareVal q (.val a) (.val b) = .val (BitVec.ofBool (match q with
    | .slt => a.slt b | .sge => b.sle a | .sle => a.sle b | .uge => b.ule a | .ule => a.ule b
    | .eq => a == b | .ne => a != b | .sgt => b.slt a | .ugt => b.ult a | .ult => a.ult b)) := rfl
theorem compare_left (q : Pred) (b : Value w) : compareVal q .poison b = .poison := rfl
theorem compare_right (q : Pred) (a : Value w) : compareVal q a .poison = .poison := by cases a <;> rfl
theorem compare_if_left (q : Pred) (a b c : Value w) :
    compareVal q (if p then a else b) c = if p then compareVal q a c else compareVal q b c := by split <;> rfl
theorem compare_if_right (q : Pred) (a b c : Value w) :
    compareVal q c (if p then a else b) = if p then compareVal q c a else compareVal q c b := by split <;> rfl

theorem choose_val (c : BitVec 1) (a b : Value w) : choose (.val c) a b = if c = 1#1 then a else b := rfl
theorem choose_poison (a b : Value w) : choose .poison a b = .poison := rfl
theorem choose_if (c d : Value 1) (a b : Value w) :
    choose (if p then c else d) a b = if p then choose c a b else choose d a b := by split <;> rfl

theorem resize_val (s : Bool) (a : BitVec w) :
    (resizeVal s (.val a) : Value v) = .val (if s then a.signExtend v else a.setWidth v) := rfl
theorem resize_poison (s : Bool) : (resizeVal s (.poison : Value w) : Value v) = .poison := rfl
theorem resize_if (s : Bool) (a b : Value w) :
    (resizeVal s (if p then a else b) : Value v) = if p then resizeVal s a else resizeVal s b := by split <;> rfl

theorem shift_val (f : BitVec w → Nat → BitVec w) (a : BitVec w) (b : BitVec u) :
    shift f (.val a) (.val b) = if b.toNat < w then .val (f a b.toNat) else .poison := rfl
theorem shift_left (f : BitVec w → Nat → BitVec w) (b : Value u) : shift f .poison b = .poison := rfl
theorem shift_right (f : BitVec w → Nat → BitVec w) (a : Value w) : shift f a (.poison : Value u) = .poison := by
  cases a <;> rfl
theorem shift_if_left (f : BitVec w → Nat → BitVec w) (a b : Value w) (c : Value u) :
    shift f (if p then a else b) c = if p then shift f a c else shift f b c := by split <;> rfl
theorem shift_if_right (f : BitVec w → Nat → BitVec w) (a b : Value u) (c : Value w) :
    shift f c (if p then a else b) = if p then shift f c a else shift f c b := by split <;> rfl

/-- Evaluate both sides. The rest are equations between bit vectors, under the
    conditions of the source divisions, and the conditions of the target divisions. -/
macro "divisionCases" : tactic => `(tactic| (
  simp only [add, sub, band, bor, bxor, requireBit, strict_val, strict_left, strict_right, strict_if_left,
    strict_if_right, compare_val, compare_left, compare_right, compare_if_left, compare_if_right, choose_val,
    choose_poison, choose_if, resize_val, resize_poison, resize_if, shift_val, shift_left, shift_right,
    shift_if_left, shift_if_right, divRem, ofBool_iff, refines_val, refines_poison, refines_undefined, refines_if,
    refines_of_if, beq_iff_eq, bne_iff_ne, ne_eq, Bool.false_eq_true, if_false, if_true, implies_true, and_true,
    true_and, imp_false, Classical.not_not]
  try trivial
  repeat' (first | (refine ⟨?_, ?_⟩) | intro _)
  all_goals try trivial))

theorem nonneg_sdiv (x y : BitVec w) (hx : x.msb = false) (hy : y.msb = false) :
    x.sdiv y = x / y := by simp [BitVec.sdiv, hx, hy]

theorem nonneg_srem (x y : BitVec w) (hx : x.msb = false) (hy : y.msb = false) :
    x.srem y = x % y := by simp [BitVec.srem, hx, hy]

theorem power_shift (k : Nat) (p : BitVec w) (hp : p = 1#w <<< k) (s : Nat) :
    p <<< s ≠ 0#w ↔ k + s < w := by
  rw [hp, ← BitVec.shiftLeft_add]
  exact ⟨fun h => Nat.lt_of_not_le fun ge => h (BitVec.shiftLeft_eq_zero ge), shl_ne_zero _⟩

theorem power_div (k : Nat) (p : BitVec w) (hp : p = 1#w <<< k) (x : BitVec w) (s : Nat)
    (h : k + s < w) : x / (p <<< s) = x >>> (k + s) := by
  rw [hp, ← BitVec.shiftLeft_add, udiv_shl _ _ h]

theorem power_left (k : Nat) (p : BitVec w) (hp : p = 1#w <<< k) (s : Nat) :
    p <<< s = 1#w <<< (k + s) := by
  rw [hp, ← BitVec.shiftLeft_add]

theorem power_exact (k : Nat) (p : BitVec w) (hp : p = 1#w <<< k) (x : BitVec w) (s : Nat)
    (h : k + s < w) : x % (p <<< s) = 0#w ↔ x >>> (k + s) <<< (k + s) = x := by
  rw [umod_eq, power_div k p hp x s h, hp, ← BitVec.shiftLeft_add]
  rw [BitVec.shiftLeft_eq_mul_twoPow (1#w), BitVec.one_mul, BitVec.mul_twoPow_eq_shiftLeft]
  exact (eq_comm.trans BitVec.eq_sub_iff_add_eq).trans (by rw [BitVec.zero_add])

theorem power_mask (x d m : BitVec w) (h : d ≠ 0#w) (ones : m = BitVec.allOnes w)
    (power : ∃ s : Nat, d = 1#w <<< s) : x % d = x &&& (d + m) := by
  obtain ⟨s, rfl⟩ := power
  exact umod_shl_add _ _ s (Nat.lt_of_not_le fun ge => h (BitVec.shiftLeft_eq_zero ge)) ones

theorem power_right (k : Nat) (p : BitVec w) (hp : p = 1#w <<< k) (s : Nat)
    (h : p >>> s ≠ 0#w) : p >>> s = 1#w <<< (k - s) := by
  have bounds : s ≤ k ∧ k < w := by
    apply Classical.byContradiction
    intro hn
    apply h
    rw [hp]
    ext i
    simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    omega
  rw [hp]
  ext i
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  omega

/-- Close one goal of `divisionCases`. -/
macro "divisionFold" : tactic => `(tactic| first
  | done
  | rfl
  | assumption
  | contradiction
  | (simp_all +ground only []; done)
  | (simp +ground (disch := simp +ground) only [nonneg_sdiv, nonneg_srem] at * <;> contradiction)
  | exact umod_shl_add _ _ _ (by assumption) (by decide)
  | (simp (disch := first | assumption | decide | omega) only [umod_eq, srem_eq]; done)
  | (simp only [not_ofBool, umod_eq, srem_eq, bne, BitVec.ule_eq_not_ult, BitVec.sle_eq_not_slt, Bool.not_not]; done)
  | (simp_all; done)
  | (simp_all (disch := first | assumption | decide | omega) [udiv_wide, umod_wide, sdiv_wide, srem_wide, zext_zero,
      sext_zero, sext_ones_lit, sext_ne_min_lit, udiv_shl, umod_shl, shl_ne_zero, sdiv_ones, srem_ones,
      udiv_same, sdiv_same]; done)
  | (simp (disch := first | assumption | decide | omega) only [udiv_wide, umod_wide, sdiv_wide, srem_wide, udiv_shl,
      umod_shl, sdiv_ones, srem_ones, udiv_same, sdiv_same, BitVec.zero_sub, BitVec.and_zero, BitVec.zero_and]; done)
  | (simp_all [umod_eq, srem_eq, BitVec.add_comm, BitVec.mul_comm, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm]; done)
  -- The operands can come from other changed code: nested masks and sums of constants.
  | (simp_all [umod_eq, srem_eq, BitVec.and_assoc, BitVec.or_assoc, BitVec.xor_assoc, BitVec.add_assoc]; done)
  | grind)

end GMIR.DivisionFolds
