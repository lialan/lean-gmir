import GMIR

/-!
Shifts and their flags in complete programs (I02).

The renderer (`flag_tree` in `integration/region_program.py`) writes the
definitions of this file, and `tests/test_shifts.py` makes Lean compare each
rendered shift with them. The theorems give the meaning in integers, with the
words of LangRef. They hold for each width of the value and of the amount.

The amount is unsigned. An amount that is not less than the width gives poison,
and no theorem here reduces an amount modulo the width.
-/

namespace RegionShifts
open GMIR Flags

variable {w v : Nat}

/-! ## The flagged shifts, as the renderer writes them -/

def keepsNUW (a : Expr w) (b : Expr v) : Expr 1 := .cmp .eq a (.lshr (.shl a b : Expr w) b)
def keepsNSW (a : Expr w) (b : Expr v) : Expr 1 := .cmp .eq a (.ashr (.shl a b : Expr w) b)
def keepsLow (r a : Expr w) (b : Expr v) : Expr 1 := .cmp .eq a (.shl r b)

def shlNUW (a : Expr w) (b : Expr v) : Expr w := .requireBit (keepsNUW a b) (.shl a b)
def shlNSW (a : Expr w) (b : Expr v) : Expr w := .requireBit (keepsNSW a b) (.shl a b)
def shlBoth (a : Expr w) (b : Expr v) : Expr w := .requireBit (keepsNSW a b) (shlNUW a b)
def lshrExact (a : Expr w) (b : Expr v) : Expr w := .requireBit (keepsLow (.lshr a b) a b) (.lshr a b)
def ashrExact (a : Expr w) (b : Expr v) : Expr w := .requireBit (keepsLow (.ashr a b) a b) (.ashr a b)

/-! ## Integers -/

theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
theorem two_pow_le {m n : Nat} (h : m ≤ n) : (2 : Int) ^ m ≤ 2 ^ n := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  exact_mod_cast this
theorem two_pow_top {n : Nat} (h : 0 < n) : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Int.pow_succ, Int.mul_comm]
  rfl
theorem shiftRight_int (z : Int) (n : Nat) : z >>> n = z / 2 ^ n := by
  rw [Int.shiftRight_eq_div_pow]
  norm_cast

theorem toInt_shl_bmod (x : BitVec w) (n : Nat) : (x <<< n).toInt = (x.toInt * 2 ^ n).bmod (2 ^ w) := by
  rw [BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod, Int.shiftLeft_eq]

theorem toInt_shl (x : BitVec w) (n : Nat) : ∃ k : Int, (x <<< n).toInt = x.toInt * 2 ^ n + 2 ^ w * k := by
  refine ⟨-(x.toInt * 2 ^ n).bdiv (2 ^ w), ?_⟩
  have := Int.bmod_add_bdiv (x.toInt * 2 ^ n) (2 ^ w)
  rw [toInt_shl_bmod, Int.mul_neg]
  push_cast at this
  omega

theorem toInt_shl_of_signed {x : BitVec w} {n : Nat} (pos : 0 < w) (h : Signed w (x.toInt * 2 ^ n)) :
    (x <<< n).toInt = x.toInt * 2 ^ n := by
  have top := two_pow_top pos
  obtain ⟨lo, hi⟩ := h
  rw [toInt_shl_bmod]
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

/-! ## Poison and large amounts -/

theorem shift_poison_value (f : BitVec w → Nat → BitVec w) (n : Value v) : shift f .poison n = .poison := rfl
theorem shift_poison_amount (f : BitVec w → Nat → BitVec w) (x : Value w) :
    shift f x (.poison : Value v) = .poison := by cases x <;> rfl

/-- Each shift by the width or more is poison, for each type of the amount. -/
theorem shift_large (f : BitVec w → Nat → BitVec w) (x : Value w) {n : BitVec v} (h : w ≤ n.toNat) :
    shift f x (.val n) = .poison := by
  cases x <;> simp only [shift]
  exact ite_eq_right (Nat.not_lt.mpr h)

theorem shift_small (f : BitVec w → Nat → BitVec w) (x : BitVec w) {n : BitVec v} (h : n.toNat < w) :
    shift f (.val x) (.val n) = .val (f x n.toNat) := by
  simp only [shift, h, ite_true]

section
variable (e : Env) {a : Expr w} {b : Expr v} {x : BitVec w} {n : BitVec v}

/-- No flag makes a large amount defined. -/
theorem flagged_large (hb : b.eval e = .val n) (h : w ≤ n.toNat) :
    (shlNUW a b).eval e = .poison ∧ (shlNSW a b).eval e = .poison ∧ (shlBoth a b).eval e = .poison ∧
    (lshrExact a b).eval e = .poison ∧ (ashrExact a b).eval e = .poison := by
  have p : ∀ f : BitVec w → Nat → BitVec w, shift f (a.eval e) (.val n) = .poison :=
    fun f => shift_large f _ h
  have c : ∀ y : Value w, compareVal .eq y .poison = .poison := fun y => by cases y <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [shlNUW, shlNSW, shlBoth, lshrExact, ashrExact, keepsNUW, keepsNSW, keepsLow, Expr.eval, hb, p,
      shift_poison_value, c, requireBit, choose]

/-- A shift is never undefined behavior, with or without a flag. -/
theorem shift_is_no_trap :
    (Expr.shl a b).traps e = false ∧ (Expr.lshr a b).traps e = false ∧ (Expr.ashr a b).traps e = false ∧
    (shlBoth a b).traps e = false ∧ (lshrExact a b).traps e = false ∧ (ashrExact a b).traps e = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (ha : a.eval e = .val x) (hb : b.eval e = .val n) (h : n.toNat < w)
include ha hb h

/-! ## The values -/

/-- `G_SHL` multiplies by `2 ^ n` modulo `2 ^ w`. -/
theorem shl_value : ∃ r, (Expr.shl a b).eval e = .val r ∧ r.toNat = x.toNat * 2 ^ n.toNat % 2 ^ w :=
  ⟨x <<< n.toNat, by simp only [Expr.eval, ha, hb, shift_small _ _ h],
    by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]⟩

/-- `G_LSHR` divides the unsigned value by `2 ^ n`. The new high bits are zero. -/
theorem lshr_value : ∃ r, (Expr.lshr a b).eval e = .val r ∧ r.toNat = x.toNat / 2 ^ n.toNat :=
  ⟨x >>> n.toNat, by simp only [Expr.eval, ha, hb, shift_small _ _ h],
    by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]⟩

/-- `G_ASHR` divides the signed value by `2 ^ n` and rounds down. The new high bits are the sign. -/
theorem ashr_value : ∃ r, (Expr.ashr a b).eval e = .val r ∧ r.toInt = x.toInt / 2 ^ n.toNat := by
  refine ⟨x.sshiftRight n.toNat, by simp only [Expr.eval, ha, hb, shift_small _ _ h], ?_⟩
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  norm_cast

/-! ## The conditions -/

/-- `nuw G_SHL`: no bit that is set is lost. -/
theorem shl_nuw_iff : Means e (keepsNUW a b) (x.toNat * 2 ^ n.toNat < 2 ^ w) := by
  refine means_of_bool (b := x == (x <<< n.toNat) >>> n.toNat) ?_ ?_
  · simp only [keepsNUW, Expr.eval, ha, hb, shift_small _ _ h, compareVal]
  · rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    constructor
    · intro q
      have le := Nat.div_mul_le_self (x.toNat * 2 ^ n.toNat % 2 ^ w) (2 ^ n.toNat)
      rw [← q] at le
      exact Nat.lt_of_le_of_lt le (Nat.mod_lt _ (Nat.two_pow_pos w))
    · intro q
      rw [Nat.mod_eq_of_lt q, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- `nsw G_SHL`: the signed product fits. Then each lost bit equals the sign bit of the result. -/
theorem shl_nsw_iff : Means e (keepsNSW a b) (Signed w (x.toInt * 2 ^ n.toNat)) := by
  refine means_of_bool (b := x == (x <<< n.toNat).sshiftRight n.toNat) ?_ ?_
  · simp only [keepsNSW, Expr.eval, ha, hb, shift_small _ _ h, compareVal]
  · rw [beq_iff_eq, ← BitVec.toInt_inj, BitVec.toInt_sshiftRight, shiftRight_int]
    obtain ⟨k, hk⟩ := toInt_shl x n.toNat
    have lo := BitVec.le_toInt (x <<< n.toNat)
    have hi := BitVec.toInt_lt (x := x <<< n.toNat)
    have pos := two_pow_pos n.toNat
    have small := two_pow_le (show n.toNat ≤ w - 1 by omega)
    have top := two_pow_top (show 0 < w by omega)
    constructor
    · intro q
      have below := Int.ediv_mul_le (x <<< n.toNat).toInt (Int.ne_of_gt pos)
      have above := Int.lt_ediv_add_one_mul_self (x <<< n.toNat).toInt pos
      rw [← q] at below above
      rw [Int.add_mul, Int.one_mul] at above
      have z : (2 : Int) ^ w * k = 0 := by
        have m : (2 : Int) ^ w * k % 2 ^ w = 0 := Int.mul_emod_right _ _
        rwa [Int.emod_eq_of_lt (by omega) (by omega)] at m
      constructor <;> omega
    · intro q
      rw [toInt_shl_of_signed (show 0 < w by omega) q, Int.mul_ediv_cancel _ (Int.ne_of_gt pos)]

/-- `exact G_LSHR`: each lost bit is zero. -/
theorem lshr_exact_iff : Means e (keepsLow (.lshr a b) a b) (2 ^ n.toNat ∣ x.toNat) := by
  refine means_of_bool (b := x == (x >>> n.toNat) <<< n.toNat) ?_ ?_
  · simp only [keepsLow, Expr.eval, ha, hb, shift_small _ _ h, compareVal]
  · rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self x.toNat (2 ^ n.toNat)) x.isLt)]
    exact ⟨fun q => ⟨x.toNat / 2 ^ n.toNat, by rw [Nat.mul_comm]; exact q⟩, fun q => (Nat.div_mul_cancel q).symm⟩

/-- `exact G_ASHR`: each lost bit is zero. The sign does not matter. -/
theorem ashr_exact_iff : Means e (keepsLow (.ashr a b) a b) ((2 : Int) ^ n.toNat ∣ x.toInt) := by
  refine means_of_bool (b := x == (x.sshiftRight n.toNat) <<< n.toNat) ?_ ?_
  · simp only [keepsLow, Expr.eval, ha, hb, shift_small _ _ h, compareVal]
  · have pos := two_pow_pos n.toNat
    have fits : Signed w ((x.sshiftRight n.toNat).toInt * 2 ^ n.toNat) := by
      rw [BitVec.toInt_sshiftRight, shiftRight_int]
      have le := Int.ediv_mul_le x.toInt (Int.ne_of_gt pos)
      have lo := BitVec.le_toInt x
      have hi := BitVec.toInt_lt (x := x)
      have split : (2 : Int) ^ (w - 1) = 2 ^ (w - 1 - n.toNat) * 2 ^ n.toNat := by
        rw [← Int.pow_add]
        congr 1
        omega
      have q : -2 ^ (w - 1 - n.toNat) ≤ x.toInt / 2 ^ n.toNat :=
        Int.le_ediv_of_mul_le pos (by rw [Int.neg_mul, ← split]; exact lo)
      have := Int.mul_le_mul_of_nonneg_right q (Int.le_of_lt pos)
      rw [Int.neg_mul, ← split] at this
      constructor <;> omega
    rw [beq_iff_eq, ← BitVec.toInt_inj, toInt_shl_of_signed (show 0 < w by omega) fits, BitVec.toInt_sshiftRight,
      shiftRight_int]
    exact ⟨fun q => ⟨x.toInt / 2 ^ n.toNat, by rw [Int.mul_comm]; exact q⟩, fun q => (Int.ediv_mul_cancel q).symm⟩

end

/-! ## Limits and whole programs -/

def at2 {w v : Nat} (x : BitVec w) (n : BitVec v) : Env :=
  Regs.env (Regs.set (Regs.set (fun _ _ => .poison) w 0 (.val x)) v 1 (.val n))
def run2 {w v : Nat} (f : Expr w → Expr v → Expr w) (x : BitVec w) (n : BitVec v) : Option Nat :=
  match (f (.input 0) (.input 1)).eval (at2 x n) with
  | .val z => some z.toNat
  | .poison => none

/-- B09: the amounts 0, w-1, w and w+1, here with an amount of 64 bits. -/
theorem amounts :
    [0#64, 31#64, 32#64, 33#64, 0x100000000#64].map (run2 .shl 0x80000001#32) =
      [some 0x80000001, some 0x80000000, none, none, none] ∧
    [0#64, 31#64, 32#64, 33#64, 0x100000000#64].map (run2 .lshr 0x80000001#32) =
      [some 0x80000001, some 1, none, none, none] ∧
    [0#64, 31#64, 32#64, 33#64, 0x100000000#64].map (run2 .ashr 0x80000001#32) =
      [some 0x80000001, some 0xffffffff, none, none, none] := by decide +kernel

/-- B10: only a negative operand separates the right shifts. -/
theorem signs :
    run2 .ashr 0xfffffff0#32 4#32 = some 0xffffffff ∧ run2 .lshr 0xfffffff0#32 4#32 = some 0x0fffffff ∧
    run2 .ashr 0x7ffffff0#32 4#32 = run2 .lshr 0x7ffffff0#32 4#32 := by decide +kernel

/-- B11: a lost bit gives poison. The two flags of the left shift have different limits. -/
theorem conditions :
    run2 lshrExact 24#32 3#32 = some 3 ∧ run2 lshrExact 28#32 3#32 = none ∧
    run2 ashrExact 0xfffffff8#32 3#32 = some 0xffffffff ∧ run2 ashrExact 0xfffffffc#32 3#32 = none ∧
    run2 shlNUW 0x40000000#32 1#32 = some 0x80000000 ∧ run2 shlNSW 0x40000000#32 1#32 = none ∧
    run2 shlNUW 0xffffffff#32 31#32 = none ∧ run2 shlNSW 0xffffffff#32 31#32 = some 0x80000000 ∧
    run2 shlBoth 0x3fffffff#32 1#32 = some 0x7ffffffe ∧ run2 shlBoth 0xffffffff#32 1#32 = none := by decide +kernel

def inputs : List Inst := [⟨32, 0, .input firstLocation⟩, ⟨32, 1, .input (firstLocation + 1)⟩]
def program (e : Expr 32) : Program := ⟨[⟨inputs ++ [⟨32, 2, e⟩], .ret "ret" [(32, 2)]⟩], rfl⟩
def entry (x y : Nat) : Regs := entryRegs [(32, firstLocation, x), (32, firstLocation + 1, y)]
def x : Expr 32 := .input 0
def y : Expr 32 := .input 1

/-- B12: a new flag, on whole programs. -/
theorem introduce_nuw : ¬ (program (.shl x y)).Refines (program (shlNUW x y)) :=
  Program.not_refines_of_refutes (z := entry 0xffffffff 1) (eo := .stop 1) (en := .stop 1) (by decide +kernel)
theorem introduce_nsw : ¬ (program (.shl x y)).Refines (program (shlNSW x y)) :=
  Program.not_refines_of_refutes (z := entry 0x40000000 1) (eo := .stop 1) (en := .stop 1) (by decide +kernel)
theorem introduce_exact : ¬ (program (.lshr x y)).Refines (program (lshrExact x y)) :=
  Program.not_refines_of_refutes (z := entry 1 1) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-- B14: a shift that uses only the low bits of the amount is another operation. -/
theorem masked_amount_is_stronger :
    ¬ (program (.shl x (.bin .and y (.lit 31)))).Refines (program (.shl x y)) :=
  Program.not_refines_of_refutes (z := entry 1 32) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

end RegionShifts

#print axioms RegionShifts.shift_large
#print axioms RegionShifts.flagged_large
#print axioms RegionShifts.shift_is_no_trap
#print axioms RegionShifts.shl_value
#print axioms RegionShifts.lshr_value
#print axioms RegionShifts.ashr_value
#print axioms RegionShifts.shl_nuw_iff
#print axioms RegionShifts.shl_nsw_iff
#print axioms RegionShifts.lshr_exact_iff
#print axioms RegionShifts.ashr_exact_iff
#print axioms RegionShifts.amounts
#print axioms RegionShifts.introduce_nuw
#print axioms RegionShifts.introduce_nsw
#print axioms RegionShifts.introduce_exact
#print axioms RegionShifts.masked_amount_is_stronger
#print axioms GMIR.sat_high
#print axioms GMIR.sat_or_high
