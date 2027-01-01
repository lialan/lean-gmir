import GMIR.DivisionWide

/-!
The AMDGPU lowering of an integer division of 64 bits with words of 32 bits (`legalizeUnsignedDIV_REM64Impl` in
AMDGPULegalizerInfo.cpp): the products, the carries, the two Newton steps and the two corrections.
-/

namespace GMIR
namespace DivisionEstimate
open FloatingFold FPBits

/-! ## The words of a value of 64 bits -/

def low (x : BitVec 64) : BitVec 32 := x.setWidth 32
def up (x : BitVec 64) : BitVec 32 := (x >>> 32).setWidth 32

theorem low_nat (x : BitVec 64) : (low x).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth ..
theorem up_nat (x : BitVec 64) : (up x).toNat = x.toNat / 2 ^ 32 := by
  have := x.isLt
  rw [up, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem words_nat (x : BitVec 64) : x.toNat = (up x).toNat * 2 ^ 32 + (low x).toNat := by rw [low_nat, up_nat]; omega

theorem join (x : BitVec 64) : (low x).setWidth 64 ||| (up x).setWidth 64 <<< 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [low, up]
  grind

theorem low_add (a b : BitVec 64) : low a + low b = low (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, low_nat, low_nat, low_nat, BitVec.toNat_add]
  omega

theorem low_sub (a b : BitVec 64) : low a - low b = low (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_sub, low_nat, low_nat, low_nat, BitVec.toNat_sub]
  omega

theorem low_mul (a b : BitVec 64) : low a * low b = low (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, low_nat, low_nat, low_nat, BitVec.toNat_mul, ← Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]

private theorem bit_nat (p : Bool) : ((BitVec.ofBool p).setWidth 32).toNat = if p then 1 else 0 := by cases p <;> rfl

theorem up_add (a b : BitVec 64) : up a + up b + (BitVec.ofBool (BitVec.uaddOverflow (low a) (low b))).setWidth 32 = up (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, bit_nat, up_nat, up_nat, up_nat, BitVec.toNat_add, BitVec.uaddOverflow, low_nat, low_nat]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem up_sub (a b : BitVec 64) : up a - up b - (BitVec.ofBool (BitVec.usubOverflow (low a) (low b))).setWidth 32 = up (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, bit_nat, up_nat, up_nat, up_nat, BitVec.toNat_sub, BitVec.usubOverflow, low_nat, low_nat]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem up_sub_sub (a b c : BitVec 64) :
    up a - up b - up c - (BitVec.ofBool (BitVec.usubOverflow (low a) (low b))).setWidth 32 = up (a - b) - up c := by
  rw [← up_sub]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

theorem up_mul (a b : BitVec 64) : high (low a) (low b) + low a * up b + up a * low b = up (a * b) := by
  apply BitVec.eq_of_toNat_eq
  have wa := words_nat a
  have wb := words_nat b
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, high_nat, up_nat (a * b), BitVec.toNat_mul, wa, wb]
  generalize (low a).toNat = al
  generalize (up a).toNat = ah
  generalize (low b).toNat = bl
  generalize (up b).toNat = bh
  have e : (ah * 2 ^ 32 + al) * (bh * 2 ^ 32 + bl) = al * bl + (al * bh + ah * bl) * 2 ^ 32 + ah * bh * 2 ^ 64 := by
    simp only [Nat.add_mul, Nat.mul_add, show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by decide]
    ac_rfl
  rw [e]
  generalize al * bl = p
  generalize al * bh = q
  generalize ah * bl = r
  generalize ah * bh = s
  omega

/-- The high half of a product of 64 bits. -/
def high64 (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

theorem high64_nat (a b : BitVec 64) : (high64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  rw [high64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a.isLt b.isLt)

/-- The carries in the lowering of G_UMULH. -/
abbrev carry1 (a b : BitVec 64) : BitVec 32 :=
  (BitVec.ofBool (BitVec.uaddOverflow (high (low a) (low b)) (low a * up b))).setWidth 32 +
    (BitVec.ofBool (BitVec.uaddOverflow (high (low a) (low b) + low a * up b) (up a * low b))).setWidth 32
abbrev middle (a b : BitVec 64) : BitVec 32 := high (up a) (low b) + high (low a) (up b) + up a * up b
abbrev carry2 (a b : BitVec 64) : BitVec 32 :=
  (BitVec.ofBool (BitVec.uaddOverflow (high (up a) (low b)) (high (low a) (up b)))).setWidth 32 +
    (BitVec.ofBool (BitVec.uaddOverflow (high (up a) (low b) + high (low a) (up b)) (up a * up b))).setWidth 32

theorem high64_parts (a b : BitVec 64) : middle a b + carry1 a b = low (high64 a b) ∧
    high (up a) (up b) + (carry2 a b + (BitVec.ofBool (BitVec.uaddOverflow (middle a b) (carry1 a b))).setWidth 32) = up (high64 a b) := by
  have wa := words_nat a
  have wb := words_nat b
  have la := (low a).isLt
  have lb := (low b).isLt
  have ha := (up a).isLt
  have hb := (up b).isLt
  have bound : ∀ x y : BitVec 32, x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := fun x y =>
    Nat.mul_le_mul (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt)
  have b1 := bound (low a) (low b)
  have b2 := bound (low a) (up b)
  have b3 := bound (up a) (low b)
  have b4 := bound (up a) (up b)
  have e : a.toNat * b.toNat = (low a).toNat * (low b).toNat + ((low a).toNat * (up b).toNat + (up a).toNat * (low b).toNat) * 2 ^ 32 +
      (up a).toNat * (up b).toNat * 2 ^ 64 := by
    rw [wa, wb]
    simp only [Nat.add_mul, Nat.mul_add, show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by decide]
    ac_rfl
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩ <;>
  · simp only [BitVec.toNat_add, bit_nat, low_nat (high64 a b), up_nat (high64 a b), high64_nat, e, high_nat, BitVec.toNat_mul, BitVec.uaddOverflow, decide_eq_true_eq]
    clear e wa wb la lb ha hb bound
    generalize (low a).toNat * (low b).toNat = p at *
    generalize (low a).toNat * (up b).toNat = q at *
    generalize (up a).toNat * (low b).toNat = r at *
    generalize (up a).toNat * (up b).toNat = s at *
    have ep := Nat.div_add_mod p (2 ^ 32)
    have eq := Nat.div_add_mod q (2 ^ 32)
    have er := Nat.div_add_mod r (2 ^ 32)
    have es := Nat.div_add_mod s (2 ^ 32)
    have mp := Nat.mod_lt p (Nat.two_pow_pos 32)
    have mq := Nat.mod_lt q (Nat.two_pow_pos 32)
    have mr := Nat.mod_lt r (Nat.two_pow_pos 32)
    have ms := Nat.mod_lt s (Nat.two_pow_pos 32)
    generalize p / 2 ^ 32 = p1 at *
    generalize p % 2 ^ 32 = p0 at *
    generalize q / 2 ^ 32 = q1 at *
    generalize q % 2 ^ 32 = q0 at *
    generalize r / 2 ^ 32 = r1 at *
    generalize r % 2 ^ 32 = r0 at *
    generalize s / 2 ^ 32 = s1 at *
    generalize s % 2 ^ 32 = s0 at *
    subst ep eq er es
    have t : (2 ^ 32 * p1 + p0 + (2 ^ 32 * q1 + q0 + (2 ^ 32 * r1 + r0)) * 2 ^ 32 + (2 ^ 32 * s1 + s0) * 2 ^ 64) / 2 ^ 64 =
        (p1 + q0 + r0) / 2 ^ 32 + q1 + r1 + s0 + s1 * 2 ^ 32 := by omega
    rw [t]
    clear t
    (repeat' split) <;> omega

/-- The corrections in the lowering of 64 bits. -/
theorem corrected_nested {w : Nat} {x y q : BitVec w} (pos : y ≠ 0) (lo : q.toNat * y.toNat ≤ x.toNat)
    (hi : x.toNat < q.toNat * y.toNat + 3 * y.toNat) :
    (if y ≤ x - y * q then if y ≤ x - y * q - y then q + 1#w + 1#w else q + 1#w else q) = x / y ∧
      (if y ≤ x - y * q then if y ≤ x - y * q - y then x - y * q - y - y else x - y * q - y else x - y * q) = x % y := by
  have h := corrected pos lo hi
  rw [BitVec.mul_comm y q]
  constructor
  · rw [← h.1]
    split <;> rfl
  · rw [← h.2]
    split <;> rfl

theorem newton64 {y z : BitVec 64} {e : Nat} (b : z.toNat * y.toNat + e = 2 ^ 64) (pos : 0 < y.toNat) :
    (z + high64 z ((0#64 - y) * z)).toNat = z.toNat + z.toNat * e / 2 ^ 64 := by
  have step := newton (B := 2 ^ 64) b z.isLt pos
  have p : z.toNat * ((0#64 - y) * z).toNat / 2 ^ 64 = z.toNat * e / 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos z.toNat with z0 | z1
    · rw [z0, Nat.zero_mul, Nat.zero_mul]
    · congr 2
      rw [BitVec.toNat_mul, BitVec.toNat_sub]
      have yl := y.isLt
      have c : (2 ^ 64 - y.toNat) * z.toNat = e + 2 ^ 64 * (z.toNat - 1) := by
        rw [Nat.sub_mul, Nat.mul_comm y.toNat, show 2 ^ 64 * z.toNat = 2 ^ 64 + 2 ^ 64 * (z.toNat - 1) by omega]
        omega
      have small := Nat.mul_pos z1 pos
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_mul_mod, c, Nat.add_mul_mod_self_left]
      omega
  rw [BitVec.toNat_add, high64_nat, p, Nat.mod_eq_of_lt step.2.1]

/-- The estimate of the quotient after two Newton steps. -/
abbrev first64 (x y z : BitVec 64) : BitVec 64 :=
  high64 x (z + high64 z ((0#64 - y) * z) + high64 (z + high64 z ((0#64 - y) * z)) ((0#64 - y) * (z + high64 z ((0#64 - y) * z))))

theorem first64_bounds {x y z : BitVec 64} (pos : y ≠ 0) (upper : z.toNat * y.toNat ≤ 2 ^ 64)
    (down : 2 ^ 64 ≤ z.toNat * y.toNat + y.toNat + 9 * 2 ^ 41) :
    (first64 x y z).toNat * y.toNat ≤ x.toNat ∧ x.toNat < (first64 x y z).toNat * y.toNat + 3 * y.toNat := by
  have y1 : 0 < y.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)
  obtain ⟨e0, h0⟩ := Nat.exists_eq_add_of_le upper
  have s0 := newton64 h0.symm y1
  have t0 := newton (B := 2 ^ 64) h0.symm z.isLt y1
  rw [← s0] at t0
  generalize hv : z + high64 z ((0#64 - y) * z) = v at *
  obtain ⟨e1, h1⟩ := Nat.exists_eq_add_of_le t0.1
  have s1 := newton64 h1.symm y1
  have near : e0 ≤ y.toNat + 9 * 2 ^ 41 := by omega
  have two := newton_twice h0.symm z.isLt y1 y.isLt near s0 h1.symm
  rw [← s1] at two
  have est := estimate (x := x.toNat) (Nat.two_pow_pos 64) x.isLt y1 two.1 (.inl two.2.2)
  rw [first64, hv, high64_nat]
  exact est

/-- The integer part of the scaled reciprocal. -/
def approx64 (env : FPEnv) (n1 n2 n3 n4 : Nat) (y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (size (scaled64 env n1 n2 n3 n4 (up y) (low y)) / 2 ^ 149)

theorem approx64_facts (env : FPEnv) (n1 n2 n3 n4 : Nat) {y : BitVec 64} (pos : y ≠ 0) :
    ∃ M, Num (scaled64 env n1 n2 n3 n4 (up y) (low y)) M ∧ M < 2 ^ 213 ∧ 2 ^ 147 ≤ M ∧ (approx64 env n1 n2 n3 n4 y).toNat = M / 2 ^ 149 ∧
      M / 2 ^ 149 * y.toNat ≤ 2 ^ 64 ∧ 2 ^ 64 ≤ M / 2 ^ 149 * y.toNat + y.toNat + 9 * 2 ^ 41 := by
  have y1 : 0 < y.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)
  rw [words_nat y] at y1
  obtain ⟨M, hM, lt, ge, b1, b2⟩ := scaled64_number env n1 n2 n3 n4 y1
  rw [← words_nat y] at b1 b2
  refine ⟨M, hM, lt, ge, ?_, b1, b2⟩
  rw [approx64, hM.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← Nat.pow_add]; exact lt)

theorem approx64_first {env : FPEnv} {n1 n2 n3 n4 : Nat} {x y : BitVec 64} (pos : y ≠ 0) :
    (first64 x y (approx64 env n1 n2 n3 n4 y)).toNat * y.toNat ≤ x.toNat ∧
      x.toNat < (first64 x y (approx64 env n1 n2 n3 n4 y)).toNat * y.toNat + 3 * y.toNat := by
  obtain ⟨M, _, _, _, e, b1, b2⟩ := approx64_facts env n1 n2 n3 n4 pos
  rw [← e] at b1 b2
  exact first64_bounds pos b1 b2

theorem quotient64 {env : FPEnv} {n1 n2 n3 n4 : Nat} {x y : BitVec 64} (pos : y ≠ 0) :
    (if y ≤ x - y * first64 x y (approx64 env n1 n2 n3 n4 y) then
        if y ≤ x - y * first64 x y (approx64 env n1 n2 n3 n4 y) - y then first64 x y (approx64 env n1 n2 n3 n4 y) + 1#64 + 1#64
          else first64 x y (approx64 env n1 n2 n3 n4 y) + 1#64
      else first64 x y (approx64 env n1 n2 n3 n4 y)) = x / y :=
  (corrected_nested pos (approx64_first pos).1 (approx64_first pos).2).1

theorem remainder64 {env : FPEnv} {n1 n2 n3 n4 : Nat} {x y : BitVec 64} (pos : y ≠ 0) :
    (if y ≤ x - y * first64 x y (approx64 env n1 n2 n3 n4 y) then
        if y ≤ x - y * first64 x y (approx64 env n1 n2 n3 n4 y) - y then x - y * first64 x y (approx64 env n1 n2 n3 n4 y) - y - y
          else x - y * first64 x y (approx64 env n1 n2 n3 n4 y) - y
      else x - y * first64 x y (approx64 env n1 n2 n3 n4 y)) = x % y :=
  (corrected_nested pos (approx64_first pos).1 (approx64_first pos).2).2

theorem up_site {env : FPEnv} {n1 n2 n3 n4 n5 n6 : Nat} {y : BitVec 64} (pos : y ≠ 0) :
    truncateFP (w := 32) false (upper64 env n5 n6 (scaled64 env n1 n2 n3 n4 (up y) (low y))) = .val (up (approx64 env n1 n2 n3 n4 y)) := by
  obtain ⟨M, hM, lt, ge, e, _⟩ := approx64_facts env n1 n2 n3 n4 pos
  have w := words64 env n5 n6 0 0 hM lt ge
  rw [w.2.2.1]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.1, up_nat, e, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_comm]

theorem low_site {env : FPEnv} {n1 n2 n3 n4 n5 n6 n7 n8 : Nat} {y : BitVec 64} (pos : y ≠ 0) :
    truncateFP (w := 32) false (lower64 env n7 n8 (scaled64 env n1 n2 n3 n4 (up y) (low y)) (upper64 env n5 n6 (scaled64 env n1 n2 n3 n4 (up y) (low y)))) =
      .val (low (approx64 env n1 n2 n3 n4 y)) := by
  obtain ⟨M, hM, lt, ge, e, _⟩ := approx64_facts env n1 n2 n3 n4 pos
  have w := words64 env n5 n6 n7 n8 hM lt ge
  rw [w.2.2.2]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.2.1, low_nat, e]
  have s := split_estimate M
  have b := w.2.1
  generalize M % 2 ^ (32 + 149) / 2 ^ 149 = r at *
  omega

/-! ## The values of the instructions of 64 bits -/

theorem low_eq (x : BitVec 64) : x.setWidth 32 = low x := rfl
theorem low_shift (x : BitVec 64) : low (x >>> 32) = up x := rfl

theorem wrapped_uadd {w : Nat} (a b : BitVec w) : (Overflow.uadd.eval (.val a) (.val b)).1 = .val (a + b) := rfl
theorem overflow_uadd {w : Nat} (a b : BitVec w) : (Overflow.uadd.eval (.val a) (.val b)).2 = .val (BitVec.ofBool (BitVec.uaddOverflow a b)) := by
  simp only [Overflow.eval, uaddo, BitVec.uaddOverflow]
  try rfl
theorem wrapped_usub {w : Nat} (a b : BitVec w) : (Overflow.usub.eval (.val a) (.val b)).1 = .val (a - b) := rfl
theorem overflow_usub {w : Nat} (a b : BitVec w) : (Overflow.usub.eval (.val a) (.val b)).2 = .val (BitVec.ofBool (BitVec.usubOverflow a b)) := rfl

theorem carry_uadd {w : Nat} (a b : BitVec w) (c : BitVec 1) : (Carry.uadd.eval (.val a) (.val b) (.val c)).1 = .val (a + b + c.setWidth w) := by
  simp only [Carry.eval]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_eq_toNat_bmod a, BitVec.toInt_eq_toNat_bmod b, BitVec.toInt_setWidth]
  simp [Int.add_assoc]
theorem carry_usub {w : Nat} (a b : BitVec w) (c : BitVec 1) : (Carry.usub.eval (.val a) (.val b) (.val c)).1 = .val (a - b - c.setWidth w) := by
  simp only [Carry.eval]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sub, BitVec.toInt_sub, BitVec.toInt_eq_toNat_bmod a, BitVec.toInt_eq_toNat_bmod b, BitVec.toInt_setWidth]
  simp [Int.sub_sub]

theorem compare_uge {v : Nat} (a b : BitVec v) : compareVal .uge (.val a) (.val b) = .val (BitVec.ofBool (decide (b ≤ a))) := rfl
theorem compare_eq {v : Nat} (a b : BitVec v) : compareVal .eq (.val a) (.val b) = .val (BitVec.ofBool (decide (a = b))) := rfl
theorem compare_ne {v : Nat} (a b : BitVec v) : compareVal .ne (.val a) (.val b) = .val (BitVec.ofBool (decide (¬ a = b))) := by
  rw [compareVal]
  congr 2
theorem choose_bit {w : Nat} (p : Prop) [Decidable p] (c d : BitVec w) :
    choose (.val (BitVec.ofBool (decide p))) (.val c) (.val d) = .val (if p then c else d) := by
  by_cases h : p <;> simp [choose, h]

theorem compare_words (a b : BitVec 64) :
    (¬ (if up a = up b then (BitVec.ofBool (decide (low b ≤ low a))).signExtend 32 else (BitVec.ofBool (decide (up b ≤ up a))).signExtend 32) = 0#32) =
      (b ≤ a) := by
  have wa := words_nat a
  have wb := words_nat b
  have la := (low a).isLt
  have lb := (low b).isLt
  have bit : ∀ p : Prop, [Decidable p] → ((BitVec.ofBool (decide p)).signExtend 32 = 0#32 ↔ ¬ p) := by
    intro p _
    by_cases h : p <;> simp [h]
  apply propext
  by_cases h : up a = up b
  · rw [ite_eq_left h, bit, Classical.not_not, BitVec.le_def, BitVec.le_def, wa, wb, h]
    omega
  · rw [ite_eq_right h, bit, Classical.not_not, BitVec.le_def, BitVec.le_def, wa, wb]
    have : (up a).toNat ≠ (up b).toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    omega

theorem low_high64 (a b : BitVec 64) : middle a b + carry1 a b = low (high64 a b) := (high64_parts a b).1
theorem up_high64 (a b : BitVec 64) :
    high (up a) (up b) + (carry2 a b + (BitVec.ofBool (BitVec.uaddOverflow (middle a b) (carry1 a b))).setWidth 32) = up (high64 a b) :=
  (high64_parts a b).2

theorem up_words {env : FPEnv} {n1 n2 n3 n4 n5 n6 : Nat} {y : BitVec 64} (pos : y ≠ 0) :
    let a := siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) n4 (siteValue 32 Reciprocal.run n3
      (siteValue₂ 32 (arithRun env .add ⟨"f32", 32, 23⟩) n2 (siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) n1 (convert (w := 32) false (.val (up y)))
        (.val 0x4f800000#32)) (convert (w := 32) false (.val (low y))))) (.val 0x5f7ffffc#32)
    let b := siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) n5 a (.val 0x2f800000#32)
    truncateFP (w := 32) false (siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .trunc ⟨"f32", 32, 23⟩)) n6 b b b) =
      .val (up (approx64 env n1 n2 n3 n4 y)) := up_site pos

theorem low_words {env : FPEnv} {n1 n2 n3 n4 n5 n6 n7 n8 : Nat} {y : BitVec 64} (pos : y ≠ 0) :
    let a := siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) n4 (siteValue 32 Reciprocal.run n3
      (siteValue₂ 32 (arithRun env .add ⟨"f32", 32, 23⟩) n2 (siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) n1 (convert (w := 32) false (.val (up y)))
        (.val 0x4f800000#32)) (convert (w := 32) false (.val (low y))))) (.val 0x5f7ffffc#32)
    let b := siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) n5 a (.val 0x2f800000#32)
    let t := siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .trunc ⟨"f32", 32, 23⟩)) n6 b b b
    truncateFP (w := 32) false (siteValue₂ 32 (arithRun env .add ⟨"f32", 32, 23⟩) n8
        (siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) n7 t (.val 0xcf800000#32)) a) =
      .val (low (approx64 env n1 n2 n3 n4 y)) := low_site pos

/-! ## The products of `G_AMDGPU_MAD_U64_U32` -/

theorem low_product (a b : BitVec 32) : low (a.setWidth 64 * b.setWidth 64) = a * b := by
  apply BitVec.eq_of_toNat_eq
  rw [low_nat, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide)]
  omega

theorem up_product (a b : BitVec 32) : up (a.setWidth 64 * b.setWidth 64) = high a b := by
  have la := a.isLt
  have lb := b.isLt
  have lt := Nat.mul_lt_mul'' la lb
  apply BitVec.eq_of_toNat_eq
  rw [up_nat, high_nat, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide), Nat.mod_eq_of_lt lt]

theorem low_mad (a b : BitVec 32) (c : BitVec 64) : low (a.setWidth 64 * b.setWidth 64 + c) = a * b + low c := by
  rw [← low_add, low_product]

/-- The value of an extension with arbitrary high bits. -/
def filled (x : BitVec 32) (k : BitVec 64) : BitVec 64 := x.setWidth 64 ||| (k &&& ~~~((BitVec.allOnes 32).setWidth 64))

theorem anyext_val (x : BitVec 32) (k : BitVec 64) : anyext (.val x) k = .val (filled x k) := rfl

theorem low_filled (x : BitVec 32) (k : BitVec 64) : low (filled x k) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [low, filled, hi]

theorem up_mad (a b : BitVec 64) : up a * low b + (low a * up b + high (low a) (low b)) = up (a * b) := by
  rw [← up_mul, BitVec.add_comm (up a * low b), BitVec.add_comm (low a * up b)]

/-- The high word of a product with two extended additions. -/
theorem up_mad_low (a b : BitVec 64) (k : BitVec 64) :
    low ((up a).setWidth 64 * (low b).setWidth 64 + ((low a).setWidth 64 * (up b).setWidth 64 + filled (high (low a) (low b)) k)) = up (a * b) := by
  rw [low_mad, low_mad, low_filled, up_mad]

theorem extend_word (x : BitVec 32) : resizeVal (w := 64) false (.val x) = .val (x.setWidth 64) := rfl

/-- Computes the values of the instructions. The facts say that each divisor is not zero. -/
macro "division_words" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := first | assumption | decide) only [Op.eval, band, bxor, bor, sub, add, strict_val, shift_val, BitVec.reduceToNat, Nat.reduceMul, resizeVal,
    Bool.false_eq_true, ite_true, ite_false, BitVec.ofNat_eq_ofNat, shift_mask64, mask_mag, mask_xor, mask_sign,
    mergeStep_val, extractBits_val, BitVec.ushiftRight_zero, BitVec.sub_zero, low_eq, low_shift,
    wrapped_uadd, overflow_uadd, wrapped_usub, overflow_usub, carry_uadd, carry_usub, compare_uge, compare_eq, compare_ne, choose_bit, compare_words,
    BitVec.add_zero, anyext_val, low_product, up_product, low_mad, low_filled, up_mad,
    join, low_add, low_sub, low_mul, up_add, up_sub, up_sub_sub, up_mul, low_high64, up_high64, up_words, low_words,
    quotient64, remainder64, signed_quotient, signed_remainder, $facts,*])

end DivisionEstimate
end GMIR
