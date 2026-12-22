import GMIR.FPSemantics

/-!
Comparisons, classes and sign operations (Phase 2.9, B1, 29B01 to 29B04).

`FPBits.orderBit`, `FPBits.classBit` and `FPBits.copySign` give the meaning of
G_FCMP, G_IS_FPCLASS and G_FCOPYSIGN. They select a format by its width, so they
are correct for `f16`, `f32` and `f64`. This file has the equations that a proof
about a rewrite uses.

The bits of a predicate are EQ 1, GT 2, LT 4 and UNORDERED 8. A comparison is not
an equality of bits: the two zeros have the relation EQ.
-/

set_option linter.unusedSimpArgs false

namespace GMIR.FPBits
variable {w v : Nat}

/-! ## The relation of two values -/

/-- One of four relations holds. The exchanged operands have the reverse relation. -/
theorem order_cases (x y : BitVec w) :
    (orderBit x y = 1 ∧ orderBit y x = 1 ∧ 2 < classBit x ∧ 2 < classBit y) ∨
    (orderBit x y = 2 ∧ orderBit y x = 4 ∧ 2 < classBit x ∧ 2 < classBit y) ∨
    (orderBit x y = 4 ∧ orderBit y x = 2 ∧ 2 < classBit x ∧ 2 < classBit y) ∨
    (orderBit x y = 8 ∧ orderBit y x = 8 ∧ (classBit x ≤ 2 ∨ classBit y ≤ 2)) := by
  by_cases n : classBit x ≤ 2 ∨ classBit y ≤ 2
  · have m : classBit y ≤ 2 ∨ classBit x ≤ 2 := n.symm
    refine .inr (.inr (.inr ⟨?_, ?_, n⟩)) <;> simp [orderBit, n, m]
  · have n' := n
    rw [not_or] at n'
    have a : ¬ (classBit x ≤ 2) := n'.1
    have b : ¬ (classBit y ≤ 2) := n'.2
    have a' : 2 < classBit x := by omega
    have b' : 2 < classBit y := by omega
    by_cases e : x = y
    · subst e
      exact .inl ⟨by simp [orderBit, a], by simp [orderBit, a], a', b'⟩
    · have e' : ¬ y = x := fun h => e h.symm
      by_cases z : magnitude x = 0 ∧ magnitude y = 0
      · exact .inl ⟨by simp [orderBit, a, b, z.1, z.2], by simp [orderBit, a, b, z.1, z.2], a', b'⟩
      · have z' : ¬ (magnitude y = 0 ∧ magnitude x = 0) := fun h => z h.symm
        have t : x.ult y = !y.ult x := by
          have : x.toNat ≠ y.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
          simp only [BitVec.ult, ← decide_not, decide_eq_decide]
          omega
        cases hx : x.msb <;> cases hy : y.msb <;> cases u : y.ult x <;> rw [u] at t <;>
          simp [orderBit, a, b, e, e', z, z', hx, hy, t, u, a', b']

theorem order_self (x : BitVec w) : orderBit x x = if classBit x ≤ 2 then 8 else 1 := by
  by_cases n : classBit x ≤ 2 <;> simp [orderBit, n]

theorem class_cases (x : BitVec w) : classBit x = 1 ∨ classBit x = 2 ∨ classBit x = 4 ∨ classBit x = 8 ∨
    classBit x = 16 ∨ classBit x = 32 ∨ classBit x = 64 ∨ classBit x = 128 ∨ classBit x = 256 ∨
    classBit x = 512 := by
  unfold classBit
  dsimp only
  repeat' split
  all_goals simp

/-! ## The sign -/

theorem magnitude_neg (h : 0 < w) (x : BitVec w) : magnitude (x ^^^ BitVec.intMin w) = magnitude x := by
  have p : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [magnitude, magnitude, BitVec.toNat_xor, BitVec.toNat_intMin, Nat.mod_eq_of_lt p, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]

theorem msb_neg (h : 0 < w) (x : BitVec w) : (x ^^^ BitVec.intMin w).msb = !x.msb := by
  rw [BitVec.msb_xor, BitVec.msb_intMin]
  simp [h]

theorem low_neg {i : Nat} (h : i + 1 < w) (x : BitVec w) : (x ^^^ BitVec.intMin w).getLsbD i = x.getLsbD i := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_intMin]
  have : ¬ i + 1 = w := by omega
  simp [this]

theorem low_abs {i : Nat} (h : i + 1 < w) (x : BitVec w) :
    (x &&& ~~~(BitVec.intMin w)).getLsbD i = x.getLsbD i := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_intMin]
  have a : ¬ i + 1 = w := by omega
  have b : i < w := by omega
  simp [a, b]

theorem magnitude_abs (h : 0 < w) (x : BitVec w) : magnitude (x &&& ~~~(BitVec.intMin w)) = magnitude x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [magnitude, magnitude, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < w - 1
  · have e := low_abs (i := i) (by omega) x
    simp only [BitVec.getLsbD] at e
    rw [e]
  · simp [hi]

theorem msb_abs (h : 0 < w) (x : BitVec w) : (x &&& ~~~(BitVec.intMin w)).msb = false := by
  rw [BitVec.msb_and, BitVec.msb_not, BitVec.msb_intMin]
  simp [h]

/-- The class after a change of the sign bit. A NaN keeps its class. -/
def negClass (c : Nat) : Nat := if c ≤ 2 then c else 2048 / c
def absClass (c : Nat) : Nat := if c ≤ 2 ∨ 64 ≤ c then c else 2048 / c

private theorem wide (h : supported w = true) : 1 < w ∧
    (if w == 16 then 10 else if w == 32 then 23 else 52) - 1 + 1 < w := by
  simp only [supported, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem class_neg (h : supported w = true) (x : BitVec w) :
    classBit (x ^^^ BitVec.intMin w) = negClass (classBit x) := by
  obtain ⟨p, q⟩ := wide h
  unfold classBit
  dsimp only
  rw [magnitude_neg (by omega), msb_neg (by omega), low_neg q]
  generalize 2 ^ (w - 1) - 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52) = I
  generalize 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52) = F
  generalize x.getLsbD _ = q
  generalize magnitude x = m
  cases x.msb <;> cases q <;>
    simp only [beq_iff_eq, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] <;> repeat' split
  all_goals decide

theorem class_abs (h : supported w = true) (x : BitVec w) :
    classBit (x &&& ~~~(BitVec.intMin w)) = absClass (classBit x) := by
  obtain ⟨p, q⟩ := wide h
  unfold classBit
  dsimp only
  rw [magnitude_abs (by omega), msb_abs (by omega), low_abs q]
  generalize 2 ^ (w - 1) - 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52) = I
  generalize 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52) = F
  generalize x.getLsbD _ = q
  generalize magnitude x = m
  cases x.msb <;> cases q <;>
    simp only [beq_iff_eq, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] <;> repeat' split
  all_goals decide

/-! ## A number with a sign

`key` is the magnitude with the sign as an integer. The order of two values that
are not NaNs is the order of their keys. -/

def key (x : BitVec w) : Int := if x.msb then -(magnitude x : Int) else magnitude x

private theorem parts (h : 0 < w) (x : BitVec w) :
    x.toNat = (if x.msb then 2 ^ (w - 1) else 0) + magnitude x ∧ magnitude x < 2 ^ (w - 1) := by
  have two : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have lt := x.isLt
  have pos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  refine ⟨?_, Nat.mod_lt _ pos⟩
  rw [magnitude, BitVec.msb_eq_decide]
  rw [two] at lt
  generalize 2 ^ (w - 1) = P at *
  by_cases b : P ≤ x.toNat
  · have : x.toNat % P = x.toNat - P := by
      rw [Nat.mod_eq_sub_mod b, Nat.mod_eq_of_lt (by omega)]
    simp only [b, decide_true, ite_true, this]
    omega
  · simp only [b, decide_false, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt (Nat.lt_of_not_le b)]
    omega

/-- 29B02: the meaning of the relation for two values that are not NaNs. -/
theorem order_key (h : 0 < w) (x y : BitVec w) (nx : 2 < classBit x) (ny : 2 < classBit y) :
    orderBit x y = if key x = key y then 1 else if key x < key y then 4 else 2 := by
  obtain ⟨px, lx⟩ := parts h x
  obtain ⟨py, ly⟩ := parts h y
  have a : ¬ classBit x ≤ 2 := by omega
  have b : ¬ classBit y ≤ 2 := by omega
  have e : (x == y) = true ↔ x.toNat = y.toNat := by
    rw [beq_iff_eq]
    exact ⟨congrArg _, BitVec.eq_of_toNat_eq⟩
  have u : x.ult y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]
  have t : x.ult y = false ↔ ¬ x.toNat < y.toNat := by rw [← u, Bool.not_eq_true]
  unfold orderBit key
  cases hx : x.msb <;> cases hy : y.msb <;> rw [hx] at px <;> rw [hy] at py <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at px py <;>
    simp only [a, b, e, u, t, decide_false, Bool.or_self, Bool.false_eq_true, ite_false, ite_true, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true,
      Bool.not_eq_false, Bool.not_eq_true] <;> repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem key_neg (h : 0 < w) (x : BitVec w) : key (x ^^^ BitVec.intMin w) = -key x := by
  rw [key, key, magnitude_neg h, msb_neg h]
  cases x.msb <;> simp

theorem order_neg (h : supported w = true) (x y : BitVec w) :
    orderBit (x ^^^ BitVec.intMin w) (y ^^^ BitVec.intMin w) = orderBit y x := by
  have p : 0 < w := by have := (wide h).1; omega
  have nan : ∀ a : BitVec w, classBit (a ^^^ BitVec.intMin w) ≤ 2 ↔ classBit a ≤ 2 := by
    intro a
    rw [class_neg h]
    rcases class_cases a with c | c | c | c | c | c | c | c | c | c <;> rw [c] <;> decide
  by_cases n : classBit x ≤ 2 ∨ classBit y ≤ 2
  · have m : classBit y ≤ 2 ∨ classBit x ≤ 2 := n.symm
    have k : classBit (x ^^^ BitVec.intMin w) ≤ 2 ∨ classBit (y ^^^ BitVec.intMin w) ≤ 2 := by
      rw [nan, nan]; exact n
    simp [orderBit, m, k]
  · rw [not_or] at n
    have nx : ¬ classBit (x ^^^ BitVec.intMin w) ≤ 2 := fun h => n.1 ((nan x).1 h)
    have ny : ¬ classBit (y ^^^ BitVec.intMin w) ≤ 2 := fun h => n.2 ((nan y).1 h)
    rw [order_key p _ _ (by omega) (by omega), order_key p _ _ (by omega) (by omega), key_neg p, key_neg p]
    repeat' split
    all_goals first | rfl | (exfalso; omega)

/-- The comparison with a zero depends on the class only. -/
def zeroOrder (c : Nat) : Nat := if c ≤ 2 then 8 else if c = 32 ∨ c = 64 then 1 else if c < 32 then 4 else 2

theorem class_key (h : supported w = true) (x : BitVec w) (n : 2 < classBit x) :
    zeroOrder (classBit x) = if key x = 0 then 1 else if key x < 0 then 4 else 2 := by
  have i : 0 < 2 ^ (w - 1) - 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52) := by
    simp only [supported, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl | rfl <;> decide
  revert n
  unfold classBit key
  dsimp only
  generalize 2 ^ (w - 1) - 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52) = I at *
  generalize 2 ^ (if w == 16 then 10 else if w == 32 then 23 else 52) = F at *
  generalize magnitude x = m at *
  cases x.msb <;> simp only [beq_iff_eq, Bool.false_eq_true, ite_false, ite_true] <;> repeat' split
  all_goals intro n
  all_goals first | (exfalso; omega) | rfl

theorem order_zero (h : supported w = true) (x : BitVec w) : orderBit x 0#w = zeroOrder (classBit x) := by
  have p : 0 < w := by have := (wide h).1; omega
  have z : classBit (0#w) = 64 := by
    simp only [supported, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  by_cases n : classBit x ≤ 2
  · simp [orderBit, zeroOrder, n]
  · have k : key (0#w) = 0 := by simp [key, magnitude]
    rw [order_key p _ _ (by omega) (by omega), class_key h x (by omega), k]

/-! ## The sign operand

LegalizerHelper::lowerFCopySign, for equal and for different widths. -/

private theorem sign_part {x z : BitVec w} (b : Bool) (h : ∀ i, i + 1 = w → z.getLsbD i = b) :
    (x &&& ~~~(BitVec.intMin w)) ||| (if b then BitVec.intMin w else 0) =
      (x &&& ~~~(BitVec.intMin w)) ||| (z &&& BitVec.intMin w) := by
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_intMin]
  by_cases e : i + 1 = w
  · rw [h i e]
    cases b <;> simp [BitVec.getLsbD_intMin, e]
  · cases b <;> simp [BitVec.getLsbD_intMin, e]

theorem copy_same (x y : BitVec w) :
    (x &&& ~~~(BitVec.intMin w)) ||| (if y.msb then BitVec.intMin w else 0) =
      (x &&& ~~~(BitVec.intMin w)) ||| (y &&& BitVec.intMin w) := by
  refine sign_part y.msb fun i e => ?_
  rw [BitVec.msb_eq_getLsbD_last]
  congr 1
  omega

theorem copy_narrow (x : BitVec w) (y : BitVec v) (h : v < w) (p : 0 < v) :
    (x &&& ~~~(BitVec.intMin w)) ||| (if y.msb then BitVec.intMin w else 0) =
      (x &&& ~~~(BitVec.intMin w)) ||| ((y.setWidth w <<< (w - v)) &&& BitVec.intMin w) := by
  refine sign_part y.msb fun i e => ?_
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have a : i - (w - v) = v - 1 := by omega
  have b : ¬ i < w - v := by omega
  have c : v - 1 < w := by omega
  have d : i < w := by omega
  simp [a, b, c, d]

theorem copy_wide (x : BitVec w) (y : BitVec v) (h : w < v) :
    (x &&& ~~~(BitVec.intMin w)) ||| (if y.msb then BitVec.intMin w else 0) =
      (x &&& ~~~(BitVec.intMin w)) ||| ((y >>> (v - w)).setWidth w &&& BitVec.intMin w) := by
  refine sign_part y.msb fun i e => ?_
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have a : v - w + i = v - 1 := by omega
  have d : i < w := by omega
  simp [a, d]

/-- `copysign x, x` is `x`. -/
theorem copy_self (x : BitVec w) : (x &&& ~~~(BitVec.intMin w)) ||| (if x.msb then BitVec.intMin w else 0) = x := by
  rw [copy_same]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases (BitVec.intMin w).getLsbD i <;> rfl

end GMIR.FPBits

/-! ## Values

The magnitude of a pattern gives its value in units of the least subnormal. -/

namespace GMIR.FPFormat

/-- `units` from the pattern without its sign bit. -/
def unitsAt (F m : Nat) : Nat := if m / 2 ^ F = 0 then m else (2 ^ F + m % 2 ^ F) * 2 ^ (m / 2 ^ F - 1)

theorem unitsAt_succ (F m : Nat) : unitsAt F m < unitsAt F (m + 1) := by
  have pos : 0 < 2 ^ F := Nat.two_pow_pos F
  have d := Nat.div_add_mod m (2 ^ F)
  have r := Nat.mod_lt m pos
  unfold unitsAt
  generalize 2 ^ F = H at *
  by_cases c : m % H + 1 < H
  · have q : (m + 1) / H = m / H := by
      rw [show m + 1 = H * (m / H) + (m % H + 1) by omega, Nat.mul_add_div pos, Nat.div_eq_of_lt c, Nat.add_zero]
    have t : (m + 1) % H = m % H + 1 := by
      rw [show m + 1 = H * (m / H) + (m % H + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt c]
    rw [q, t]
    split
    · omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have e : m + 1 = H * (m / H + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have q : (m + 1) / H = m / H + 1 := by rw [e, Nat.mul_div_cancel_left _ pos]
    have t : (m + 1) % H = 0 := by rw [e, Nat.mul_mod_right]
    rw [q, t, ite_eq_right (Nat.succ_ne_zero (m / H)), Nat.add_zero, Nat.add_sub_cancel]
    split
    · next z => rw [z, Nat.pow_zero]; rw [z] at d; omega
    · next z =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero z
      rw [hk, Nat.succ_sub_one, Nat.pow_succ]
      have p := Nat.two_pow_pos k
      calc (H + m % H) * 2 ^ k < (H * 2) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) p
        _ = H * (2 ^ k * 2) := by ac_rfl

theorem unitsAt_lt {F m n : Nat} (h : m < n) : unitsAt F m < unitsAt F n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : m = n
    · rw [e]; exact unitsAt_succ F n
    · exact Nat.lt_trans (ih (by omega)) (unitsAt_succ F n)

theorem unitsAt_le {F m n : Nat} (h : m ≤ n) : unitsAt F m ≤ unitsAt F n := by
  by_cases e : m = n
  · rw [e]; exact Nat.le_refl _
  · exact Nat.le_of_lt (unitsAt_lt (by omega))

theorem units_at {f : FPFormat} (h : f.frac ≤ f.width - 1) (x : Nat) :
    f.units x = unitsAt f.frac (x % 2 ^ (f.width - 1)) := by
  have e : 2 ^ (f.width - 1) = 2 ^ f.frac * 2 ^ (f.width - 1 - f.frac) := by
    rw [← Nat.pow_add]; congr 1; omega
  have q : x % 2 ^ (f.width - 1) / 2 ^ f.frac = f.exponent x := by
    rw [e, Nat.mod_mul_right_div_self, exponent]
  have r : x % 2 ^ (f.width - 1) % 2 ^ f.frac = f.fraction x := by
    rw [e, Nat.mod_mul_right_mod, fraction]
  unfold units unitsAt
  rw [q, r]
  split
  · next z =>
    have d := Nat.div_add_mod (x % 2 ^ (f.width - 1)) (2 ^ f.frac)
    rw [q, r, z] at d
    omega
  · rfl

/-- The exact value of a finite pattern in units of the least subnormal. -/
def signedUnits (f : FPFormat) (x : Nat) : Int := if f.sign x = 1 then -(f.units x : Int) else f.units x

theorem value_units (f : FPFormat) (x : Nat) : f.value x = mkRat (f.signedUnits x) f.one := rfl

end GMIR.FPFormat

namespace GMIR.FPBits
open FPFormat

private theorem key_units {w F : Nat} (x y : BitVec w) :
    let u (z : BitVec w) : Int := if z.msb then -(unitsAt F (magnitude z) : Int) else unitsAt F (magnitude z)
    (key x = key y ↔ u x = u y) ∧ (key x < key y ↔ u x < u y) := by
  have zero : unitsAt F 0 = 0 := by simp [unitsAt]
  have pos : ∀ m, 0 < m → 0 < unitsAt F m := fun m h => by have := unitsAt_lt (F := F) h; omega
  have t := Nat.lt_trichotomy (magnitude x) (magnitude y)
  have px := pos (magnitude x)
  have py := pos (magnitude y)
  have nx : magnitude x = 0 → unitsAt F (magnitude x) = 0 := fun h => by rw [h, zero]
  have ny : magnitude y = 0 → unitsAt F (magnitude y) = 0 := fun h => by rw [h, zero]
  have lt := unitsAt_lt (F := F) (m := magnitude x) (n := magnitude y)
  have gt := unitsAt_lt (F := F) (m := magnitude y) (n := magnitude x)
  have eq : magnitude x = magnitude y → unitsAt F (magnitude x) = unitsAt F (magnitude y) := fun h => by rw [h]
  dsimp only [key]
  generalize unitsAt F (magnitude x) = a at *
  generalize unitsAt F (magnitude y) = b at *
  generalize magnitude x = m at *
  generalize magnitude y = n at *
  cases x.msb <;> cases y.msb <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> constructor <;> intro h <;> omega

private theorem signed_at {f : FPFormat} {w : Nat} (hw : f.width = w) (h : f.frac ≤ w - 1) (p : 0 < w) (x : BitVec w) :
    f.signedUnits x.toNat =
      if x.msb then -(unitsAt f.frac (magnitude x) : Int) else unitsAt f.frac (magnitude x) := by
  have s : f.sign x.toNat = 1 ↔ x.msb = true := by
    have two : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have lt := x.isLt
    have q : x.toNat / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← two]; exact lt)
    rw [FPFormat.sign, hw, BitVec.msb_eq_decide, decide_eq_true_eq, Nat.mod_eq_of_lt q]
    have := Nat.le_div_iff_mul_le (k := 2 ^ (w - 1)) (x := 1) (y := x.toNat) (Nat.two_pow_pos _)
    omega
  rw [signedUnits, units_at (by rw [hw]; exact h), hw]
  by_cases b : x.msb = true
  · simp only [s.2 b, b, ite_true, magnitude]
  · have : ¬ f.sign x.toNat = 1 := fun h => b (s.1 h)
    simp only [this, b, Bool.false_eq_true, ite_false, magnitude]

/-- 29B02: G_FCMP compares the exact values. The result for the infinities comes from `order_key`. -/
theorem order_units {f : FPFormat} {w : Nat} (hw : f.width = w) (h : f.frac ≤ w - 1) (p : 0 < w) (x y : BitVec w)
    (nx : 2 < classBit x) (ny : 2 < classBit y) :
    orderBit x y = if f.signedUnits x.toNat = f.signedUnits y.toNat then 1
      else if f.signedUnits x.toNat < f.signedUnits y.toNat then 4 else 2 := by
  have k := key_units (F := f.frac) x y
  dsimp only at k
  rw [order_key p x y nx ny, signed_at hw h p, signed_at hw h p]
  simp only [k.1, k.2]

/-! ## `bf16`

A `bf16` value is the upper half of the `f32` value that is equal to it. The
import writes a comparison and a class test of `bf16` in this way. -/

def widened (x : BitVec 16) : BitVec 32 := x.setWidth 32 <<< 16

theorem widened_nat (x : BitVec 16) : (widened x).toNat = x.toNat * 65536 := by
  have := x.isLt
  simp only [widened, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.reducePow] at *
  omega

theorem class_bfloat (x : BitVec 16) : classBit (widened x) = FPFormat.bfloat.classBit x.toNat := by
  have lt := x.isLt
  rw [classBit_single, widened_nat]
  simp only [FPFormat.bfloat, FPFormat.single, FPFormat.classBit, FPFormat.sign, FPFormat.exponent, FPFormat.fraction,
    FPFormat.top, FPFormat.quietBit, Nat.reducePow, Nat.reduceSub, beq_iff_eq] at lt ⊢
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- The value does not change: 2^16 units of `f32` are one unit of `bf16`. -/
theorem units_bfloat (x : BitVec 16) :
    FPFormat.single.signedUnits (widened x).toNat = FPFormat.bfloat.signedUnits x.toNat * 65536 := by
  have lt := x.isLt
  have s : FPFormat.single.sign (x.toNat * 65536) = FPFormat.bfloat.sign x.toNat := by
    simp only [FPFormat.sign, FPFormat.single, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub] at *; omega
  have e : FPFormat.single.exponent (x.toNat * 65536) = FPFormat.bfloat.exponent x.toNat := by
    simp only [FPFormat.exponent, FPFormat.single, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub] at *; omega
  have m : FPFormat.single.fraction (x.toNat * 65536) = FPFormat.bfloat.fraction x.toNat * 65536 := by
    simp only [FPFormat.fraction, FPFormat.single, FPFormat.bfloat, Nat.reducePow] at *; omega
  have u : FPFormat.single.units (x.toNat * 65536) = FPFormat.bfloat.units x.toNat * 65536 := by
    simp only [FPFormat.units, e, m]
    split
    · rfl
    · have a : 2 ^ FPFormat.single.frac = 2 ^ FPFormat.bfloat.frac * 65536 := by decide
      rw [a, ← Nat.add_mul, Nat.mul_right_comm]
  rw [widened_nat]
  simp only [signedUnits, s, u]
  split <;> omega

end GMIR.FPBits
