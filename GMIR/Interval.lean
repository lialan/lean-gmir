import GMIR.Program

/-!
Intervals of the integers that a register holds (Phase 2.7, B2 and B3).

A `ValueSpan` bounds the unsigned and the signed integer of one value. `Expr.span` computes it for an
expression from the spans of the registers. It gives the complete range for each operation that
has no rule here. A poison value has no integer, so a span says nothing about it.

GMIR/InRange.lean uses the spans to prove that the operands of a bit field, a fixed-point product or a
quotient stay in the range that LLVM defines.
-/

namespace GMIR

structure ValueSpan where
  ulo : Int
  uhi : Int
  slo : Int
  shi : Int
  deriving DecidableEq, Repr

variable {w v : Nat}

/-- The two integers of `x` are in the span. -/
def ValueSpan.Has (p : ValueSpan) (x : BitVec w) : Prop :=
  p.ulo ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ p.uhi ∧ p.slo ≤ x.toInt ∧ x.toInt ≤ p.shi

/-- A statement about a value: poison has no integer. -/
def ValueSpan.Bounds (p : ValueSpan) (x : Value w) : Prop := ∀ a, x = .val a → p.Has a

def ValueSpan.full (w : Nat) : ValueSpan := ⟨lowest w false, highest w false, lowest w true, highest w true⟩

theorem ValueSpan.full_has (x : BitVec w) : (ValueSpan.full w).Has x := by
  have u := readInt_bounds false x
  have s := readInt_bounds true x
  simp only [readInt, Bool.false_eq_true, ite_false, ite_true] at u s
  exact ⟨u.1, u.2, s.1, s.2⟩

/-- The integers are equal up to `2 ^ w`. The comparison of the signed one with zero decides. -/
theorem spanToInt_cases (x : BitVec w) :
    (0 ≤ x.toInt ∧ x.toInt = (x.toNat : Int) ∧ 2 * (x.toNat : Int) < (2 : Int) ^ w) ∨
      (x.toInt < 0 ∧ x.toInt = (x.toNat : Int) - (2 : Int) ^ w ∧ (2 : Int) ^ w ≤ 2 * (x.toNat : Int)) := by
  have lt := x.isLt
  have p : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have e := BitVec.toInt_eq_toNat_cond x
  rw [p] at e
  split at e <;> omega

def ValueSpan.meet (p q : ValueSpan) : ValueSpan := ⟨max p.ulo q.ulo, min p.uhi q.uhi, max p.slo q.slo, min p.shi q.shi⟩
def ValueSpan.hull (p q : ValueSpan) : ValueSpan := ⟨min p.ulo q.ulo, max p.uhi q.uhi, min p.slo q.slo, max p.shi q.shi⟩

theorem ValueSpan.meet_has {p q : ValueSpan} {x : BitVec w} (h : p.Has x) (g : q.Has x) : (p.meet q).Has x := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨a', b', c', d'⟩ := g
  simp only [ValueSpan.Has, ValueSpan.meet]
  omega

theorem ValueSpan.hull_left {p : ValueSpan} (q : ValueSpan) {x : BitVec w} (h : p.Has x) : (p.hull q).Has x := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [ValueSpan.Has, ValueSpan.hull]
  omega

theorem ValueSpan.hull_right (p : ValueSpan) {q : ValueSpan} {x : BitVec w} (h : q.Has x) : (p.hull q).Has x := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [ValueSpan.Has, ValueSpan.hull]
  omega

/-- The span from bounds of the unsigned integer. -/
def ValueSpan.ofUnsigned (w : Nat) (lo hi : Int) : ValueSpan :=
  let p : ValueSpan := { ValueSpan.full w with ulo := max lo 0, uhi := min hi (2 ^ w - 1) }
  if 2 * p.uhi < 2 ^ w then { p with slo := p.ulo, shi := p.uhi }
  else if 2 ^ w ≤ 2 * p.ulo then { p with slo := p.ulo - 2 ^ w, shi := p.uhi - 2 ^ w }
  else p

/-- The span from bounds of the signed integer. -/
def ValueSpan.ofSigned (w : Nat) (lo hi : Int) : ValueSpan :=
  let p : ValueSpan := { ValueSpan.full w with slo := max lo (lowest w true), shi := min hi (highest w true) }
  if 0 ≤ p.slo then { p with ulo := p.slo, uhi := p.shi }
  else if p.shi < 0 then { p with ulo := p.slo + 2 ^ w, uhi := p.shi + 2 ^ w }
  else p

theorem ValueSpan.ofUnsigned_has {x : BitVec w} {lo hi : Int} (h : lo ≤ x.toNat) (g : (x.toNat : Int) ≤ hi) :
    (ValueSpan.ofUnsigned w lo hi).Has x := by
  obtain ⟨_, a, b, c⟩ := ValueSpan.full_has x
  have cs := spanToInt_cases x
  have top : highest w false = (2 : Int) ^ w - 1 := by simp [highest]
  simp only [ValueSpan.full, top] at a b c
  simp only [ValueSpan.ofUnsigned, ValueSpan.full]
  split
  · simp only [ValueSpan.Has]; omega
  · split <;> simp only [ValueSpan.Has] <;> omega

theorem ValueSpan.ofSigned_has {x : BitVec w} {lo hi : Int} (h : lo ≤ x.toInt) (g : x.toInt ≤ hi) :
    (ValueSpan.ofSigned w lo hi).Has x := by
  obtain ⟨a, b, c, d⟩ := ValueSpan.full_has x
  have cs := spanToInt_cases x
  simp only [ValueSpan.full] at a b c d
  simp only [ValueSpan.ofSigned, ValueSpan.full]
  split
  · simp only [ValueSpan.Has]; omega
  · split <;> simp only [ValueSpan.Has] <;> omega

/-! ## Operations -/

/-- The smallest `2 ^ k - 1` that is not less than `n`. -/
def spanFilled (n : Nat) : Nat := 2 ^ (n.log2 + 1) - 1

theorem lt_spanFilled (n : Nat) : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self

/-- The operands are defined. The amounts of a shift are below the width, because the other ones give poison. -/
def Op.span (op : Op) (w : Nat) (p q : ValueSpan) : ValueSpan :=
  match op with
  | .and => .ofUnsigned w 0 (min p.uhi q.uhi)
  | .or => .ofUnsigned w (max p.ulo q.ulo) (spanFilled (max p.uhi q.uhi).toNat)
  | .xor => .ofUnsigned w 0 (spanFilled (max p.uhi q.uhi).toNat)
  | .umin => .ofUnsigned w (min p.ulo q.ulo) (min p.uhi q.uhi)
  | .umax => .ofUnsigned w (max p.ulo q.ulo) (max p.uhi q.uhi)
  | .smin => .ofSigned w (min p.slo q.slo) (min p.shi q.shi)
  | .smax => .ofSigned w (max p.slo q.slo) (max p.shi q.shi)
  | .add =>
    (if p.uhi + q.uhi < 2 ^ w then .ofUnsigned w (p.ulo + q.ulo) (p.uhi + q.uhi) else .full w : ValueSpan).meet
      (if lowest w true ≤ p.slo + q.slo ∧ p.shi + q.shi ≤ highest w true then
        .ofSigned w (p.slo + q.slo) (p.shi + q.shi) else .full w)
  | .sub =>
    (if q.uhi ≤ p.ulo then .ofUnsigned w (p.ulo - q.uhi) (p.uhi - q.ulo) else .full w : ValueSpan).meet
      (if lowest w true ≤ p.slo - q.shi ∧ p.shi - q.slo ≤ highest w true then
        .ofSigned w (p.slo - q.shi) (p.shi - q.slo) else .full w)
  | .mul => if 0 ≤ p.uhi ∧ p.uhi * q.uhi < 2 ^ w then .ofUnsigned w 0 (p.uhi * q.uhi) else .full w
  | _ => .full w

theorem spanBmod_same {n : Int} (lo : lowest w true ≤ n) (hi : n ≤ highest w true) (pos : 0 < w) :
    n.bmod (2 ^ w) = n := by
  have half : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    rw [Nat.add_sub_cancel, Int.pow_succ]; omega
  have p : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  simp only [lowest, highest, ite_true] at lo hi
  apply Int.bmod_eq_of_le <;> rw [p] <;> omega

theorem spanToInt_zero (h : w = 0) (x : BitVec w) : x.toInt = 0 ∧ x.toNat = 0 := by
  subst h
  rw [BitVec.eq_nil x]
  exact ⟨rfl, rfl⟩

theorem Op.span_has (op : Op) {a b c : BitVec w} {p q : ValueSpan} (ha : p.Has a) (hb : q.Has b)
    (h : op.eval (.val a) (.val b) = .val c) : (op.span w p q).Has c := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have pw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have la := a.isLt
  have lb := b.isLt
  cases op <;> simp only [Op.span] <;> try exact ValueSpan.full_has c
  case and =>
    have h : a &&& b = c := Value.val.inj h
    subst h
    have l := Nat.and_le_left (n := a.toNat) (m := b.toNat)
    have r := Nat.and_le_right (n := a.toNat) (m := b.toNat)
    refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [BitVec.toNat_and] <;> omega
  case or =>
    have h : a ||| b = c := Value.val.inj h
    subst h
    have l := Nat.left_le_or (n := a.toNat) (m := b.toNat)
    have r := Nat.right_le_or (n := a.toNat) (m := b.toNat)
    have t := lt_spanFilled (max p.uhi q.uhi).toNat
    have o := Nat.or_lt_two_pow (x := a.toNat) (y := b.toNat) (n := (max p.uhi q.uhi).toNat.log2 + 1) (by omega) (by omega)
    refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [BitVec.toNat_or] <;> (try simp only [spanFilled]) <;> omega
  case xor =>
    have h : a ^^^ b = c := Value.val.inj h
    subst h
    have t := lt_spanFilled (max p.uhi q.uhi).toNat
    have o := Nat.xor_lt_two_pow (x := a.toNat) (y := b.toNat) (n := (max p.uhi q.uhi).toNat.log2 + 1) (by omega) (by omega)
    refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [BitVec.toNat_xor] <;> (try simp only [spanFilled]) <;> omega
  case umin | umax =>
    simp only [Op.eval, strict, Value.val.injEq] at h
    subst h
    split <;> rename_i t <;> simp only [BitVec.ult, decide_eq_true_eq] at t <;>
      refine ValueSpan.ofUnsigned_has ?_ ?_ <;> omega
  case smin | smax =>
    simp only [Op.eval, strict, Value.val.injEq] at h
    subst h
    split <;> rename_i t <;> simp only [BitVec.slt, decide_eq_true_eq] at t <;>
      refine ValueSpan.ofSigned_has ?_ ?_ <;> omega
  case add =>
    have h : a + b = c := Value.val.inj h
    subst h
    refine ValueSpan.meet_has ?_ ?_
    · split
      · have e : (a + b).toNat = a.toNat + b.toNat := by
          rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
        refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [e] <;> omega
      · exact ValueSpan.full_has _
    · split
      · rename_i t
        by_cases z : w = 0
        · have := spanToInt_zero z (a + b)
          have := spanToInt_zero z a
          have := spanToInt_zero z b
          refine ValueSpan.ofSigned_has ?_ ?_ <;> omega
        have e : (a + b).toInt = a.toInt + b.toInt := by
          rw [BitVec.toInt_add]; exact spanBmod_same (by omega) (by omega) (by omega)
        refine ValueSpan.ofSigned_has ?_ ?_ <;> rw [e] <;> omega
      · exact ValueSpan.full_has _
  case sub =>
    have h : a - b = c := Value.val.inj h
    subst h
    refine ValueSpan.meet_has ?_ ?_
    · split
      · have e : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
        refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [e] <;> omega
      · exact ValueSpan.full_has _
    · split
      · rename_i t
        by_cases z : w = 0
        · have := spanToInt_zero z (a - b)
          have := spanToInt_zero z a
          have := spanToInt_zero z b
          refine ValueSpan.ofSigned_has ?_ ?_ <;> omega
        have e : (a - b).toInt = a.toInt - b.toInt := by
          rw [BitVec.toInt_sub]; exact spanBmod_same (by omega) (by omega) (by omega)
        refine ValueSpan.ofSigned_has ?_ ?_ <;> rw [e] <;> omega
      · exact ValueSpan.full_has _
  case mul =>
    have h : a * b = c := Value.val.inj h
    subst h
    split
    · rename_i t
      have m : (a.toNat : Int) * b.toNat ≤ p.uhi * q.uhi := Int.mul_le_mul a2 b2 (by omega) t.1
      have e : (a * b).toNat = a.toNat * b.toNat := by
        rw [BitVec.toNat_mul]
        refine Nat.mod_eq_of_lt (Int.ofNat_lt.1 ?_)
        rw [Int.natCast_mul, pw]; omega
      refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [e, Int.natCast_mul]
      · exact Int.mul_nonneg (by omega) (by omega)
      · exact m
    · exact ValueSpan.full_has _

/-- The largest amount that a shift of `w` bits can have. -/
def spanAmount (w : Nat) (q : ValueSpan) : Nat := min q.uhi.toNat (w - 1)

def shlSpan (w : Nat) (p q : ValueSpan) : ValueSpan :=
  if 0 ≤ p.uhi ∧ p.uhi * 2 ^ spanAmount w q < 2 ^ w then .ofUnsigned w 0 (p.uhi * 2 ^ spanAmount w q) else .full w
def lshrSpan (w : Nat) (p q : ValueSpan) : ValueSpan :=
  .ofUnsigned w (p.ulo / 2 ^ spanAmount w q) (p.uhi / 2 ^ min q.ulo.toNat w)
def ashrSpan (w : Nat) (p q : ValueSpan) : ValueSpan :=
  .ofSigned w (if p.slo < 0 then p.slo / 2 ^ min q.ulo.toNat w else 0)
    (if p.shi < 0 then -1 else p.shi / 2 ^ min q.ulo.toNat w)

theorem spanShift_val {fn : BitVec w → Nat → BitVec w} {a c : BitVec w} {b : BitVec v}
    (h : shift fn (.val a) (.val b) = .val c) : b.toNat < w ∧ c = fn a b.toNat := by
  simp only [shift] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem spanPow_le {m n : Nat} (h : m ≤ n) : (2 : Int) ^ m ≤ 2 ^ n := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  have e : ∀ k : Nat, ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := fun k => by simp
  rw [← e m, ← e n]; exact Int.ofNat_le.2 this

theorem spanPow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

theorem shlSpan_has {a c : BitVec w} {b : BitVec v} {p q : ValueSpan} (ha : p.Has a) (hb : q.Has b)
    (h : shift (· <<< ·) (.val a) (.val b) = .val c) : (shlSpan w p q).Has c := by
  obtain ⟨lt, rfl⟩ := spanShift_val h
  obtain ⟨_, a2, _, _⟩ := ha
  obtain ⟨_, b2, _, _⟩ := hb
  have pw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  simp only [shlSpan]
  split
  · rename_i t
    have le : (2 : Int) ^ b.toNat ≤ 2 ^ spanAmount w q := spanPow_le (by simp only [spanAmount]; omega)
    have pb := spanPow_pos b.toNat
    have m : (a.toNat : Int) * 2 ^ b.toNat ≤ p.uhi * 2 ^ spanAmount w q := Int.mul_le_mul a2 le (by omega) t.1
    have e : ((a.toNat * 2 ^ b.toNat : Nat) : Int) = (a.toNat : Int) * 2 ^ b.toNat := by simp
    have n : (a <<< b.toNat).toNat = a.toNat * 2 ^ b.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (Int.ofNat_lt.1 (by rw [e, pw]; omega))
    refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [n] <;> omega
  · exact ValueSpan.full_has _

/-- Division by a larger power of two moves a value to zero. -/
theorem spanDiv_between {x lo hi : Int} {k m n : Nat} (l : lo ≤ x) (g : x ≤ hi) (km : m ≤ k) (kn : k ≤ n) :
    (0 ≤ lo → lo / 2 ^ n ≤ x / 2 ^ k) ∧ (0 ≤ hi → x / 2 ^ k ≤ hi / 2 ^ m) ∧
      (lo < 0 → lo / 2 ^ m ≤ x / 2 ^ k) ∧ (hi < 0 → x / 2 ^ k ≤ -1) := by
  have pk := spanPow_pos k
  have pm := spanPow_pos m
  have pn := spanPow_pos n
  have qk := spanPow_le km
  have qn := spanPow_le kn
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · refine (Int.le_ediv_iff_mul_le pk).2 ?_
    have a := Int.ediv_mul_le lo (Int.ne_of_gt pn)
    have b := Int.mul_le_mul_of_nonneg_left qn (Int.ediv_nonneg z (Int.le_of_lt pn))
    omega
  · refine (Int.le_ediv_iff_mul_le pm).2 ?_
    by_cases s : 0 ≤ x / 2 ^ k
    · have a := Int.ediv_mul_le x (Int.ne_of_gt pk)
      have b := Int.mul_le_mul_of_nonneg_left qk s
      omega
    · have b := Int.mul_neg_of_neg_of_pos (a := x / 2 ^ k) (by omega) pm
      omega
  · refine (Int.le_ediv_iff_mul_le pk).2 ?_
    have n : lo / 2 ^ m ≤ 0 := by
      have := Int.ediv_lt_of_lt_mul pm (a := lo) (b := 0) (by omega)
      omega
    have a := Int.ediv_mul_le lo (Int.ne_of_gt pm)
    have b := Int.mul_le_mul_of_nonpos_left (a := lo / 2 ^ m) n qk
    omega
  · have := Int.ediv_lt_of_lt_mul pk (a := x) (b := 0) (by omega)
    omega

theorem lshrSpan_has {a c : BitVec w} {b : BitVec v} {p q : ValueSpan} (ha : p.Has a) (hb : q.Has b)
    (h : shift (· >>> ·) (.val a) (.val b) = .val c) : (lshrSpan w p q).Has c := by
  obtain ⟨lt, rfl⟩ := spanShift_val h
  obtain ⟨a1, a2, _, _⟩ := ha
  obtain ⟨b1, b2, _, _⟩ := hb
  have e : ((a >>> b.toNat).toNat : Int) = (a.toNat : Int) / 2 ^ b.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp
  obtain ⟨d1, d2, d3, _⟩ := spanDiv_between (k := b.toNat) (m := min q.ulo.toNat w) (n := spanAmount w q) a1 a2
    (by omega) (by simp only [spanAmount]; omega)
  refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [e]
  · by_cases z : 0 ≤ p.ulo
    · exact d1 z
    · have := Int.ediv_lt_of_lt_mul (spanPow_pos (spanAmount w q)) (a := p.ulo) (b := 0) (by omega)
      have := Int.ediv_nonneg (a := (a.toNat : Int)) (by omega) (Int.le_of_lt (spanPow_pos b.toNat))
      omega
  · exact d2 (by omega)

theorem ashrSpan_has {a c : BitVec w} {b : BitVec v} {p q : ValueSpan} (ha : p.Has a) (hb : q.Has b)
    (h : shift BitVec.sshiftRight (.val a) (.val b) = .val c) : (ashrSpan w p q).Has c := by
  obtain ⟨lt, rfl⟩ := spanShift_val h
  obtain ⟨_, _, a3, a4⟩ := ha
  obtain ⟨b1, _, _, _⟩ := hb
  have e : (a.sshiftRight b.toNat).toInt = a.toInt / 2 ^ b.toNat := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; simp
  obtain ⟨_, d2, d3, d4⟩ := spanDiv_between (k := b.toNat) (m := min q.ulo.toNat w) (n := b.toNat) a3 a4
    (by omega) (Nat.le_refl _)
  simp only [ashrSpan]
  refine ValueSpan.ofSigned_has ?_ ?_ <;> rw [e] <;> split
  · exact d3 (by assumption)
  · exact Int.ediv_nonneg (by omega) (Int.le_of_lt (spanPow_pos _))
  · exact d4 (by assumption)
  · exact d2 (by omega)

def resizeSpan (signed : Bool) (v w : Nat) (p : ValueSpan) : ValueSpan :=
  if signed then (if v ≤ w then .ofSigned w p.slo p.shi else .full w)
  else if p.uhi < 2 ^ w then .ofUnsigned w p.ulo p.uhi else .full w

theorem resizeSpan_has {signed : Bool} {a : BitVec v} {c : BitVec w} {p : ValueSpan} (ha : p.Has a)
    (h : resizeVal signed (.val a) = .val c) : (resizeSpan signed v w p).Has c := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have pw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  simp only [resizeVal, Value.val.injEq] at h
  subst h
  cases signed
  · simp only [resizeSpan, Bool.false_eq_true, ite_false]
    split
    · have e : (a.setWidth w).toNat = a.toNat := by
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
      refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [e] <;> omega
    · exact ValueSpan.full_has _
  · simp only [resizeSpan, ite_true]
    split
    · have e : (a.signExtend w).toInt = a.toInt := BitVec.toInt_signExtend_of_le (by assumption)
      refine ValueSpan.ofSigned_has ?_ ?_ <;> rw [e] <;> omega
    · exact ValueSpan.full_has _

/-- The sign extension from `k` bits. -/
def inregSpan (k w : Nat) : ValueSpan := if k ≤ w then .ofSigned w (lowest k true) (highest k true) else .full w

theorem inregSpan_has {k : Nat} {a : Value w} {c : BitVec w}
    (h : resizeVal true (resizeVal (w := k) false a) = .val c) : (inregSpan k w).Has c := by
  cases a with
  | poison => cases h
  | val a =>
    simp only [resizeVal, ite_true, Value.val.injEq] at h
    subst h
    simp only [inregSpan]
    split
    · have e : ((a.setWidth k).signExtend w).toInt = (a.setWidth k).toInt := BitVec.toInt_signExtend_of_le (by assumption)
      have b := readInt_bounds true (a.setWidth k)
      simp only [readInt, ite_true] at b
      refine ValueSpan.ofSigned_has ?_ ?_ <;> simp only [Bool.false_eq_true, ite_false] <;> rw [e] <;> omega
    · exact ValueSpan.full_has _

/-- An unsigned quotient or remainder. The signed forms have no rule. -/
def divisionSpan (signed remainder : Bool) (w : Nat) (p q : ValueSpan) : ValueSpan :=
  if signed then .full w
  else if remainder then .ofUnsigned w 0 (if 0 < q.ulo then min p.uhi (q.uhi - 1) else p.uhi) else .ofUnsigned w 0 p.uhi

theorem divisionSpan_has {signed remainder : Bool} {a b c : BitVec w} {p q : ValueSpan} (ha : p.Has a) (hb : q.Has b)
    (h : strict (fun x y => let qr := divRem signed x y; if remainder then qr.2 else qr.1) (.val a) (.val b) = .val c) :
    (divisionSpan signed remainder w p q).Has c := by
  obtain ⟨_, a2, _, _⟩ := ha
  obtain ⟨b1, b2, _, _⟩ := hb
  cases signed
  · simp only [strict, divRem, Bool.false_eq_true, ite_false, Value.val.injEq] at h
    subst h
    have d := Nat.div_le_self a.toNat b.toNat
    have m := Nat.mod_le a.toNat b.toNat
    have l : 0 < b.toNat → a.toNat % b.toNat < b.toNat := Nat.mod_lt _
    cases remainder
    · simp only [divisionSpan, Bool.false_eq_true, ite_false]
      refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [BitVec.toNat_udiv] <;> generalize a.toNat / b.toNat = n at d ⊢ <;> omega
    · simp only [divisionSpan, Bool.false_eq_true, ite_false, ite_true]
      refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [BitVec.toNat_umod] <;>
        generalize a.toNat % b.toNat = n at m l ⊢
      · omega
      · split <;> omega
  · exact ValueSpan.full_has _

/-- A zero-extended field of at most `n` bits. -/
def fieldSpan (signed : Bool) (w n : Nat) : ValueSpan := if signed then .full w else .ofUnsigned w 0 (2 ^ min n w - 1)

theorem fieldSpan_has {signed : Bool} {o s n : Nat} {a : Value w} {c : BitVec w} (le : s ≤ n)
    (h : bitField signed o s a = .val c) : (fieldSpan signed w n).Has c := by
  cases a with
  | poison => cases h
  | val a =>
    cases signed
    · have e : c = ((a >>> o).setWidth s).setWidth w := by
        simpa [bitField] using h.symm
      have l := ((a >>> o).setWidth s).isLt
      have m := Nat.mod_le ((a >>> o).setWidth s).toNat (2 ^ w)
      have q := Nat.mod_lt ((a >>> o).setWidth s).toNat (Nat.two_pow_pos w)
      have p : (2 : Int) ^ min s w ≤ 2 ^ min n w := spanPow_le (by omega)
      have ps : ((2 ^ s : Nat) : Int) = (2 : Int) ^ s := by simp
      have pw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
      simp only [fieldSpan, Bool.false_eq_true, ite_false]
      subst e
      refine ValueSpan.ofUnsigned_has ?_ ?_ <;> rw [BitVec.toNat_setWidth]
      · omega
      · by_cases t : s ≤ w
        · rw [Nat.min_eq_left t] at p; omega
        · rw [Nat.min_eq_right (by omega)] at p; omega
    · exact ValueSpan.full_has _

/-! ## Expressions -/

/-- The span of an expression. `r` gives the span of each register. -/
def Expr.span (r : (w i : Nat) → ValueSpan) : {w : Nat} → Expr w → ValueSpan
  | w, .input i => r w i
  | _, .lit x => ⟨x.toNat, x.toNat, x.toInt, x.toInt⟩
  | _, .requireBit _ a => a.span r
  | w, .bin op a b => op.span w (a.span r) (b.span r)
  | w, .shl a b => shlSpan w (a.span r) (b.span r)
  | w, .lshr a b => lshrSpan w (a.span r) (b.span r)
  | w, .ashr a b => ashrSpan w (a.span r) (b.span r)
  | w, @Expr.resize v _ signed a => resizeSpan signed v w (a.span r)
  | w, .sextInReg k _ => inregSpan k w
  | _, .select _ a b => (a.span r).hull (b.span r)
  | w, .division signed _ rem a b => divisionSpan signed rem w (a.span r) (b.span r)
  | w, .bfx signed _ _ k => fieldSpan signed w k.toNat
  | w, .field signed _ _ _ k => fieldSpan signed w (k.span r).uhi.toNat
  | w, _ => .full w

theorem Expr.span_sound {r : (w i : Nat) → ValueSpan} {e : Env} (h : ∀ w i, (r w i).Bounds (e.read w i)) :
    {w : Nat} → (x : Expr w) → (x.span r).Bounds (x.eval e)
  | w, .input i => h w i
  | _, .lit x => by
    intro a g
    cases g
    exact ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩
  | _, .requireBit c a => by
    intro x g
    refine Expr.span_sound h a x ?_
    simp only [Expr.eval, GMIR.requireBit, choose] at g
    split at g
    · split at g
      · exact g
      · cases g
    · cases g
  | _, .bin op a b => by
    intro x g
    have ha := Expr.span_sound h a
    have hb := Expr.span_sound h b
    simp only [Expr.eval] at g
    cases ea : a.eval e with
    | poison => rw [ea] at g; cases op <;> cases b.eval e <;> cases g
    | val y =>
      cases eb : b.eval e with
      | poison => rw [ea, eb] at g; cases op <;> cases g
      | val z => rw [ea, eb] at g; exact op.span_has (ha y ea) (hb z eb) g
  | _, .shl a b => by
    intro x g
    have ha := Expr.span_sound h a
    have hb := Expr.span_sound h b
    simp only [Expr.eval] at g
    cases ea : a.eval e with
    | poison => rw [ea] at g; cases b.eval e <;> cases g
    | val y =>
      cases eb : b.eval e with
      | poison => rw [ea, eb] at g; cases g
      | val z => rw [ea, eb] at g; exact shlSpan_has (ha y ea) (hb z eb) g
  | _, .lshr a b => by
    intro x g
    have ha := Expr.span_sound h a
    have hb := Expr.span_sound h b
    simp only [Expr.eval] at g
    cases ea : a.eval e with
    | poison => rw [ea] at g; cases b.eval e <;> cases g
    | val y =>
      cases eb : b.eval e with
      | poison => rw [ea, eb] at g; cases g
      | val z => rw [ea, eb] at g; exact lshrSpan_has (ha y ea) (hb z eb) g
  | _, .ashr a b => by
    intro x g
    have ha := Expr.span_sound h a
    have hb := Expr.span_sound h b
    simp only [Expr.eval] at g
    cases ea : a.eval e with
    | poison => rw [ea] at g; cases b.eval e <;> cases g
    | val y =>
      cases eb : b.eval e with
      | poison => rw [ea, eb] at g; cases g
      | val z => rw [ea, eb] at g; exact ashrSpan_has (ha y ea) (hb z eb) g
  | _, .resize signed a => by
    intro x g
    have ha := Expr.span_sound h a
    simp only [Expr.eval] at g
    cases ea : a.eval e with
    | poison => rw [ea] at g; cases g
    | val y => rw [ea] at g; exact resizeSpan_has (ha y ea) g
  | _, .sextInReg k a => fun x g => inregSpan_has g
  | _, .select c a b => by
    intro x g
    simp only [Expr.eval, choose] at g
    split at g
    · split at g
      · exact ValueSpan.hull_left _ (Expr.span_sound h a x g)
      · exact ValueSpan.hull_right _ (Expr.span_sound h b x g)
    · cases g
  | _, .division signed _ rem a b => by
    intro x g
    have ha := Expr.span_sound h a
    have hb := Expr.span_sound h b
    simp only [Expr.eval] at g
    cases ea : a.eval e with
    | poison => rw [ea] at g; cases b.eval e <;> cases g
    | val y =>
      cases eb : b.eval e with
      | poison => rw [ea, eb] at g; cases g
      | val z => rw [ea, eb] at g; exact divisionSpan_has (ha y ea) (hb z eb) g
  | _, .bfx signed a o k => fun x g => fieldSpan_has (Nat.le_refl _) g
  | _, .field signed _ a o k => by
    intro x g
    have hk := Expr.span_sound h k
    simp only [Expr.eval] at g
    cases eo : o.eval e with
    | poison => rw [eo, dynamicField_offset] at g; cases g
    | val y =>
      cases ek : k.eval e with
      | poison => rw [ek, dynamicField_size] at g; cases g
      | val z =>
        rw [eo, ek] at g
        simp only [dynamicField] at g
        obtain ⟨_, le, _, _⟩ := hk z ek
        split at g
        · exact fieldSpan_has (by omega) g
        · cases g
  | _, .within .. | _, .mulLow .. | _, .maskedField .. | _, .classMask ..
  | _, .fraction .. | _, .exponent .. | _, .scaledNibble .. | _, .orc .. | _, .rotateBy ..
  | _, .shlSat .. | _, .cmp3 .. | _, .fpSign ..
  | _, .copySign .. | _, .fpClass .. | _, .truth .. | _, .fcmp .. | _, .fpResize .. | _, .fromFPSat ..
  | _, .fromFP .. | _, .toFP .. | _, .cmp .. | _, .abs ..
  | _, .truncSat .. | _, .extract .. | _, .insert ..
  | _, .fix .. | _, .fixRuns .. | _, .merge .. | _, .part .. | _, .count .. | _, .reverse .. | _, .funnelShift ..
  | _, .carryLow .. | _, .carryOut .. | _, .wrapped .. | _, .overflow .. => fun a _ => ValueSpan.full_has a

end GMIR
