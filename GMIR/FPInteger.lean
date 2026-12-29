import GMIR.FPConvert
import GMIR.BFloat
import GMIR.FactFolds

/-!
Conversions between integers and floating point (Phase 2.9, C1: 29C04 to 29C07).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, `fptoui`,
`fptosi`, `uitofp`, `sitofp`, `llvm.fptoui.sat.*` and `llvm.fptosi.sat.*`.

These operations are deterministic, so a function with them is a `Program`.
`Expr.toFP`, `Expr.fromFP` and `Expr.fromFPSat` have the meaning. This module
connects the three primitives with one rounding (`fromInteger_eq`,
`truncate_eq`) and proves the steps of `region_convert.rule`: `saturate`,
`trip_width`, `trip_masked`, and the same two for bf16.
-/

namespace GMIR.FPConvert
open FloatingFold FPBits FPRound

set_option exponentiation.threshold 1100

/-! ## One rounding for integers and for floating point -/

theorem round_scaled (neg : Bool) {n F G : Nat} :
    roundQuotient 1 neg (n * 2 ^ (G + F)) (1 <<< (n.log2 + G)) =
      (if 2 * (n % 2 ^ (n.log2 - F)) > 2 ^ (n.log2 - F) ∨ (2 * (n % 2 ^ (n.log2 - F)) = 2 ^ (n.log2 - F) ∧
        n / 2 ^ (n.log2 - F) % 2 = 1) then n / 2 ^ (n.log2 - F) + 1 else n / 2 ^ (n.log2 - F)) * 2 ^ (F - n.log2) := by
  rw [Nat.one_shiftLeft]
  rcases Nat.le_total F n.log2 with le | le
  · have P := Nat.two_pow_pos (G + F)
    have T := Nat.two_pow_pos (n.log2 - F)
    have d : 2 ^ (n.log2 + G) = 2 ^ (n.log2 - F) * 2 ^ (G + F) := by rw [← Nat.pow_add]; congr 1; omega
    rw [d, show F - n.log2 = 0 by omega, Nat.pow_zero, Nat.mul_one]
    generalize 2 ^ (n.log2 - F) = t at *
    generalize 2 ^ (G + F) = p at *
    have dv : n * p / (t * p) = n / t := Nat.mul_div_mul_right _ _ P
    have md : n * p % (t * p) = n % t * p := Nat.mul_mod_mul_right _ _ _
    have a : 2 * (n % t * p) > t * p ↔ 2 * (n % t) > t := by
      rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right P
    have b : 2 * (n % t * p) = t * p ↔ 2 * (n % t) = t := by
      rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff P
    have c : n % t * p = 0 ↔ n % t = 0 := by
      rw [Nat.mul_eq_zero]; omega
    simp only [roundQuotient, dv, md]
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, a, b, c]
    by_cases h : 2 * (n % t) > t ∨ 2 * (n % t) = t ∧ n / t % 2 = 1
    · rw [ite_eq_left h, ite_eq_left]
      refine ⟨by omega, ?_⟩
      rcases h with h | h
      · exact .inl h
      · exact .inr ⟨h.1, .inr h.2⟩
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨_, k | ⟨k, l | l⟩⟩
      · exact h (.inl k)
      · exact absurd l (by decide)
      · exact h (.inr ⟨k, l⟩)
  · have d : n * 2 ^ (G + F) = n * 2 ^ (F - n.log2) * 2 ^ (n.log2 + G) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have dv := Nat.mul_div_cancel (n * 2 ^ (F - n.log2)) (Nat.two_pow_pos (n.log2 + G))
    have md := Nat.mul_mod_left (2 ^ (n.log2 + G)) (n * 2 ^ (F - n.log2))
    rw [Nat.mul_comm (2 ^ (n.log2 + G))] at md
    rw [d]
    simp [roundQuotient, dv, show n.log2 - F = 0 by omega, Nat.mod_one]

/-- G_SITOFP and G_UITOFP round like each other operation: `pack` with the mode "to nearest, ties to even". -/
theorem fromInteger_eq {w : Nat} (hw : w = 16 ∨ w = 32 ∨ w = 64) (i : Int) :
    fromInteger w i = (pack w 1 (decide (i < 0)) (i.natAbs * scale w) 1).1 := by
  by_cases z : i = 0
  · subst z; rcases hw with rfl | rfl | rfl <;> decide +kernel
  have nz : i.natAbs ≠ 0 := by omega
  have l : ∀ S, (i.natAbs * 2 ^ S).log2 = i.natAbs.log2 + S := fun S =>
    log2_scaled S (Nat.log2_self_le nz) (by rw [← Nat.pow_succ']; exact Nat.lt_log2_self)
  have key : ∀ F G inf top, (if i < 0 then top else 0) + min inf ((1 + G + i.natAbs.log2 - 1) * 2 ^ F +
      (if 2 * (i.natAbs % 2 ^ (i.natAbs.log2 - F)) > 2 ^ (i.natAbs.log2 - F) ∨
        (2 * (i.natAbs % 2 ^ (i.natAbs.log2 - F)) = 2 ^ (i.natAbs.log2 - F) ∧
          i.natAbs / 2 ^ (i.natAbs.log2 - F) % 2 = 1) then i.natAbs / 2 ^ (i.natAbs.log2 - F) + 1
        else i.natAbs / 2 ^ (i.natAbs.log2 - F)) * 2 ^ (F - i.natAbs.log2)) =
      (let bits := (i.natAbs.log2 + G) * 2 ^ F +
        roundQuotient 1 (decide (i < 0)) (i.natAbs * 2 ^ (G + F)) (1 <<< (i.natAbs.log2 + G))
       if bits ≥ inf then (if decide (i < 0) then inf + top else inf) else if decide (i < 0) then bits + top else bits) := by
    intro F G inf top
    rw [round_scaled _, show 1 + G + i.natAbs.log2 - 1 = i.natAbs.log2 + G by omega]
    dsimp only
    generalize (i.natAbs.log2 + G) * 2 ^ F + _ = bits
    simp only [decide_eq_true_eq]
    repeat' split
    all_goals omega
  rcases hw with rfl | rfl | rfl
  · have k := key 10 14 31744 32768
    simp only [pack, Nat.div_one, show scale 16 = 2 ^ (14 + 10) by decide +kernel, l, show fraction 16 = 10 from rfl,
      show i.natAbs.log2 + (14 + 10) - 10 = i.natAbs.log2 + 14 by omega, show hidden 16 = 2 ^ 10 from rfl,
      show infinity 16 = 31744 from rfl]
    simp [fromInteger, z, withSign] at k ⊢
    rw [k]
    split <;> rfl
  · have k := key 23 126 2139095040 2147483648
    simp only [pack, Nat.div_one, show scale 32 = 2 ^ (126 + 23) by decide +kernel, l, show fraction 32 = 23 from rfl,
      show i.natAbs.log2 + (126 + 23) - 23 = i.natAbs.log2 + 126 by omega, show hidden 32 = 2 ^ 23 from rfl,
      show infinity 32 = 2139095040 from rfl]
    simp [fromInteger, z, withSign] at k ⊢
    rw [k]
    split <;> rfl
  · have k := key 52 1022 9218868437227405312 9223372036854775808
    simp only [pack, Nat.div_one, show scale 64 = 2 ^ (1022 + 52) by decide +kernel, l, show fraction 64 = 52 from rfl,
      show i.natAbs.log2 + (1022 + 52) - 52 = i.natAbs.log2 + 1022 by omega, show hidden 64 = 2 ^ 52 from rfl,
      show infinity 64 = 9218868437227405312 from rfl]
    simp [fromInteger, z, withSign] at k ⊢
    rw [k]
    split <;> rfl

/-! ## 29C04 and 29C05: one truncation for the ordinary and the saturating conversion -/

/-- The operation of `FloatingFold.integer` for each signedness. -/
def name (s : Bool) : String := if s then "FPTOSI" else "FPTOUI"

/-- The integer that the result represents. -/
def number (s : Bool) {w : Nat} (x : BitVec w) : Int := if s then x.toInt else (x.toNat : Int)

theorem integer_eq (w : Nat) (s : Bool) {v : Nat} (x : BitVec v) : integer w (name s) x =
    if nan x then none else if number s (sat w s (toInt w 0 x)) = toInt w 0 x then some (sat w s (toInt w 0 x))
    else none := by
  cases s <;> cases h : nan x <;> simp [integer, name, number, h]

/-- 29C05: each defined ordinary result is the saturating result. -/
theorem integer_saturating {v w : Nat} {s : Bool} {x : BitVec v} {y : BitVec w} (h : integer w (name s) x = some y) :
    saturatingInteger w s x = y := by
  rw [integer_eq] at h
  cases n : nan x with
  | true => simp [n] at h
  | false =>
    simp only [n, Bool.false_eq_true, ite_false] at h
    split at h
    · simpa [saturatingInteger, n] using h
    · cases h

/-- `Binary32.decodeInt` is the truncation of each finite binary32 value. -/
theorem decodeInt_eq (v : Nat) (x : BitVec 32) (fin : Binary32.magnitude x < 255 * Binary32.unit) :
    Binary32.decodeInt x = toInt v 0 x := by
  have m : magnitude x = Binary32.magnitude x := rfl
  have i : inf x = false := by
    rw [inf, m]; simp only [beq_eq_false_iff_ne, ne_eq]
    rw [show infinity 32 = 255 * 2 ^ 23 by decide +kernel]
    unfold Binary32.unit at fin; omega
  have sg : (x.toNat < Binary32.sign) ↔ x.msb = false := by
    rw [BitVec.msb_eq_decide]; simp [Binary32.sign]
  have rq : ∀ a b, roundQuotient 0 x.msb a b = a / b := fun a b => by simp [roundQuotient]
  have q : units x / scale 32 = if Binary32.magnitude x < 127 * Binary32.unit then 0
      else Binary32.scaled (Binary32.magnitude x) / Binary32.unit := by
    rw [show scale 32 = 2 ^ 149 by decide +kernel, units, m, show hidden 32 = 2 ^ 23 from rfl]
    unfold Binary32.scaled Binary32.unit
    generalize Binary32.magnitude x = a
    have r : a % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    by_cases s : a < 2 ^ 23
    · rw [ite_eq_left s, ite_eq_left (by omega)]
      exact Nat.div_eq_of_lt (Nat.lt_trans s (by decide +kernel))
    · rw [ite_eq_right s, Nat.shiftLeft_eq]
      by_cases l : a < 127 * 2 ^ 23
      · rw [ite_eq_left l]
        apply Nat.div_eq_of_lt
        calc (2 ^ 23 + a % 2 ^ 23) * 2 ^ (a / 2 ^ 23 - 1) < 2 ^ 24 * 2 ^ (a / 2 ^ 23 - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          _ ≤ 2 ^ 24 * 2 ^ 125 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ = 2 ^ 149 := by decide +kernel
      · rw [ite_eq_right l, show a / 2 ^ 23 - 1 = (a / 2 ^ 23 - 127) + 126 by omega, Nat.pow_add, ← Nat.mul_assoc,
          show (2 : Nat) ^ 149 = 2 ^ 23 * 2 ^ 126 by decide +kernel]
        exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)
  simp only [toInt, i, Bool.false_eq_true, ite_false, rq, q, signed, Binary32.decodeInt, sg]
  cases x.msb <;> simp

/-- `truncateFP` has a separate path for 32 bits. It is the same function. -/
theorem truncate_eq {v w : Nat} (s : Bool) (x : BitVec v) : truncateFP (w := w) s (.val x) =
    match integer w (name s) x with
    | none => .poison
    | some y => .val y := by
  unfold truncateFP
  split
  · next hv =>
    subst hv
    split
    · next hw =>
      subst hw
      have ne : 255 * Binary32.unit = infinity 32 := by decide +kernel
      have m : magnitude x = Binary32.magnitude x := rfl
      simp only [Binary32.toInteger, integer_eq]
      by_cases fin : Binary32.magnitude x < 255 * Binary32.unit
      · have n : nan x = false := by rw [nan_iff, m]; simp; omega
        rw [decodeInt_eq 32 x fin]
        generalize toInt 32 0 x = i
        simp only [fin, n, true_and, Bool.false_eq_true, ite_false]
        cases s
        · by_cases r : 0 ≤ i ∧ i < 4294967296
          · have e : sat 32 false i = BitVec.ofInt 32 i := by simp only [sat]; congr 1; simp; omega
            have k : number false (BitVec.ofInt 32 i) = i := by
              simp only [number, Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]; omega
            simp [r, e, k]
          · have k : ¬ number false (sat 32 false i) = i := by
              have := (sat 32 false i).isLt
              simp only [number, Bool.false_eq_true, ite_false]; omega
            simp [k]; omega
        · by_cases r : -2147483648 ≤ i ∧ i < 2147483648
          · have e : sat 32 true i = BitVec.ofInt 32 i := by simp only [sat]; congr 1; simp; omega
            have k : number true (BitVec.ofInt 32 i) = i := by
              simp only [number, ite_true, BitVec.toInt_ofInt]
              exact Int.bmod_eq_of_le (by omega) (by omega)
            simp [r, e, k]
          · have k : ¬ number true (sat 32 true i) = i := by
              have a := BitVec.toInt_lt (x := sat 32 true i)
              have b := BitVec.le_toInt (x := sat 32 true i)
              simp only [number, ite_true]; omega
            simp [k]; omega
      · simp only [fin, false_and, ite_false]
        by_cases n : nan x = true
        · simp [n]
        · have i : inf x = true := by
            rw [nan_iff, m] at n; rw [inf, m]
            simp at n ⊢; omega
          have big : ¬ number s (sat 32 s (toInt 32 0 x)) = toInt 32 0 x := by
            have v : toInt 32 0 x = if x.msb then -4294967296 else 4294967296 := by
              simp only [toInt, i, ite_true, signed]; cases x.msb <;> rfl
            generalize sat 32 s (toInt 32 0 x) = z
            have h1 := z.isLt
            have h2 := BitVec.toInt_lt (x := z)
            have h3 := BitVec.le_toInt (x := z)
            rw [v]; unfold number
            cases s <;> cases x.msb <;> simp <;> omega
          simp [n, big]
    · unfold truncateFP.generic name; rfl
  · unfold truncateFP.generic name; rfl

/-- Apply saturation to a register value in a complete program, including poison. -/
theorem saturateValue {v w : Nat} (s : Bool) (x : Value v) :
    Refines (truncateFP (w := w) s x) (match x with
      | .poison => .poison
      | .val y => .val (saturatingInteger w s y)) := by
  cases x with
  | poison => rw [truncateFP_poison]; trivial
  | val x =>
    rw [truncate_eq]
    cases h : integer w (name s) x with
    | none => trivial
    | some y => simp only [integer_saturating h]; exact .refl _

/-- 29C05: the saturating conversion refines the ordinary one. The converse is false. -/
theorem saturate (e : Env) (s : Bool) {v w : Nat} (x : Expr v) :
    Refines ((Expr.fromFP s x : Expr w).eval e) ((Expr.fromFPSat s x : Expr w).eval e) := by
  exact saturateValue s (x.eval e)

/-! ## 29C06 and 29C07: an integer without rounding -/

/-- The significand of the format of width `f` holds each integer up to this one. -/
def exactLimit (f : Nat) : Nat := 2 ^ (fraction f + 1)

theorem exact_fits {f n S : Nat} (h : n ≤ exactLimit f) : Fits f (n * 2 ^ S) := by
  rcases Nat.lt_or_eq_of_le h with l | l
  · exact fits_scaled S (by rw [hidden, ← Nat.pow_succ']; exact l)
  · subst l
    rw [exactLimit, ← Nat.pow_add, ← Nat.one_mul (2 ^ _)]
    exact fits_scaled _ (by have := hidden_pos f; omega)

theorem exact_pattern {f n S : Nat} (h : n ≤ exactLimit f) (sc : scale f = 2 ^ S)
    (room : (S + 3) * hidden f ≤ infinity f) : pattern f (n * scale f) < infinity f := by
  rw [sc]
  have lt : n * 2 ^ S < 2 ^ (fraction f + 2 + S) := by
    rw [Nat.pow_add]
    refine Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt h ?_) (Nat.two_pow_pos _)
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  refine Nat.lt_of_lt_of_le (pattern_lt (exact_fits h) lt) (Nat.le_trans (Nat.mul_le_mul_right _ ?_) room)
  omega

private theorem exact_parts {f : Nat} (hf : f = 16 ∨ f = 32 ∨ f = 64) {i : Int}
    (h : i.natAbs ≤ exactLimit f) :
    nan (fromInteger f i) = false ∧ inf (fromInteger f i) = false ∧
    (fromInteger f i).msb = decide (i < 0) ∧ units (fromInteger f i) = i.natAbs * scale f := by
  have ⟨S, sc, room, fp⟩ : ∃ S, scale f = 2 ^ S ∧ (S + 3) * hidden f ≤ infinity f ∧ 0 < f := by
    rcases hf with rfl | rfl | rfl
    · exact ⟨24, by decide +kernel⟩
    · exact ⟨149, by decide +kernel⟩
    · exact ⟨1074, by decide +kernel⟩
  have fit : Fits f (i.natAbs * scale f) := by rw [sc]; exact exact_fits h
  have lt := exact_pattern h sc room
  have e : fromInteger f i = withSign (decide (i < 0)) (pattern f (i.natAbs * scale f)) := by
    have p := pack_fits (decide (i < 0)) (b := 1) (by decide) fit lt
    rw [Nat.mul_one] at p
    rw [fromInteger_eq hf, p]
  have m := withSign_magnitude fp (decide (i < 0)) (infinity_lt f lt)
  have n : inf (withSign (decide (i < 0)) (pattern f (i.natAbs * scale f)) : BitVec f) = false := by
    rw [inf, m]; simp; omega
  rw [e]
  refine ⟨by rw [nan_iff, m]; simp; omega, ?_⟩
  exact ⟨n, withSign_msb fp _ (infinity_lt f lt), units_pattern fp _ fit lt⟩

/-- 29C06: each integer up to the limit has an exact value, and truncation gives it back. -/
theorem exact_integer {f : Nat} (hf : f = 16 ∨ f = 32 ∨ f = 64) {i : Int} (h : i.natAbs ≤ exactLimit f) (v : Nat) :
    nan (fromInteger f i) = false ∧ toInt v 0 (fromInteger f i) = i := by
  obtain ⟨nn, fin, sign, mag⟩ := exact_parts hf h
  have top : 0 < scale f := by rcases hf with rfl | rfl | rfl <;> decide +kernel
  refine ⟨nn, ?_⟩
  rw [toInt, fin, sign, mag]
  simp only [roundQuotient, Nat.mul_div_cancel _ top, Nat.mul_mod_left, signed, Bool.false_eq_true, ite_false]
  by_cases z : i < 0 <;> simp [z] <;> omega

theorem sat_number (s : Bool) {v : Nat} (x : BitVec v) : sat v s (number s x) = x := by
  by_cases z : v = 0
  · subst z; exact Subsingleton.elim _ _
  have q : (2 : Int) ^ (v - 1) = ((2 ^ (v - 1) : Nat) : Int) := by simp
  have two := two_top (Nat.pos_of_ne_zero z)
  cases s
  · have l := x.isLt
    have : sat v false (number false x) = BitVec.ofInt v (x.toNat : Int) := by
      simp only [sat, number, Bool.false_eq_true, ite_false, q]; congr 1; omega
    rw [this]; simp
  · have a := BitVec.toInt_lt (x := x)
    have b := BitVec.le_toInt (x := x)
    have : sat v true (number true x) = BitVec.ofInt v x.toInt := by
      simp only [sat, number, ite_true]; congr 1; omega
    rw [this]; simp

private theorem finite_integer {v w : Nat} (pos : 0 < w) (s : Bool) (x : BitVec v) (y : BitVec w)
    (h : number s y = toInt w 0 x) : inf x = false := by
  cases hi : inf x with
  | false => rfl
  | true =>
    have hu := y.isLt
    have hl := BitVec.le_toInt (x := y)
    have hs := BitVec.toInt_lt (x := y)
    have hp := Nat.two_pow_pos w
    have hw := two_top pos
    have cast : ∀ n : Nat, (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by simp
    rw [cast] at hl hs
    cases s <;> cases hx : x.msb <;> simp only [number, toInt, hi, signed, hx, ite_true,
      Bool.false_eq_true, ite_false] at h <;> omega

/-- Widening the integer result preserves every defined conversion. The old
    ANYEXT may choose the sign or zero extension of that narrow result. -/
theorem widen_integer {v w f : Nat} (pos : 0 < v) (le : v ≤ w) (s : Bool) (a : Value f) :
    Refines (resizeVal s (truncateFP (w := v) s a)) (truncateFP (w := w) s a) := by
  cases a with
  | poison => rw [truncateFP_poison]; trivial
  | val x =>
    rw [truncate_eq, truncate_eq, integer_eq, integer_eq]
    cases hn : nan x
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : number s (sat v s (toInt v 0 x)) = toInt v 0 x
      · rw [ite_eq_left h]
        let y := sat v s (toInt v 0 x)
        let z := if s then y.signExtend w else y.setWidth w
        have ext : number s z = number s y := by
          cases s <;> simp [number, z, BitVec.toInt_signExtend_of_le le, BitVec.toNat_setWidth_of_le le]
        have fin := finite_integer pos s x y h
        have eq : number s z = toInt w 0 x := by
          rw [ext, show number s y = toInt v 0 x from h]
          simp [toInt, fin]
        have hz : sat w s (toInt w 0 x) = z := by rw [← eq, sat_number]
        rw [hz, ite_eq_left eq]
        exact Refines.refl _
      · rw [ite_eq_right h]; trivial
    · trivial

/-- Truncating the widened result preserves all bits of the original integer. -/
theorem truncate_widened {v w f : Nat} (pos : 0 < v) (le : v ≤ w) (s : Bool) (a : Value f) :
    Refines (truncateFP (w := v) s a) (resizeVal false (truncateFP (w := w) s a)) := by
  have h := mono1 (f := resizeVal (w := v) false) rfl (widen_integer pos le s a)
  have back (x : Value v) : resizeVal false (resizeVal (w := w) s x) = x := by
    cases x with
    | poison => rfl
    | val x =>
      simp only [resizeVal, Bool.false_eq_true, ite_false, Value.val.injEq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases s <;> simp [hi, Nat.lt_of_lt_of_le hi le, BitVec.getElem_signExtend]
  rwa [back] at h

/-- Extending a finite half preserves truncation toward zero, including subnormals. -/
private theorem half_value (x : BitVec 16) (fin : magnitude x < infinity 16) (w : Nat) :
    nan (resize 32 x) = false ∧ toInt w 0 (resize 32 x) = toInt w 0 x := by
  have sc : scale 32 = 2 ^ 125 * scale 16 := by decide +kernel
  obtain ⟨fit, lt⟩ := widen_fits (v := 32) (b := 41) (d := 125) fin (by decide)
    (by decide +kernel) (by decide +kernel)
  have hi := infinity_lt 32 lt
  have pos : 0 < 32 := by decide
  have i : inf x = false := by rw [inf]; simp; omega
  rw [resize_fits sc fin fit lt]
  constructor
  · rw [nan_iff, withSign_magnitude pos _ hi]; exact decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt lt))
  · have rq : ∀ a b, roundQuotient 0 x.msb a b = a / b := fun a b => by simp [roundQuotient]
    rw [toInt, toInt, withSign_msb pos _ hi, units_pattern pos _ fit lt, i, inf, withSign_magnitude pos _ hi]
    simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt), Bool.false_eq_true, ite_false, rq, sc]
    rw [Nat.mul_comm (2 ^ 125), Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

theorem extend_half {w : Nat} (pos : 0 < w) (s : Bool) (env : FPEnv) (n : Nat) (a : Value 16) :
    Refines (truncateFP (w := w) s a)
      (truncateFP s (siteValue 32 (castRun env .half .single) n a)) := by
  cases a with
  | poison => rw [truncateFP_poison]; trivial
  | val x =>
    rw [truncate_eq, integer_eq]
    cases hn : nan x
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : number s (sat w s (toInt w 0 x)) = toInt w 0 x
      · rw [ite_eq_left h]
        have i := finite_integer pos s x _ h
        have fin : magnitude x < infinity 16 := by
          rw [nan_iff] at hn
          rw [inf] at i
          simp at hn i
          omega
        obtain ⟨ny, eq⟩ := half_value x fin w
        have cv : castValue .half .single x.toNat = (resize 32 x).toNat := by
          rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]
          change (resize 32 (BitVec.ofNat 16 x.toNat)).toNat = _
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [siteValue, castRun_value ((nan_half x).symm.trans hn), cv, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, truncate_eq, integer_eq, ny, eq, ite_eq_left h]
        exact Refines.refl _
      · rw [ite_eq_right h]; trivial
    · trivial

/-- A defined conversion of half to i64 always fits the i32 intermediate. -/
theorem narrow_half (s : Bool) (a : Value 16) :
    Refines (truncateFP (w := 64) s a) (resizeVal s (truncateFP (w := 32) s a)) := by
  have rev := widen_integer (v := 32) (w := 64) (by decide) (by decide) s a
  cases a with
  | poison => rw [truncateFP_poison]; trivial
  | val x =>
    cases h : truncateFP (w := 32) s (.val x) with
    | val y =>
      rw [h] at rev
      cases hz : truncateFP (w := 64) s (.val x) <;> rw [hz] at rev <;> simp [resizeVal, Refines] at rev ⊢
      exact rev.symm
    | poison =>
      rw [truncate_eq, integer_eq]
      cases hn : nan x
      · simp only [Bool.false_eq_true, ite_false]
        by_cases k : number s (sat 64 s (toInt 64 0 x)) = toInt 64 0 x
        · have i := finite_integer (by decide) s x _ k
          have fin : magnitude x < infinity 16 := by
            rw [nan_iff] at hn
            rw [inf] at i
            simp at hn i
            omega
          have lim := units_lt (b := 41) fin (by decide +kernel)
          have eq (w : Nat) : toInt w 0 x = signed x.msb (units x / 16777216) := by
            simp [toInt, i, roundQuotient, show scale 16 = 16777216 by decide +kernel]
          have lo : s = false → 0 ≤ toInt 64 0 x := by
            intro hs
            subst s
            rw [← k]
            simp [number]
          have keep : number s (sat 32 s (toInt 32 0 x)) = toInt 32 0 x := by
            rw [eq] at lo ⊢
            have bound : units x / 16777216 < 131072 := by omega
            generalize units x / 16777216 = q at *
            have round : number s (BitVec.ofInt 32 (signed x.msb q)) = signed x.msb q := by
              cases s
              · have h0 := lo rfl
                have h1 : signed x.msb q < 4294967296 := by cases x.msb <;> simp [signed] <;> omega
                simp only [number, Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]
                omega
              · simp only [number, ite_true, BitVec.toInt_ofInt]
                apply Int.bmod_eq_of_le <;> cases x.msb <;> simp [signed] <;> omega
            exact (congrArg (number s) ((congrArg (sat 32 s) round.symm).trans (sat_number s _))).trans round
          rw [truncate_eq, integer_eq, hn, ite_eq_left keep] at h
          contradiction
        · rw [ite_eq_right k]; trivial
      · trivial

/-- The conversion back to an integer, with or without saturation. -/
def back (sat s : Bool) {f v : Nat} (x : Expr f) : Expr v := if sat then .fromFPSat s x else .fromFP s x

/-- 29C07, the interface for an integer fact: the magnitude of `x` is at most the limit of the format.

`trip_width` and `trip_masked` get it from the width of the integer and from the mask of a G_AND. `boundFact` gets it from an
equation or a premise of a local statement, so from the facts of region_facts.py. There is no second known-bits analysis. -/
theorem trip_bounded (e : Env) (sat s : Bool) {f v : Nat} (x : Expr v) (hf : f = 16 ∨ f = 32 ∨ f = 64)
    (fact : ∀ y, x.eval e = .val y → (number s y).natAbs ≤ exactLimit f) :
    (back sat s (.toFP s x : Expr f) : Expr v).eval e = x.eval e := by
  cases h : x.eval e with
  | poison => cases sat <;> simp [back, Expr.eval, h, convert, truncateFP_poison]
  | val y =>
    obtain ⟨n, i⟩ := exact_integer hf (fact y h) v
    have c : (if s then y.toInt else (y.toNat : Int)) = number s y := rfl
    cases sat <;>
      simp only [back, Bool.false_eq_true, ite_false, ite_true, Expr.eval, h, convert, c, truncate_eq, integer_eq,
        saturatingInteger, n, i, sat_number]

/-- The width of an integer bounds its magnitude. -/
theorem width_fact (s : Bool) {v k : Nat} (y : BitVec v) (small : v ≤ k + s.toNat) : (number s y).natAbs ≤ 2 ^ k := by
  cases s
  · refine Nat.le_trans (Nat.le_of_lt ?_) (Nat.pow_le_pow_right (by decide) small)
    simp only [number, Bool.false_eq_true, ite_false, Int.natAbs_natCast]
    exact y.isLt
  · have a := BitVec.toInt_lt (x := y)
    have b := BitVec.le_toInt (x := y)
    have q : (2 : Int) ^ (v - 1) = ((2 ^ (v - 1) : Nat) : Int) := by simp
    refine Nat.le_trans (m := 2 ^ (v - 1)) ?_ (Nat.pow_le_pow_right (by decide) (by simp at small; omega))
    simp only [number, ite_true]; omega

/-- The set bit of a signed i1 denotes -1. A poison condition stays poison. -/
theorem convert_bit {w : Nat} (s : Bool) (a : Value 1) :
    convert (w := w) s a = choose a (convert s (.val 1#1)) (convert s (.val 0#1)) := by
  cases a with
  | poison => rfl
  | val x =>
    have : x = 0 ∨ x = 1 := (by decide +kernel : ∀ y : BitVec 1, y = 0 ∨ y = 1) x
    rcases this with rfl | rfl <;> rfl

theorem mask_integer {w : Nat} (a : Value w) (m : BitVec w)
    (h : m = (BitVec.allOnes (m.toNat + 1).log2).setWidth w) :
    strict (fun x y => x &&& y) a (.val m) =
      resizeVal false (resizeVal (w := (m.toNat + 1).log2) false a) := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [strict, resizeVal, Bool.false_eq_true, ite_false, Value.val.injEq]
    generalize (m.toNat + 1).log2 = n at *
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, Bool.and_comm]

private theorem via_single {i : Int} (small : i.natAbs ≤ exactLimit 32) :
    resize 16 (fromInteger 32 i) = fromInteger 16 i := by
  obtain ⟨nn, fin, sign, mag⟩ := exact_parts (by decide) small
  rw [resize, nn, fin, sign, mag, fromInteger_eq (w := 16) (by decide)]
  simp only [Bool.false_eq_true, ite_false]
  apply BitVec.eq_of_toNat_eq
  have eq (s : Bool) (a b : Nat) : (pack 16 1 s a b).1.toNat = FPFormat.half.round s a b :=
    pack_round (f := .half) (by decide) s a b
  rw [eq, eq]
  rw [Nat.mul_right_comm]
  have r := round_scale .half (decide (i < 0)) (i.natAbs * scale 16) 1
    (show 0 < scale 32 by decide +kernel)
  rw [Nat.one_mul] at r
  exact r

/-- Legalize through binary32 only when every input is exact in the intermediate format.
    The final rounding to binary16 may overflow. -/
theorem integer_half {v : Nat} (s : Bool) (small : v ≤ 24 + s.toNat) (env : FPEnv) (n : Nat) (a : Value v) :
    siteValue 16 (castRun env .single .half) n (convert (w := 32) s a) = convert s a := by
  cases a with
  | poison => rfl
  | val x =>
    have le : (number s x).natAbs ≤ exactLimit 32 := width_fact s x small
    have nn := (exact_parts (by decide) le).1
    have cv (y : BitVec 32) : castValue .single .half y.toNat = (resize 16 y).toNat := by
      rw [castValue, ite_eq_right (by decide), ite_eq_right (by decide)]
      change (resize 16 (BitVec.ofNat 32 y.toNat)).toNat = _
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change siteValue 16 _ _ (.val (fromInteger 32 (number s x))) = .val (fromInteger 16 (number s x))
    rw [siteValue, castRun_value ((nan_single _).symm.trans nn), cv, via_single le,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- So does the mask of a G_AND. For a signed integer the mask must also clear the sign bit. -/
theorem mask_fact (e : Env) (s : Bool) {v : Nat} (x : Expr v) (m : BitVec v) (sign : s = false ∨ 2 * m.toNat < 2 ^ v)
    (y : BitVec v) (h : (Expr.bin .and x (.lit m)).eval e = .val y) : (number s y).natAbs ≤ m.toNat := by
  have le : y.toNat ≤ m.toNat := by
    simp only [Expr.eval, Op.eval] at h
    cases k : x.eval e with
    | poison => rw [k] at h; cases h
    | val z =>
      rw [k] at h
      simp only [band, strict, Value.val.injEq] at h
      rw [← h, BitVec.toNat_and]; exact Nat.and_le_right
  rcases sign with rfl | l
  · simpa [number] using le
  · have : y.toInt = y.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
    cases s <;> simp [number, this] <;> exact le

/-- The width of the integer is the fact. -/
theorem trip_width (e : Env) (sat s : Bool) {f v : Nat} (x : Expr v) (hf : f = 16 ∨ f = 32 ∨ f = 64)
    (small : v ≤ fraction f + 1 + s.toNat) : (back sat s (.toFP s x : Expr f) : Expr v).eval e = x.eval e :=
  trip_bounded e sat s x hf fun y _ => width_fact s y small

/-- The mask of a G_AND is the fact. -/
theorem trip_masked (e : Env) (sat s : Bool) {f v : Nat} (x : Expr v) (m : BitVec v) (hf : f = 16 ∨ f = 32 ∨ f = 64)
    (small : m.toNat ≤ exactLimit f) (sign : s = false ∨ 2 * m.toNat < 2 ^ v) :
    (back sat s (.toFP s (.bin .and x (.lit m)) : Expr f) : Expr v).eval e = (Expr.bin .and x (.lit m)).eval e :=
  trip_bounded e sat s _ hf fun y h => Nat.le_trans (mask_fact e s x m sign y h) small

/-! ### The bound from the equations of a local statement

A fact of Phase 2.7 is an equation or a premise in the local statement (GMIR/Facts.lean). `roundTrip` evaluates the statement
on defined operands, and then one of these four equations removes the round trip. `boundFact` proves its bound from the value
of the integer. So the bound of `x` has no second analysis: a mask, a shift, an extension or a premise is in the value. -/

section Values
variable {v : Nat} (f : Nat) (hf : f = 16 ∨ f = 32 ∨ f = 64) (y : BitVec v)

include hf in
theorem value_of (s : Bool) (h : (number s y).natAbs ≤ exactLimit f) :
    truncateFP s (.val (fromInteger f (number s y))) = .val y ∧ saturatingInteger v s (fromInteger f (number s y)) = y := by
  obtain ⟨n, i⟩ := exact_integer hf h v
  simp only [truncate_eq, integer_eq, saturatingInteger, n, i, sat_number, Bool.false_eq_true, ite_false, ite_true, and_self]

include hf in
theorem trip_ui (h : y.toNat ≤ exactLimit f) : truncateFP false (.val (fromInteger f (y.toNat : Int))) = .val y :=
  (value_of f hf y false (by simpa [number] using h)).1

include hf in
theorem trip_ui_sat (h : y.toNat ≤ exactLimit f) : saturatingInteger v false (fromInteger f (y.toNat : Int)) = y :=
  (value_of f hf y false (by simpa [number] using h)).2

include hf in
theorem trip_si (h : y.toInt.natAbs ≤ exactLimit f) : truncateFP true (.val (fromInteger f y.toInt)) = .val y :=
  (value_of f hf y true (by simpa [number] using h)).1

include hf in
theorem trip_si_sat (h : y.toInt.natAbs ≤ exactLimit f) : saturatingInteger v true (fromInteger f y.toInt) = y :=
  (value_of f hf y true (by simpa [number] using h)).2

end Values

theorem convert_val (s : Bool) {v w : Nat} (x : BitVec v) :
    (convert s (.val x) : Value w) = .val (fromInteger w (if s then x.toInt else (x.toNat : Int))) := rfl
theorem convert_poison (s : Bool) {v w : Nat} : (convert s (.poison : Value v) : Value w) = .poison := rfl

theorem exactLimit_half : exactLimit 16 = 2048 := by decide +kernel
theorem exactLimit_single : exactLimit 32 = 16777216 := by decide +kernel
theorem exactLimit_double : exactLimit 64 = 9007199254740992 := by decide +kernel

theorem and_le {w : Nat} (x m : BitVec w) (n : Nat) (h : m.toNat ≤ n) : (x &&& m).toNat ≤ n := by
  rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right h
theorem le_and {w : Nat} (x m : BitVec w) (n : Nat) (h : m.toNat ≤ n) : (m &&& x).toNat ≤ n := by
  rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_left h
theorem lshr_le {w : Nat} (x : BitVec w) (k n : Nat) (h : (2 ^ w - 1) / 2 ^ k ≤ n) : (x >>> k).toNat ≤ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.le_trans (Nat.div_le_div_right (by have := x.isLt; omega)) h
theorem zext_le {w v : Nat} (x : BitVec w) (n : Nat) (h : 2 ^ w - 1 ≤ n) : (x.setWidth v).toNat ≤ n := by
  rw [BitVec.toNat_setWidth]; exact Nat.le_trans (Nat.mod_le _ _) (by have := x.isLt; omega)

/-- A signed value with a clear sign bit is its unsigned value. -/
theorem signed_le {w n : Nat} (x : BitVec w) (h : x.toNat ≤ n) (sign : 2 * n < 2 ^ w) : x.toInt.natAbs ≤ n := by
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; simpa using h

theorem signed_width_le {w n : Nat} (x : BitVec w) (h : 2 ^ (w - 1) ≤ n) : x.toInt.natAbs ≤ n := by
  have a := BitVec.toInt_lt (x := x)
  have b := BitVec.le_toInt (x := x)
  have q : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by simp
  omega

theorem sext_le {w v n : Nat} (x : BitVec w) (le : w ≤ v) (h : 2 ^ (w - 1) ≤ n) : (x.signExtend v).toInt.natAbs ≤ n := by
  rw [BitVec.toInt_signExtend_of_le le]
  exact signed_width_le x h

/-- The bound of one round trip, from the value or from a premise. -/
macro "boundFact" : tactic => `(tactic| (
  try simp only [exactLimit_half, exactLimit_single, exactLimit_double]
  first
  | exact Nat.le_trans (Nat.le_of_lt (BitVec.isLt _)) (by decide)
  | exact signed_width_le _ (by decide)
  | exact and_le _ _ _ (by decide)
  | exact le_and _ _ _ (by decide)
  | exact lshr_le _ _ _ (by decide)
  | exact zext_le _ _ (by decide)
  | exact sext_le _ (by decide) (by decide)
  | exact Nat.le_trans (signed_le _ (and_le _ _ _ (Nat.le_refl _)) (by decide)) (by decide)
  | exact Nat.le_trans (signed_le _ (lshr_le _ _ _ (Nat.le_refl _)) (by decide)) (by decide)
  | exact Nat.le_trans (signed_le _ (zext_le _ _ (Nat.le_refl _)) (by decide)) (by decide)
  | (simp only [FactFolds.ult_iff, FactFolds.ule_iff, BitVec.reduceToNat] at *; omega)
  | (simp only [FactFolds.ult_iff, FactFolds.ule_iff, BitVec.reduceToNat] at *; exact signed_le _ (by omega) (by decide))
  -- Lean recovers from an error in the last alternative and closes a nested goal with `sorry`. Keep this one last.
  | fail "tactic failed: no bound"))

/-- A binary32 value to bf16 and back to binary32: the instructions of `region_convert.bfloat_steps`. -/
def throughBFloat (x : Expr 32) : Expr 32 :=
  .shl (.resize false (.resize false (.lshr (.bin .add (.bin .add x (.lit 0x7fff#32))
    (.bin .and (.lshr x (.lit 16#32)) (.lit 1#32))) (.lit 16#32) : Expr 32) : Expr 16)) (.lit 16#32)

/-- The significand of bf16 has 8 bits, so it holds each integer up to 256. -/
theorem bfloat_exact {i : Int} (h : i.natAbs ≤ 256) :
    ((((fromInteger 32 i + 0x7fff#32 + ((fromInteger 32 i >>> 16) &&& 1#32)) >>> 16).setWidth 16).setWidth 32 <<< 16 :
      BitVec 32) = fromInteger 32 i := by
  have key : ∀ (n : Fin 257) (s : Bool), ((((fromInteger 32 (if s then -(n.val : Int) else n.val) + 0x7fff#32 +
      ((fromInteger 32 (if s then -(n.val : Int) else n.val) >>> 16) &&& 1#32)) >>> 16).setWidth 16).setWidth 32 <<< 16 :
      BitVec 32) = fromInteger 32 (if s then -(n.val : Int) else n.val) := by decide +kernel
  have k := key ⟨i.natAbs, by omega⟩ (decide (i < 0))
  have e : (if decide (i < 0) then -((i.natAbs : Nat) : Int) else (i.natAbs : Nat)) = i := by
    simp only [decide_eq_true_eq]; split <;> omega
  simpa only [e] using k

theorem bfloat_ui {v : Nat} (y : BitVec v) (h : y.toNat ≤ 256) :
    ((((fromInteger 32 (y.toNat : Int) + 0x7fff#32 + ((fromInteger 32 (y.toNat : Int) >>> 16) &&& 1#32)) >>> 16).setWidth 16
      ).setWidth 32 <<< 16 : BitVec 32) = fromInteger 32 (y.toNat : Int) := bfloat_exact (by simpa using h)

theorem bfloat_si {v : Nat} (y : BitVec v) (h : y.toInt.natAbs ≤ 256) :
    ((((fromInteger 32 y.toInt + 0x7fff#32 + ((fromInteger 32 y.toInt >>> 16) &&& 1#32)) >>> 16).setWidth 16
      ).setWidth 32 <<< 16 : BitVec 32) = fromInteger 32 y.toInt := bfloat_exact h

open DivisionFolds FactFolds in
/-- Remove each round trip of an integer with a bound, then close the goals that stay. The strategy `roundTrip`. -/
macro "roundTrips" : tactic => `(tactic| (
  -- No `rfl` and no `trivial` before the rewrites: each of them would compute a conversion.
  all_goals simp only [convert_val, convert_poison, truncateFP_poison, add, sub, band, bor, bxor, requireBit, strict_val,
    DivisionFolds.strict_left, DivisionFolds.strict_right, strict_if_left, strict_if_right, compare_val, compare_left, compare_right, compare_if_left,
    compare_if_right, choose_val, choose_poison, choose_if, resize_val, resize_poison, resize_if, shift_val, shift_left,
    shift_right, shift_if_left, shift_if_right, ofBool_iff, DivisionFolds.refines_poison, refines_if, refines_of_if, BitVec.reduceToNat,
    Nat.reduceLT, Bool.false_eq_true, ite_false, ite_true, if_false, if_true, implies_true, and_true, true_and]
  all_goals repeat' (first | with_reducible (refine ⟨?_, ?_⟩) | with_reducible intro _)
  all_goals try simp (disch := boundFact) only [bfloat_ui, bfloat_si]
  all_goals try simp (disch := boundFact) only [
    trip_ui 16 (.inl rfl), trip_ui 32 (.inr (.inl rfl)), trip_ui 64 (.inr (.inr rfl)),
    trip_ui_sat 16 (.inl rfl), trip_ui_sat 32 (.inr (.inl rfl)), trip_ui_sat 64 (.inr (.inr rfl)),
    trip_si 16 (.inl rfl), trip_si 32 (.inr (.inl rfl)), trip_si 64 (.inr (.inr rfl)),
    trip_si_sat 16 (.inl rfl), trip_si_sat 32 (.inr (.inl rfl)), trip_si_sat 64 (.inr (.inr rfl))]
  all_goals first
    | with_reducible rfl
    -- A conversion that stays has no bound. `proof.prove_batch` reads the message as an open goal.
    | ((first
        | fail_if_success (conv => pattern (fromInteger _ _))
        | fail "tactic failed: a conversion has no bound")
       divisionCases
       all_goals factFold)))

/-- 29C07 for bf16, the interface for an integer fact: the magnitude of `x` is at most 256. -/
theorem trip_bfloat_bounded (e : Env) (sat s : Bool) {v : Nat} (x : Expr v)
    (fact : ∀ y, x.eval e = .val y → (number s y).natAbs ≤ 256) :
    (back sat s (throughBFloat (.toFP s x)) : Expr v).eval e = x.eval e := by
  have same : (throughBFloat (.toFP s x)).eval e = (Expr.toFP s x : Expr 32).eval e := by
    cases h : x.eval e with
    | poison => simp [throughBFloat, Expr.eval, h, convert, Op.eval, add, band, strict, shift, resizeVal]
    | val y =>
      have c : (if s then y.toInt else (y.toNat : Int)) = number s y := rfl
      have k := bfloat_exact (fact y h)
      simp only [throughBFloat, Expr.eval, h, convert, c, Op.eval, add, band, strict, shift, resizeVal]
      simpa using k
  rw [← trip_bounded e sat s (f := 32) x (.inr (.inl rfl)) fun y h => Nat.le_trans (fact y h) (by decide)]
  cases sat <;> simp only [back, Bool.false_eq_true, ite_false, ite_true, Expr.eval, same]

theorem trip_bfloat_width (e : Env) (sat s : Bool) {v : Nat} (x : Expr v) (small : v ≤ 8 + s.toNat) :
    (back sat s (throughBFloat (.toFP s x)) : Expr v).eval e = x.eval e :=
  trip_bfloat_bounded e sat s x fun y _ => width_fact s y small

theorem trip_bfloat_masked (e : Env) (sat s : Bool) {v : Nat} (x : Expr v) (m : BitVec v) (small : m.toNat ≤ 256)
    (sign : s = false ∨ 2 * m.toNat < 2 ^ v) :
    (back sat s (throughBFloat (.toFP s (.bin .and x (.lit m)))) : Expr v).eval e = (Expr.bin .and x (.lit m)).eval e :=
  trip_bfloat_bounded e sat s _ fun y h => Nat.le_trans (mask_fact e s x m sign y h) small

/-! ## The denormal mode

A denormal mode changes a subnormal operand to a zero, or a subnormal result to a zero. These two theorems say
that it has no effect on a conversion between an integer and floating point. -/

/-- A subnormal operand and a zero give the integer 0. -/
theorem toInt_small {f : Nat} (hf : f = 16 ∨ f = 32 ∨ f = 64) {x : BitVec f} (h : magnitude x < hidden f) (v : Nat) :
    toInt v 0 x = 0 := by
  have ⟨a, b⟩ : hidden f ≤ scale f ∧ hidden f ≤ infinity f := by rcases hf with rfl | rfl | rfl <;> decide +kernel
  have i : inf x = false := by rw [inf]; simp; omega
  simp only [toInt, i, Bool.false_eq_true, ite_false, units, h, ite_true, roundQuotient,
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h a), Bool.and_false, signed]
  cases x.msb <;> rfl

/-- The result for an integer that is not zero is not subnormal. -/
theorem fromInteger_normal {f : Nat} (hf : f = 16 ∨ f = 32 ∨ f = 64) {i : Int} (nz : i ≠ 0) :
    hidden f ≤ magnitude (fromInteger f i) := by
  have ⟨S, sc, le, fp, top⟩ : ∃ S, scale f = 2 ^ S ∧ fraction f + 1 ≤ S ∧ 0 < f ∧ hidden f ≤ infinity f := by
    rcases hf with rfl | rfl | rfl
    · exact ⟨24, by decide +kernel⟩
    · exact ⟨149, by decide +kernel⟩
    · exact ⟨1074, by decide +kernel⟩
  have n : i.natAbs ≠ 0 := by omega
  have l : (i.natAbs * 2 ^ S).log2 = i.natAbs.log2 + S :=
    log2_scaled S (Nat.log2_self_le n) (by rw [← Nat.pow_succ']; exact Nat.lt_log2_self)
  have inf_lt : infinity f < 2 ^ (f - 1) := Nat.sub_lt (Nat.two_pow_pos _) (hidden_pos f)
  rw [fromInteger_eq hf, sc]
  simp only [pack, Nat.div_one, l]
  have ge : hidden f ≤ (i.natAbs.log2 + S - fraction f) * hidden f := Nat.le_mul_of_pos_left _ (by omega)
  split
  · simp only [Nat.reduceBEq, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [withSign_magnitude fp _ inf_lt]; exact top
  · next lt =>
    dsimp only
    rw [withSign_magnitude fp _ (infinity_lt f (by omega))]
    omega

/-! ## The sequences of `region_convert.bfloat_steps` -/

/-- The integer instructions after the conversion to binary32 are `BFloat.round`. -/
theorem bfloatFrom_eq (x : BitVec 32) :
    ((x + 0x7fff#32 + ((x >>> 16) &&& 1#32)) >>> 16).setWidth 16 = BFloat.round x := by
  apply BitVec.eq_of_toNat_eq
  have l := x.isLt
  simp only [BFloat.round, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
  omega

/-- A bf16 value is the upper half of a binary32 value. -/
theorem bfloatTo_eq (x : BitVec 16) : x.setWidth 32 <<< 16 = BitVec.ofNat 32 (x.toNat * 65536) := by
  apply BitVec.eq_of_toNat_eq
  have l := x.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  omega

end GMIR.FPConvert
