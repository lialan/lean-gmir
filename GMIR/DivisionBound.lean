import GMIR.FPReciprocal
import GMIR.FPInteger
import GMIR.FPRound
import GMIR.FPRoundTrip
import GMIR.FPArith
import GMIR.FPArithRules

/-!
The error of the scaled reciprocal in the AMDGPU lowerings of an integer division
(`AMDGPULegalizerInfo::legalizeUnsignedDIV_REM32Impl` and `emitReciprocalU64` in AMDGPULegalizerInfo.cpp).

Each theorem is about each result that `Reciprocal.run` permits, not only about the rounded one.
-/

namespace GMIR
namespace DivisionEstimate
open FloatingFold FPBits
set_option exponentiation.threshold 400

/-- Each significand of 24 bits has a pattern with each exponent. -/
theorem exists_mag (f : FPFormat) (g : Nat) : ∀ {t : Nat}, t ≤ 2 * 2 ^ f.frac → ∃ m, f.magUnits m = t * 2 ^ g := by
  induction g with
  | zero => exact fun le => ⟨0 * 2 ^ f.frac + _, f.magUnits_bits (.inl rfl) le⟩
  | succ g ih =>
    intro t le
    by_cases c : 2 ^ f.frac ≤ t
    · exact ⟨_, f.magUnits_bits (.inr c) le⟩
    · obtain ⟨m, e⟩ := ih (t := 2 * t) (by omega)
      exact ⟨m, by rw [e, Nat.pow_succ]; ac_rfl⟩

/-- No other multiple of the step is nearer to a rounded number. -/
theorem round_step (f : FPFormat) {a b : Nat} (pos : 0 < b) {t : Nat} (g : Nat) (le : t ≤ 2 * 2 ^ f.frac) :
    dist (f.magUnits (f.roundBits false a b) * b) a ≤ dist (t * 2 ^ g * b) a := by
  obtain ⟨m, e⟩ := exists_mag f g le
  rw [← e]
  exact f.round_nearest false pos m

section
variable {V : Nat}

/-- `C` is the reciprocal of `V` in units of `U`, `M` is the product with `2^24 - j`. -/
private theorem grid_upper {j t m : Nat} (hj : j = 2 ∨ j = 4) (lo : 2 ^ 23 < V) (hi : V < 2 ^ 24)
    (up : t * V ≤ 2 ^ 47 + V) (near : ∀ r, r ≤ 2 ^ 24 → dist (m * 2 ^ 24) (t * (2 ^ 24 - j)) ≤ dist (r * 2 ^ 24) (t * (2 ^ 24 - j))) :
    m * (V + (if j = 2 then 0 else 1)) ≤ 2 ^ 47 := by
  have tt : t ≤ 2 ^ 24 := by
    rcases Nat.lt_or_ge (2 ^ 24) t with h | h
    · have := Nat.mul_le_mul (show 2 ^ 24 + 1 ≤ t from h) (show 2 ^ 23 + 1 ≤ V from lo)
      have a : (2 ^ 24 + 1) * (2 ^ 23 + 1) = 2 ^ 47 + 2 ^ 24 + 2 ^ 23 + 1 := by decide
      omega
    · exact h
  have mm : m ≤ 2 ^ 24 := by
    have := near (2 ^ 24) (Nat.le_refl _)
    simp only [dist] at this
    rcases hj with rfl | rfl <;> omega
  by_cases small : m ≤ 2 ^ 23
  · have := Nat.mul_le_mul small (show V + (if j = 2 then 0 else 1) ≤ 2 ^ 24 by split <;> omega)
    omega
  have half := near (m - 1) (by omega)
  simp only [dist] at half
  rcases hj with rfl | rfl
  · have : m + 1 ≤ t := by omega
    have := Nat.mul_le_mul_right V this
    rw [Nat.add_mul] at this
    simp only [ite_true, Nat.add_zero]
    omega
  · simp only [show ¬ 4 = 2 by decide, ite_false]
    have half : 2 ^ 25 * m ≤ (2 ^ 25 - 8) * t + 2 ^ 24 := by omega
    have n := Nat.mul_le_mul_right V half
    have n : 2 ^ 25 * (m * V) ≤ (2 ^ 25 - 8) * (t * V) + 2 ^ 24 * V := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at n; exact n
    rw [Nat.mul_add, Nat.mul_one]
    refine Nat.le_of_not_lt fun no => ?_
    have lin : 2 ^ 50 + 2 ^ 25 ≤ 2 ^ 25 * m + (3 * 2 ^ 24 - 8) * V := by omega
    have sq := Nat.mul_le_mul_right V lin
    rw [Nat.add_mul (2 ^ 25 * m), Nat.mul_assoc, Nat.mul_assoc] at sq
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_lt lo
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_lt hi
    have vv : V * V = (2 ^ 23 + 1) * V + x * V := by rw [← Nat.add_mul]; congr 1; omega
    have xy : x * y + x * V = (2 ^ 24 - 1) * x := by rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
    rw [vv] at sq
    generalize m * V = p at *
    generalize x * V = q at *
    generalize x * y = z at *
    omega

private theorem grid_lower {j t m : Nat} (hj : j ≤ 4) (tt : t ≤ 2 ^ 24) (two : 5 ≤ t)
    (down : 2 ^ 47 ≤ t * V + 2 * V) (near : ∀ r, r ≤ 2 ^ 24 → r * 2 ^ 24 ≤ t * (2 ^ 24 - j) → r ≤ m) :
    2 ^ 47 ≤ m * V + (j + 2) * V := by
  have le : t - j ≤ m := by
    refine near _ (by omega) ?_
    rw [Nat.sub_mul, Nat.mul_sub]
    have := Nat.mul_le_mul_right j tt
    have e : j * 2 ^ 24 = 2 ^ 24 * j := Nat.mul_comm _ _
    omega
  have a := Nat.mul_le_mul_right V (show t ≤ m + j by omega)
  rw [Nat.add_mul] at a ⊢
  omega

theorem dist_mul (x y k : Nat) : dist (x * k) (y * k) = dist x y * k := by
  simp only [dist, Nat.add_mul, Nat.sub_mul]

private theorem floor_lower {j C U P G M : Nat} (hj : j ≤ 4) (pu : 0 < U) (gp : 0 < G) (lo : 2 ^ 23 < V) (hi : V < 2 ^ 24)
    (up : C * V ≤ (2 ^ 47 + V) * U) (down : 2 ^ 47 * U ≤ C * V + V * U) (pg : G = 2 ^ 24 * P * U)
    (near : ∀ r, r ≤ 2 ^ 24 → dist M (C * ((2 ^ 24 - j) * P)) ≤ dist (r * G) (C * ((2 ^ 24 - j) * P))) :
    2 ^ 47 ≤ M / G * V + (j + 2) * V := by
  refine grid_lower (V := V) (t := C / U) (by omega) ?_ ?_ ?_ ?_
  · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pu).2 ?_)
    refine Nat.lt_of_not_le fun h => ?_
    have h := Nat.mul_le_mul h (show 2 ^ 23 + 1 ≤ V from lo)
    have e : (2 ^ 24 + 1) * U * (2 ^ 23 + 1) = (2 ^ 24 + 1) * (2 ^ 23 + 1) * U := by ac_rfl
    have f := Nat.mul_le_mul_right U (Nat.le_of_lt hi)
    rw [Nat.add_mul] at up
    rw [e] at h
    omega
  · refine (Nat.le_div_iff_mul_le pu).2 (Nat.le_of_not_lt fun h => ?_)
    have a := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt hi)
    have b := Nat.mul_le_mul_right U (Nat.le_of_lt hi)
    have e : 5 * U * 2 ^ 24 = 5 * 2 ^ 24 * U := by ac_rfl
    omega
  · refine Nat.le_of_mul_le_mul_right (?_ : _ * U ≤ _ * U) pu
    have a := Nat.lt_div_mul_add (a := C) pu
    have b := Nat.mul_le_mul_right V (Nat.le_of_lt a)
    rw [Nat.add_mul] at b
    have e1 : C / U * V * U = C / U * U * V := by ac_rfl
    have e2 : U * V = V * U := Nat.mul_comm _ _
    rw [Nat.add_mul, e1]
    have e3 : 2 * V * U = V * U + V * U := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  · intro r hr h
    refine (Nat.le_div_iff_mul_le gp).2 ?_
    have n := near r hr
    have a : r * G ≤ C * ((2 ^ 24 - j) * P) := by
      rw [show r * G = r * 2 ^ 24 * (P * U) by rw [pg]; ac_rfl]
      refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
      rw [show C / U * (2 ^ 24 - j) * (P * U) = C / U * U * ((2 ^ 24 - j) * P) by ac_rfl]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    simp only [dist] at n
    omega

/-- The rounded product `C * ((2^24 - j) * 2^s)` for a reciprocal `C` of a number with the significand `V`, which is not a power of two. -/
theorem product_general {c j s u b : Nat} (pos : 0 < b) (hj : j = 2 ∨ j = 4) (lo : 2 ^ 23 < V) (hi : V < 2 ^ 24)
    (up : FPFormat.single.magUnits c * V ≤ (2 ^ 47 + V) * 2 ^ u)
    (down : 2 ^ 47 * 2 ^ u ≤ FPFormat.single.magUnits c * V + V * 2 ^ u) :
    let M := FPFormat.single.magUnits
      (FPFormat.single.roundBits false (FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s) * b) b)
    M * (V + (if j = 2 then 0 else 1)) ≤ 2 ^ 47 * 2 ^ (24 + s + u) ∧
      2 ^ 47 * 2 ^ (24 + s + u) ≤ M * V + (j + 3) * (V * 2 ^ (24 + s + u)) := by
  intro M
  have j4 : j ≤ 4 := by omega
  have pu := Nat.two_pow_pos u
  have ps := Nat.two_pow_pos s
  have pg : 2 ^ (24 + s + u) = 2 ^ 24 * 2 ^ s * 2 ^ u := by rw [Nat.pow_add, Nat.pow_add]
  have gp := Nat.two_pow_pos (24 + s + u)
  have fr : 2 * 2 ^ FPFormat.single.frac = 2 ^ 24 := by decide
  have near : ∀ r g, r ≤ 2 ^ 24 → dist M (FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s)) ≤
      dist (r * 2 ^ g) (FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s)) := by
    intro r g hr
    have h := round_step .single (a := FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s) * b) pos g (fr ▸ hr)
    rw [dist_mul, dist_mul] at h
    exact Nat.le_of_mul_le_mul_right h pos
  have cs := FPFormat.single.magUnits_step c u
  have ms : (∃ t, M = t * 2 ^ (24 + s + u)) ∨ M < 2 ^ 23 * 2 ^ (24 + s + u) :=
    FPFormat.single.magUnits_step _ (24 + s + u)
  rw [show 2 ^ FPFormat.single.frac = 2 ^ 23 from rfl] at cs
  clear_value M
  generalize FPFormat.single.magUnits c = C at *
  have prod : ∀ t, t * 2 ^ u * ((2 ^ 24 - j) * 2 ^ s) = t * (2 ^ 24 - j) * (2 ^ s * 2 ^ u) := fun t => by ac_rfl
  have grid : ∀ r, r * 2 ^ (24 + s + u) = r * 2 ^ 24 * (2 ^ s * 2 ^ u) := fun r => by rw [pg]; ac_rfl
  have psu := Nat.mul_pos ps pu
  replace near := fun r hr => near r (24 + s + u) hr
  generalize 2 ^ (24 + s + u) = G at *
  generalize 2 ^ u = U at *
  generalize 2 ^ s = P at *
  constructor
  · have small : M ≤ 2 ^ 23 * G →
        M * (V + (if j = 2 then 0 else 1)) ≤ 2 ^ 47 * G := by
      intro h
      have := Nat.mul_le_mul h (show V + (if j = 2 then 0 else 1) ≤ 2 ^ 24 by split <;> omega)
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      rw [show 2 ^ 47 = 2 ^ 23 * 2 ^ 24 from rfl]; ac_rfl
    rcases ms with ⟨m, rfl⟩ | lt
    · rcases cs with ⟨t, rfl⟩ | lt
      · have tV : t * V ≤ 2 ^ 47 + V := by
          refine Nat.le_of_mul_le_mul_right (?_ : _ * U ≤ _ * U) pu
          rw [show t * V * U = t * U * V by ac_rfl]; exact up
        have := grid_upper (m := m) hj lo hi tV fun r hr => by
          have h := near r hr
          rw [prod, grid, grid, dist_mul, dist_mul] at h
          exact Nat.le_of_mul_le_mul_right h psu
        have := Nat.mul_le_mul_right (G) this
        rw [show m * G * (V + (if j = 2 then 0 else 1)) =
          m * (V + (if j = 2 then 0 else 1)) * G by ac_rfl]
        exact this
      · apply small
        have h := near (2 ^ 23) (by decide)
        have a : C * ((2 ^ 24 - j) * P) ≤ 2 ^ 23 * G := by
          have := Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.mul_le_mul_right (P) (Nat.sub_le (2 ^ 24) j))
          refine Nat.le_trans this (Nat.le_of_eq ?_)
          rw [pg]; ac_rfl
        simp only [dist] at h
        omega
    · exact small (Nat.le_of_lt lt)
  · have key := floor_lower j4 pu gp lo hi up down pg near
    have a := Nat.mul_le_mul_right G key
    have b := Nat.mul_le_mul_right V (Nat.div_mul_le_self M G)
    have c1 : M / G * V * G = M / G * G * V := by ac_rfl
    have c2 : (j + 2) * V * G = (j + 2) * (V * G) := by ac_rfl
    have c3 : (j + 3) * (V * G) = (j + 2) * (V * G) + V * G := by
      rw [show j + 3 = (j + 2) + 1 from rfl, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_mul, c1, c2] at a
    omega

/-- The same for a power of two. -/
theorem product_power {c j s u b : Nat} (pos : 0 < b) (hj : j = 2 ∨ j = 4)
    (up : FPFormat.single.magUnits c * 2 ^ 23 ≤ (2 ^ 46 + 2 ^ 23) * 2 ^ u)
    (down : 2 ^ 46 * 2 ^ u ≤ FPFormat.single.magUnits c * 2 ^ 23 + 2 ^ 23 * 2 ^ u) :
    let M := FPFormat.single.magUnits
      (FPFormat.single.roundBits false (FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s) * b) b)
    M * (2 ^ 23 + (if j = 2 then 0 else 1)) ≤ 2 ^ 46 * 2 ^ (24 + s + u) ∧
      2 ^ 46 * 2 ^ (24 + s + u) ≤ M * 2 ^ 23 + (j + 1) * (2 ^ 23 * 2 ^ (24 + s + u)) := by
  intro M
  have gp := Nat.two_pow_pos (23 + s + u)
  have g2 : 2 ^ (24 + s + u) = 2 * 2 ^ (23 + s + u) := by rw [← Nat.pow_succ']; congr 1; omega
  have pg : 2 ^ (23 + s + u) = 2 ^ 23 * (2 ^ s * 2 ^ u) := by rw [Nat.pow_add, Nat.pow_add]; ac_rfl
  have fr : 2 * 2 ^ FPFormat.single.frac = 2 ^ 24 := by decide
  have near : ∀ r, r ≤ 2 ^ 24 → dist M (FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s)) ≤
      dist (r * 2 ^ (23 + s + u)) (FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s)) := by
    intro r hr
    have h := round_step .single (a := FPFormat.single.magUnits c * ((2 ^ 24 - j) * 2 ^ s) * b) pos (23 + s + u) (fr ▸ hr)
    rw [dist_mul, dist_mul] at h
    exact Nat.le_of_mul_le_mul_right h pos
  clear_value M
  rw [g2]
  generalize FPFormat.single.magUnits c = C at *
  generalize 2 ^ (23 + s + u) = G at *
  generalize 2 ^ u = U at *
  generalize 2 ^ s = P at *
  have cu : C ≤ (2 ^ 23 + 1) * U := by omega
  have cd : (2 ^ 23 - 1) * U ≤ C := by omega
  have a := Nat.mul_le_mul_right ((2 ^ 24 - j) * P) cu
  have b := Nat.mul_le_mul_right ((2 ^ 24 - j) * P) cd
  have n1 := near (2 ^ 24) (Nat.le_refl _)
  have n2 := near (2 ^ 24 - 2) (by decide)
  have n3 := near (2 ^ 24 - 2 - 2 * j) (by omega)
  have e : ∀ t, t * U * ((2 ^ 24 - j) * P) = t * (2 ^ 24 - j) * (P * U) := fun t => by ac_rfl
  rw [e] at a b
  simp only [dist] at n1 n2 n3
  generalize C * ((2 ^ 24 - j) * P) = A at *
  generalize P * U = Q at *
  subst pg
  rcases hj with rfl | rfl <;> simp only [ite_true, show ¬ 4 = 2 by decide, ite_false] <;> omega
end

open FloatingFold FPBits

/-! ## The pattern of a reciprocal -/

/-- A nonnegative normal number: its significand and its exponent. -/
structure Normal (x : BitVec 32) (V e : Nat) : Prop where
  nat : x.toNat = (e + 1) * 2 ^ 23 + (V - 2 ^ 23)
  lo : 2 ^ 23 ≤ V
  hi : V < 2 ^ 24

theorem units_mag {x : BitVec 32} : units x = FPFormat.single.magUnits (x.toNat % 2 ^ 31) := by
  simp only [units, magnitude, hidden_single, Nat.shiftLeft_eq, FPFormat.magUnits]
  rfl

theorem mag_normal {V e : Nat} (lo : 2 ^ 23 ≤ V) (hi : V < 2 ^ 24) :
    FPFormat.single.magUnits ((e + 1) * 2 ^ 23 + (V - 2 ^ 23)) = V * 2 ^ e := by
  have h : FPFormat.single.magUnits (e * 2 ^ 23 + V) = V * 2 ^ e :=
    FPFormat.single.magUnits_bits (.inr lo) (Nat.le_of_lt hi)
  rw [← h, show (e + 1) * 2 ^ 23 + (V - 2 ^ 23) = e * 2 ^ 23 + V by omega]

theorem Normal.units {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 254) : units x = V * 2 ^ e := by
  rw [units_mag, h.nat, Nat.mod_eq_of_lt (by have := h.hi; omega), mag_normal h.lo h.hi]

theorem nearest_pack {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 254) :
    (Reciprocal.nearest x).toNat = FPFormat.single.round false (2 ^ 149 * 2 ^ 149) (V * 2 ^ e) := by
  have n : nan x = false := by
    rw [FPRound.nan_iff, magnitude, h.nat, infinity_single]
    have := h.hi
    simp only [decide_eq_false_iff_not]
    omega
  have i : inf x = false := by
    rw [inf, magnitude, h.nat, infinity_single, beq_eq_false_iff_ne]
    have := h.hi
    omega
  have z : zero x = false := by
    rw [zero, magnitude, h.nat, beq_eq_false_iff_ne]
    have := h.hi
    omega
  have m : x.msb = false := by
    rw [BitVec.msb_eq_decide, h.nat]
    have := h.hi
    simp only [decide_eq_false_iff_not]
    omega
  have o : nan Reciprocal.one = false ∧ inf Reciprocal.one = false ∧ Reciprocal.one.msb = false ∧
      zero Reciprocal.one = false ∧ units Reciprocal.one = 2 ^ 149 := by decide +kernel
  have p := pack_round (f := .single) (by decide) false (2 ^ 149 * 2 ^ 149) (V * 2 ^ e)
  rw [← p]
  simp only [Reciprocal.nearest, binary, Id.run, n, i, z, m, o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2, h.units top,
    scale_single, Bool.or_false, Bool.false_eq_true, ite_false, ite_true, Bool.and_false, pure,
    show ("FDIV" == "FADD") = false from rfl, show ("FDIV" == "FSUB") = false from rfl,
    show ("FDIV" == "FMUL") = false from rfl, show ("FDIV" == "FDIV") = true from rfl, bne_self_eq_false]
  rfl

/-- The quotient `2^47 / V` of a significand that is not a power of two rounds to a significand below `2^24`. -/
private theorem quotient_size {V : Nat} (lo : 2 ^ 23 < V) (hi : V < 2 ^ 24) :
    2 ^ 23 ≤ 2 ^ 47 / V ∧ 2 ^ 47 / V < 2 ^ 24 - 1 := by
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.mul_le_mul_left (2 ^ 23) (Nat.le_of_lt hi)
    omega
  · rw [Nat.div_lt_iff_lt_mul (by omega)]
    have := Nat.mul_le_mul_left (2 ^ 24 - 1) (show 2 ^ 23 + 1 ≤ V from lo)
    omega

private theorem rounded_quotient {V : Nat} (lo : 2 ^ 23 < V) (hi : V < 2 ^ 24) :
    let q := roundQuotient 1 false (2 ^ 47) V
    2 ^ 23 ≤ q ∧ q < 2 ^ 24 ∧ q * V ≤ 2 ^ 47 + V ∧ 2 ^ 47 ≤ q * V + V := by
  have size := quotient_size lo hi
  have sp := (roundQuotient_spec false (a := 2 ^ 47) (d := V) (by omega)).1
  have dm := Nat.div_add_mod (2 ^ 47) V
  have ml := Nat.mod_lt (2 ^ 47) (show V > 0 by omega)
  generalize roundQuotient 1 false (2 ^ 47) V = q at *
  generalize 2 ^ 47 / V = k at *
  generalize 2 ^ 47 % V = r at *
  have c : k * V = V * k := Nat.mul_comm _ _
  rcases sp with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · refine ⟨size.1, by omega, by omega, by omega⟩
  · dsimp only; rw [Nat.add_mul, Nat.one_mul]; refine ⟨by omega, by omega, by omega, by omega⟩

/-- The steps of the exponent in the reciprocal. -/
def stepOf (V e : Nat) : Nat := if V = 2 ^ 23 then 252 - e else 251 - e

/-- The pattern of the rounded reciprocal: the exponent, and a significand that is nearest. -/
theorem nearest_parts {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 251 ∨ e = 251 ∧ V = 2 ^ 23) :
    ∃ q, (Reciprocal.nearest x).toNat = stepOf V e * 2 ^ 23 + q ∧ 2 ^ 23 ≤ q ∧ q < 2 ^ 24 ∧
      q * 2 ^ stepOf V e * (V * 2 ^ e) ≤ 2 ^ 149 * 2 ^ 149 + 2 ^ stepOf V e * (V * 2 ^ e) ∧
      2 ^ 149 * 2 ^ 149 ≤ q * 2 ^ stepOf V e * (V * 2 ^ e) + 2 ^ stepOf V e * (V * 2 ^ e) := by
  have hv := h.hi
  have lv := h.lo
  have pe := Nat.two_pow_pos e
  rw [nearest_pack h (by omega), FPFormat.round_eq]
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
  have fr : FPFormat.single.frac = 23 := rfl
  have tp : FPFormat.single.top * 2 ^ FPFormat.single.frac = 255 * 2 ^ 23 := by decide
  rw [tp]
  by_cases p : V = 2 ^ 23
  · subst p
    have w : 2 ^ 149 * 2 ^ 149 = 2 ^ 23 * 2 ^ (252 - e) * (2 ^ 23 * 2 ^ e) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have b := FPFormat.single.roundBits_exact false ((252 - e) * 2 ^ 23 + 2 ^ 23) (b := 2 ^ 23 * 2 ^ e) (Nat.mul_pos (by decide) pe)
    have m : FPFormat.single.magUnits ((252 - e) * 2 ^ 23 + 2 ^ 23) = 2 ^ 23 * 2 ^ (252 - e) :=
      FPFormat.single.magUnits_bits (.inr (Nat.le_refl _)) (by decide)
    rw [m, ← w] at b
    rw [b]
    refine ⟨2 ^ 23, ?_, Nat.le_refl _, by decide, ?_, ?_⟩
    · simp only [stepOf, ite_true]; omega
    · simp only [stepOf, ite_true]; rw [← w, ← Nat.pow_add]; exact Nat.le_add_right _ _
    · simp only [stepOf, ite_true]; rw [← w, ← Nat.pow_add]; exact Nat.le_add_right _ _
  · have lo : 2 ^ 23 < V := by omega
    have size := quotient_size lo hv
    have w : 2 ^ 149 * 2 ^ 149 = 2 ^ 47 * 2 ^ (251 - e) * 2 ^ e := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have part := rounded_quotient lo hv
    have pw := Nat.two_pow_pos (251 - e)
    have log : (2 ^ 47 * 2 ^ (251 - e) * 2 ^ e / (V * 2 ^ e)).log2 = 23 + (251 - e) := by
      rw [Nat.mul_div_mul_right _ _ pe, Nat.log2_eq_iff]
      · constructor
        · rw [Nat.le_div_iff_mul_le (by omega), Nat.pow_add, Nat.mul_right_comm]
          exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by omega)).1 size.1)
        · rw [Nat.div_lt_iff_lt_mul (by omega), show 2 ^ (23 + (251 - e) + 1) = 2 ^ 24 * 2 ^ (251 - e) by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega),
            Nat.mul_right_comm]
          refine Nat.mul_lt_mul_of_pos_right ?_ pw
          exact (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
      · refine Nat.ne_of_gt (Nat.div_pos ?_ (by omega))
        have := Nat.mul_le_mul (show V ≤ 2 ^ 47 by omega) (show 1 ≤ 2 ^ (251 - e) from pw)
        omega
    have bits : FPFormat.single.roundBits false (2 ^ 149 * 2 ^ 149) (V * 2 ^ e) =
        (251 - e) * 2 ^ 23 + roundQuotient 1 false (2 ^ 47) V := by
      rw [FPFormat.roundBits, w, log, fr, Nat.add_sub_cancel_left, Nat.shiftLeft_eq]
      congr 1
      rw [Nat.mul_right_comm V, roundQuotient_scale false _ _ pe, roundQuotient_scale false _ _ pw]
    rw [bits]
    generalize roundQuotient 1 false (2 ^ 47) V = q at *
    obtain ⟨ql, qh, near⟩ := part
    have cap : min ((251 - e) * 2 ^ 23 + q) (255 * 2 ^ 23) = (251 - e) * 2 ^ 23 + q := Nat.min_eq_left (by clear w bits; omega)
    have scaled : ∀ t, t * 2 ^ (251 - e) * (V * 2 ^ e) = t * V * (2 ^ (251 - e) * 2 ^ e) := fun t => by ac_rfl
    have whole : 2 ^ 149 * 2 ^ 149 = 2 ^ 47 * (2 ^ (251 - e) * 2 ^ e) := by
      rw [w, Nat.mul_assoc]
    have unit : 2 ^ (251 - e) * (V * 2 ^ e) = V * (2 ^ (251 - e) * 2 ^ e) := by ac_rfl
    have a := Nat.mul_le_mul_right (2 ^ (251 - e) * 2 ^ e) near.1
    have b := Nat.mul_le_mul_right (2 ^ (251 - e) * 2 ^ e) near.2
    rw [Nat.add_mul] at a b
    refine ⟨q, ?_, ql, qh, ?_, ?_⟩
    · simp only [stepOf, p, ite_false]; exact cap
    · simp only [stepOf, p, ite_false]; rw [scaled, whole, unit]; exact a
    · simp only [stepOf, p, ite_false]; rw [scaled, whole, unit]; exact b

theorem ordinary_normal {x : BitVec 32} (h : Reciprocal.ordinary x = true) :
    ∃ V e, Normal x V e ∧ (e < 251 ∨ e = 251 ∧ V = 2 ^ 23) := by
  have h := of_decide_eq_true h
  have h1 : 2 ^ 23 ≤ x.toNat := h.1
  have h2 : x.toNat ≤ 252 * 2 ^ 23 := h.2
  refine ⟨2 ^ 23 + x.toNat % 2 ^ 23, x.toNat / 2 ^ 23 - 1, ⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem Normal.ordinary {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 251) : Reciprocal.ordinary x = true := by
  refine decide_eq_true ⟨?_, ?_⟩
  · have := h.nat
    show 2 ^ 23 ≤ x.toNat
    omega
  · have := h.nat
    have := h.hi
    show x.toNat ≤ 252 * 2 ^ 23
    omega

private theorem abs_bound {a b d : Nat} (h : a - d + (d - a) ≤ b) : a ≤ d + b ∧ d ≤ a + b := by omega

/-- Each permitted result for an ordinary operand: a number without a sign, and its error. -/
theorem permitted {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 251) (n : Nat) :
    ∃ c : BitVec 32, BitVec.ofNat 32 (Reciprocal.run x.toNat n) = c ∧ c.toNat < 2 ^ 31 ∧
      units c * (V * 2 ^ e) ≤ 2 ^ 149 * 2 ^ 149 + 2 ^ stepOf V e * (V * 2 ^ e) ∧
      2 ^ 149 * 2 ^ 149 ≤ units c * (V * 2 ^ e) + 2 ^ stepOf V e * (V * 2 ^ e) := by
  obtain ⟨q, nq, ql, qh, up, down⟩ := nearest_parts h (.inl top)
  have step : stepOf V e ≤ 252 := by unfold stepOf; split <;> omega
  have near : BitVec.ofNat 32 (Reciprocal.nearest x).toNat = Reciprocal.nearest x := by simp
  have value : units (Reciprocal.nearest x) = q * 2 ^ stepOf V e := by
    rw [units_mag, nq, Nat.mod_eq_of_lt (by omega)]
    exact FPFormat.single.magUnits_bits (.inr ql) (Nat.le_of_lt qh)
  have small : (Reciprocal.nearest x).toNat < 2 ^ 31 := by omega
  simp only [Reciprocal.run, BitVec.ofNat_toNat, BitVec.setWidth_eq, h.ordinary top, ite_true]
  split
  · next c =>
    refine ⟨_, rfl, ?_⟩
    have c := c.2
    generalize BitVec.ofNat 32 n = m at c
    simp only [Reciprocal.near, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, scale_single, h.units (show e < 254 by omega)] at c
    have shift : (Reciprocal.nearest x).toNat / 2 ^ 23 - 1 = stepOf V e := by rw [nq]; clear nq up down value c; omega
    rw [shift] at c
    have sign := c.1
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not] at sign
    refine ⟨by omega, ?_⟩
    exact abs_bound c.2
  · exact ⟨_, near, small, by rw [value]; exact up, by rw [value]; exact down⟩

/-- A pattern with less than `2^277` least subnormals is a number. -/
theorem mag_small {p : Nat} (lt : FPFormat.single.magUnits p < 2 ^ 277) : p < 255 * 2 ^ 23 := by
  refine Nat.lt_of_not_le fun h => ?_
  have no : ¬ p < 2 ^ 23 := by omega
  have e : FPFormat.single.magUnits p = (2 ^ 23 + p % 2 ^ 23) * 2 ^ (p / 2 ^ 23 - 1) := ite_eq_right no
  rw [e] at lt
  have a := Nat.mul_le_mul (Nat.le_add_right (2 ^ 23) (p % 2 ^ 23))
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 254 ≤ p / 2 ^ 23 - 1 by omega))
  rw [← Nat.pow_add] at a
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt a)

/-- The rounding of a magnitude up to `2^270` has no overflow. -/
theorem round_finite {a b : Nat} (pos : 0 < b) (le : a ≤ 2 ^ 270 * b) :
    FPFormat.single.roundSign 0 a b = FPFormat.single.roundBits false a b ∧ FPFormat.single.roundBits false a b < 255 * 2 ^ 23 := by
  have h := round_step .single (a := a) pos 270 (t := 1) (by decide)
  rw [Nat.one_mul] at h
  have m : FPFormat.single.magUnits (FPFormat.single.roundBits false a b) ≤ 2 ^ 270 := by
    refine Nat.le_of_mul_le_mul_right (?_ : _ * b ≤ _ * b) pos
    simp only [dist] at h
    omega
  have fin := mag_small (Nat.lt_of_le_of_lt m (Nat.pow_lt_pow_right (by decide) (by decide)))
  refine ⟨?_, fin⟩
  rw [FPFormat.roundSign_eq _ (by decide), FPFormat.round_eq]
  have tp : FPFormat.single.top * 2 ^ FPFormat.single.frac = 255 * 2 ^ 23 := by decide
  rw [tp, show (0 == 1) = false from rfl, Nat.min_eq_left (Nat.le_of_lt fin)]
  simp

/-- The product of two numbers without a sign. -/
theorem product_site (env : FPEnv) {c k : BitVec 32} (hc : c.toNat < 255 * 2 ^ 23) (hk : k.toNat < 255 * 2 ^ 23) (n : Nat)
    (le : units c * units k ≤ 2 ^ 270 * 2 ^ 149) :
    ∃ m : BitVec 32, siteValue₂ 32 (arithRun env .mul .single) n (.val c) (.val k) = .val m ∧ m.toNat < 255 * 2 ^ 23 ∧
      m.toNat = FPFormat.single.roundBits false (units c * units k) (2 ^ 149) := by
  have fin := round_finite (a := units c * units k) (b := 2 ^ 149) (Nat.two_pow_pos _) le
  refine ⟨BitVec.ofNat 32 (FPFormat.single.roundBits false (units c * units k) (2 ^ 149)), ?_, ?_, ?_⟩
  · have num : ∀ x : BitVec 32, x.toNat < 255 * 2 ^ 23 → FPFormat.single.isNaN x.toNat = false ∧
        FPFormat.single.isInf x.toNat = false ∧ FPFormat.single.sign x.toNat = 0 ∧ FPFormat.single.units x.toNat = units x := by
      intro x hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← nan_single, FPRound.nan_iff, magnitude, infinity_single, decide_eq_false_iff_not]; omega
      · simp only [FPFormat.isInf, FPFormat.exponent, FPFormat.top, FPFormat.single, Nat.reducePow, Nat.reduceSub]
        rw [Bool.and_eq_false_iff]
        left
        rw [beq_eq_false_iff_ne]
        omega
      · simp only [FPFormat.sign, FPFormat.single, Nat.reducePow, Nat.reduceSub]; omega
      · rw [units_mag]; exact FPFormat.units_mag (by decide) _
    obtain ⟨n1, i1, s1, u1⟩ := num c hc
    obtain ⟨n2, i2, s2, u2⟩ := num k hk
    have one : FPFormat.single.one = 2 ^ 149 := by decide +kernel
    simp only [siteValue₂, arithRun, n1, n2, i1, i2, s1, s2, u1, u2, FPFormat.arith, Bool.or_false, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_false, one, Nat.add_zero, Nat.zero_mod, fin.1]
  all_goals rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fin.2

/-- The two bounds of the scaled reciprocal. `k` has the value `(2^24 - j) * 2^s`, and `x` is from 1 to `2^64`. -/
theorem scaled {x k : BitVec 32} {V e j s : Nat} (h : Normal x V e) (bot : 126 ≤ e) (top : e < 251) (hj : j = 2 ∨ j = 4)
    (fk : k.toNat < 255 * 2 ^ 23) (uk : units k = (2 ^ 24 - j) * 2 ^ s * 2 ^ 149) (hs : s ≤ 40) (env : FPEnv) (n m : Nat) :
    ∃ r : BitVec 32, siteValue₂ 32 (arithRun env .mul .single) m (siteValue 32 Reciprocal.run n (.val x)) (.val k) = .val r ∧
      r.toNat < 255 * 2 ^ 23 ∧
      units r * ((V + (if j = 2 then 0 else 1)) * 2 ^ e) ≤ 2 ^ 149 * 2 ^ 149 * 2 ^ (24 + s) ∧
      2 ^ 149 * 2 ^ 149 * 2 ^ (24 + s) ≤ units r * (V * 2 ^ e) + (j + 3) * (2 ^ 149 * 2 ^ (150 + s)) := by
  obtain ⟨c, rc, cs, up, down⟩ := permitted h top n
  have lv := h.lo
  have hv := h.hi
  have pe := Nat.two_pow_pos e
  have px : 0 < V * 2 ^ e := Nat.mul_pos (by omega) pe
  have uc : units c ≤ 2 ^ 150 := by
    refine Nat.le_trans (Nat.le_of_mul_le_mul_right (?_ : _ * (V * 2 ^ e) ≤ _ * (V * 2 ^ e)) px)
      (show 2 ^ 149 + 2 ^ 126 ≤ 2 ^ 150 by decide +kernel)
    refine Nat.le_trans up ?_
    rw [Nat.add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
    · have := Nat.mul_le_mul lv (Nat.pow_le_pow_right (show 0 < 2 by decide) bot)
      rwa [← Nat.pow_add] at this
    · unfold stepOf; split <;> omega
  have fc : c.toNat < 255 * 2 ^ 23 := by
    refine mag_small ?_
    rw [units_mag, Nat.mod_eq_of_lt cs] at uc
    exact Nat.lt_of_le_of_lt uc (Nat.pow_lt_pow_right (by decide) (by decide))
  have size : units c * units k ≤ 2 ^ 270 * 2 ^ 149 := by
    rw [uk, ← Nat.mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    refine Nat.le_trans (Nat.mul_le_mul uc (Nat.mul_le_mul (Nat.sub_le _ j) (Nat.pow_le_pow_right (show 0 < 2 by decide) hs))) ?_
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  obtain ⟨r, er, fr, br⟩ := product_site env fc fk m size
  have ur : units r = FPFormat.single.magUnits (FPFormat.single.roundBits false
      (FPFormat.single.magUnits c.toNat * ((2 ^ 24 - j) * 2 ^ s) * 2 ^ 149) (2 ^ 149)) := by
    rw [units_mag, Nat.mod_eq_of_lt (by omega), br, uk, units_mag (x := c), Nat.mod_eq_of_lt cs, ← Nat.mul_assoc]
  rw [units_mag, Nat.mod_eq_of_lt cs] at up down
  refine ⟨r, by rw [siteValue, rc]; exact er, fr, ?_⟩
  rw [ur]
  have back : ∀ M Y : Nat, M * (Y * 2 ^ e) = M * Y * 2 ^ e := fun M Y => (Nat.mul_assoc _ _ _).symm
  by_cases p : V = 2 ^ 23
  · have st : stepOf V e = 252 - e := by rw [stepOf, ite_eq_left p]
    have w : 2 ^ 149 * 2 ^ 149 = 2 ^ 46 * 2 ^ (252 - e) * 2 ^ e := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have w' : 2 ^ 149 * 2 ^ 149 * 2 ^ (24 + s) = 2 ^ 46 * 2 ^ (24 + s + (252 - e)) * 2 ^ e := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have w3 : 2 ^ 149 * 2 ^ (150 + s) = 2 ^ 23 * 2 ^ (24 + s + (252 - e)) * 2 ^ e := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    subst p
    rw [st, w, back] at up down
    have t : 2 ^ (252 - e) * (2 ^ 23 * 2 ^ e) = 2 ^ 23 * 2 ^ (252 - e) * 2 ^ e := by ac_rfl
    rw [t, ← Nat.add_mul] at up down
    have g := product_power (c := c.toNat) (s := s) (u := 252 - e) (Nat.two_pow_pos 149) hj
      (by rw [Nat.add_mul]; exact Nat.le_of_mul_le_mul_right up pe) (Nat.le_of_mul_le_mul_right down pe)
    refine ⟨?_, ?_⟩
    · rw [w', back]; exact Nat.mul_le_mul_right _ g.1
    · rw [w', w3, back, ← Nat.mul_assoc (j + 3), ← Nat.add_mul]
      refine Nat.mul_le_mul_right _ (Nat.le_trans g.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _))
      omega
  · have st : stepOf V e = 251 - e := by rw [stepOf, ite_eq_right p]
    have w : 2 ^ 149 * 2 ^ 149 = 2 ^ 47 * 2 ^ (251 - e) * 2 ^ e := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have w' : 2 ^ 149 * 2 ^ 149 * 2 ^ (24 + s) = 2 ^ 47 * 2 ^ (24 + s + (251 - e)) * 2 ^ e := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have w3 : 2 ^ 149 * 2 ^ (150 + s) = 2 ^ 24 * 2 ^ (24 + s + (251 - e)) * 2 ^ e := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [st, w, back] at up down
    have t : 2 ^ (251 - e) * (V * 2 ^ e) = V * 2 ^ (251 - e) * 2 ^ e := by ac_rfl
    rw [t, ← Nat.add_mul] at up down
    have g := product_general (V := V) (c := c.toNat) (s := s) (u := 251 - e) (Nat.two_pow_pos 149) hj (by omega) hv
      (by rw [Nat.add_mul]; exact Nat.le_of_mul_le_mul_right up pe) (Nat.le_of_mul_le_mul_right down pe)
    refine ⟨?_, ?_⟩
    · rw [w', back]; exact Nat.mul_le_mul_right _ g.1
    · rw [w', w3, back, ← Nat.mul_assoc (j + 3), ← Nat.add_mul]
      refine Nat.mul_le_mul_right _ (Nat.le_trans g.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _))
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt hv)

end DivisionEstimate
end GMIR
