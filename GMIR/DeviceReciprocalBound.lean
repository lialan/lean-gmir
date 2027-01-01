import GMIR.DeviceReciprocal
import GMIR.DivisionEstimate

/-!
Each result of the device is in the set of `Reciprocal.run` (`run_permitted`). So a theorem about each permitted result is also
a theorem about the device.

The proof has three parts. The cubic of each of the 32 intervals differs from the exact quotient by at most one step: the
kernel finds a bound of two polynomials in 8 parts of each interval (`segments`). Each of the 2761 mantissas with a correction
also keeps this limit: the kernel computes each one (`part0` to `part7`). Then the exponent scales the limit.
-/

namespace GMIR
namespace DeviceReciprocal
open FloatingFold DivisionEstimate
set_option exponentiation.threshold 400

/-! ## Bounds of a polynomial -/

def ev : List Int → Int → Int
  | [], _ => 0
  | c :: p, x => c + x * ev p x

/-- `k + (a + t) * q` as a polynomial in `t`. -/
def times (a : Int) : Int → List Int → List Int
  | k, [] => [k]
  | k, x :: q => (k + a * x) :: times a x q

theorem ev_times (a t : Int) : ∀ (q : List Int) (k : Int), ev (times a k q) t = k + (a + t) * ev q t
  | [], k => by simp [times, ev]
  | x :: q, k => by rw [times, ev, ev_times a t q x, ev]; grind

def shift : List Int → Int → List Int
  | [], _ => []
  | c :: p, a => times a c (shift p a)

theorem ev_shift (a t : Int) : ∀ p : List Int, ev (shift p a) t = ev p (a + t)
  | [] => rfl
  | c :: p => by rw [shift, ev_times, ev_shift a t p, ev]

/-- An upper bound from 0 to `h`. -/
def top : List Int → Int → Int
  | [], _ => 0
  | c :: p, h => c + max 0 (h * top p h)

theorem ev_top {t h : Int} (lo : 0 ≤ t) (hi : t ≤ h) : ∀ p : List Int, ev p t ≤ top p h
  | [] => Int.le_refl _
  | c :: p => by
    have a := Int.mul_le_mul_of_nonneg_left (ev_top lo hi p) lo
    rw [ev, top]
    rcases Int.le_total 0 (top p h) with s | s
    · have := Int.mul_le_mul_of_nonneg_right hi s
      omega
    · have := Int.mul_nonpos_of_nonneg_of_nonpos lo s
      omega

/-! ## The cubic is at most one step from the exact quotient -/

section
variable (s : Nat)
def cK : Nat := rcpCoefficients.getD s 0
def cL : Nat := rcpCoefficients.getD (32 + s) 0
def cQ : Nat := rcpCoefficients.getD (64 + s) 0 % 2 ^ 16
def cC : Nat := rcpCoefficients.getD (64 + s) 0 / 2 ^ 16
/-- The value is too large by more than one step. -/
def above : List Int := times ((2 ^ 23 + s * 2 ^ 18 : Nat) : Int) (-2 ^ 103)
  [(cK s * 16 - 31) * 2 ^ 50, -cL s * 2 ^ 36, cQ s * 2 ^ 18, -cC s]
/-- The value is too small by more than one step. -/
def below : List Int := times ((2 ^ 23 + s * 2 ^ 18 : Nat) : Int) (2 ^ 103)
  [-(cK s * 16 + 30) * 2 ^ 50, cL s * 2 ^ 36 + 2 * cQ s * 2 ^ 18, -cQ s * 2 ^ 18 - 2 * cC s, cC s]
end

theorem segments : ∀ s < 32, (cK s ≤ 2 ^ 26 ∧ cL s < 2 ^ 22 ∧ cC s ≤ cQ s) ∧
    ∀ i < 8, top (shift (above s) (i * 2 ^ 15 : Nat)) (2 ^ 15) ≤ 0 ∧ top (shift (below s) (i * 2 ^ 15 : Nat)) (2 ^ 15) ≤ 0 := by
  decide +kernel

theorem segment {s f : Nat} (hs : s < 32) (hf : f < 2 ^ 18) : ev (above s) f ≤ 0 ∧ ev (below s) f ≤ 0 := by
  obtain ⟨a, b⟩ := (segments s hs).2 (f / 2 ^ 15) (by omega)
  have e : (f : Int) = ((f / 2 ^ 15 * 2 ^ 15 : Nat) : Int) + ((f % 2 ^ 15 : Nat) : Int) := by omega
  have lo : (0 : Int) ≤ ((f % 2 ^ 15 : Nat) : Int) := by omega
  have hi : ((f % 2 ^ 15 : Nat) : Int) ≤ 2 ^ 15 := by omega
  rw [e, ← ev_shift, ← ev_shift]
  exact ⟨Int.le_trans (ev_top lo hi _) a, Int.le_trans (ev_top lo hi _) b⟩

theorem roundEven_near (p : Nat) {k : Nat} (h : 0 < k) :
    roundEven p k * 2 ^ k ≤ p + 2 ^ (k - 1) ∧ p ≤ roundEven p k * 2 ^ k + 2 ^ (k - 1) := by
  have two : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have d := Nat.div_add_mod p (2 ^ k)
  have m := Nat.mod_lt p (Nat.two_pow_pos k)
  simp only [roundEven]
  rw [Nat.mul_comm] at d
  split
  · next c =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
    rw [Nat.add_mul]
    omega
  · next c =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at c
    rw [Nat.add_zero]
    omega

/-- The number in the polynomial, in units of one step divided by 64. -/
theorem polynomial_sum {k l q c f : Nat} (hk : k ≤ 2 ^ 26) (hl : l < 2 ^ 22) (hq : q < 2 ^ 16) (hc : c ≤ q) (hf : f < 2 ^ 18)
    {L Q : Nat} (hL : L = roundEven (l * f) (if l * f ≥ 2 ^ 38 then 15 else 14) * 2 ^ ((if l * f ≥ 2 ^ 38 then 15 else 14) - 14))
    (hQ : Q = wrap64 ((q * 2 ^ 18 : Nat) - (c * f : Nat)) * (f - f % 2) * (f - f % 2) % 2 ^ 128 / 2 ^ 51 % 2 ^ 64) :
    (2 : Int) ^ 50 * (k * 16 - L + 2 * Q + 32) ≤ (k * 16 + 33) * 2 ^ 50 - l * 2 ^ 36 * f + q * 2 ^ 18 * (f * f) - c * (f * f * f) ∧
    ((k * 16 + 29) * 2 ^ 50 - (l * 2 ^ 36 + 2 * q * 2 ^ 18) * f + (q * 2 ^ 18 + 2 * c) * (f * f) - c * (f * f * f) : Int) ≤
      2 ^ 50 * (k * 16 - L + 2 * Q + 32) ∧ Q < 2 ^ 20 := by
  have linear : 2 ^ 14 * L ≤ l * f + 2 ^ 14 ∧ l * f ≤ 2 ^ 14 * L + 2 ^ 14 := by
    generalize l * f = p at *
    subst hL
    split
    · have := roundEven_near p (show 0 < 15 by decide)
      omega
    · have := roundEven_near p (show 0 < 14 by decide)
      omega
  have cf : c * f ≤ q * 2 ^ 18 := Nat.mul_le_mul hc (Nat.le_of_lt hf)
  have inner : wrap64 ((q * 2 ^ 18 : Nat) - (c * f : Nat)) = q * 2 ^ 18 - c * f := by
    unfold wrap64
    have : q * 2 ^ 18 < 2 ^ 34 := by omega
    omega
  rw [inner] at hQ
  obtain ⟨I, hI⟩ : ∃ I, q * 2 ^ 18 - c * f = I := ⟨_, rfl⟩
  have hI' : (I : Int) = q * 2 ^ 18 - c * f := by
    have : ((c * f : Nat) : Int) = c * f := by push_cast; rfl
    omega
  have I34 : I < 2 ^ 34 := by omega
  rw [hI] at hQ
  obtain ⟨g, hg⟩ : ∃ g, f - f % 2 = g := ⟨_, rfl⟩
  rw [hg] at hQ
  have gf : g ≤ f := by omega
  have square : g * g ≤ f * f ∧ f * f ≤ g * g + 2 * f := by
    refine ⟨Nat.mul_le_mul gf gf, ?_⟩
    have : f = g ∨ f = g + 1 := by omega
    rcases this with h | h
    · subst h; omega
    · rw [h, Nat.add_mul, Nat.mul_add]; omega
  have J1 : I * g * g ≤ I * (f * f) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ square.1
  have J2 : I * (f * f) ≤ I * g * g + I * (2 * f) := by rw [Nat.mul_assoc, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ square.2
  have J70 : I * g * g < 2 ^ 70 := by
    have g18 : g < 2 ^ 18 := by omega
    have a : I * g < 2 ^ 34 * 2 ^ 18 := Nat.mul_lt_mul'' I34 g18
    have b : I * g * g < 2 ^ 34 * 2 ^ 18 * 2 ^ 18 := Nat.mul_lt_mul'' a g18
    exact b
  generalize I * g * g = J at *
  have Q' : Q = J / 2 ^ 51 := by omega
  have e1 : ((I * (f * f) : Nat) : Int) = q * 2 ^ 18 * (f * f) - c * (f * f * f) := by push_cast; rw [hI']; grind
  have e2 : ((I * (2 * f) : Nat) : Int) = 2 * q * 2 ^ 18 * f - 2 * c * (f * f) := by push_cast; rw [hI']; grind
  have l1 : ((l * f : Nat) : Int) = l * f := by push_cast; rfl
  have r1 : (l * 2 ^ 36 * f : Int) = 2 ^ 36 * ((l * f : Nat) : Int) := by push_cast; grind
  have r2 : ((l * 2 ^ 36 + 2 * q * 2 ^ 18) * f : Int) = 2 ^ 36 * ((l * f : Nat) : Int) + 2 * q * 2 ^ 18 * f := by push_cast; grind
  have r3 : ((q * 2 ^ 18 + 2 * c) * (f * f) : Int) = q * 2 ^ 18 * (f * f) + 2 * c * (f * f) := by grind
  rw [r1, r2, r3]
  generalize (q * 2 ^ 18 * (f * f) : Int) = A at *
  generalize (c * (f * f * f) : Int) = B at *
  generalize (2 * q * 2 ^ 18 * f : Int) = C at *
  generalize (2 * c * (f * f) : Int) = D at *
  generalize l * f = p at *
  clear hI' hL hQ
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The value of the cubic in one segment, for the coefficients and the fraction as variables. -/
theorem value_bounds {k l q c s f : Nat} (k26 : k ≤ 2 ^ 26) (l22 : l < 2 ^ 22) (q16 : q < 2 ^ 16) (cq : c ≤ q) (hs : s < 32) (hf : f < 2 ^ 18)
    (seg : ev (times ((2 ^ 23 + s * 2 ^ 18 : Nat) : Int) (-2 ^ 103) [(k * 16 - 31) * 2 ^ 50, -l * 2 ^ 36, q * 2 ^ 18, -c]) f ≤ 0 ∧
      ev (times ((2 ^ 23 + s * 2 ^ 18 : Nat) : Int) (2 ^ 103)
        [-(k * 16 + 30) * 2 ^ 50, l * 2 ^ 36 + 2 * q * 2 ^ 18, -q * 2 ^ 18 - 2 * c, c]) f ≤ 0) {L Q : Nat}
    (hL : L = roundEven (l * f) (if l * f ≥ 2 ^ 38 then 15 else 14) * 2 ^ ((if l * f ≥ 2 ^ 38 then 15 else 14) - 14))
    (hQ : Q = wrap64 ((q * 2 ^ 18 : Nat) - (c * f : Nat)) * (f - f % 2) * (f - f % 2) % 2 ^ 128 / 2 ^ 51 % 2 ^ 64) :
    ∃ C, (0x3e800000 + wrap64 ((k * 16 : Nat) - (L : Int) + Q * 2 + 32) / 2 ^ 6) % 2 ^ 32 = 0x3e800000 + C ∧ C ≤ 2 ^ 24 + 1 ∧
      C * (2 ^ 23 + s * 2 ^ 18 + f) ≤ 2 ^ 47 + (2 ^ 23 + s * 2 ^ 18 + f) ∧
      2 ^ 47 ≤ C * (2 ^ 23 + s * 2 ^ 18 + f) + (2 ^ 23 + s * 2 ^ 18 + f) := by
  obtain ⟨up, down, qs⟩ := polynomial_sum k26 l22 q16 cq hf hL hQ
  clear hL hQ
  rw [ev_times, ev_times] at seg
  simp only [ev, Int.mul_zero, Int.add_zero] at seg
  have W : ((2 ^ 23 + s * 2 ^ 18 : Nat) : Int) + (f : Int) = ((2 ^ 23 + s * 2 ^ 18 + f : Nat) : Int) := by omega
  rw [W] at seg
  have V1 : 2 ^ 23 ≤ 2 ^ 23 + s * 2 ^ 18 + f := by omega
  have V2 : 2 ^ 23 + s * 2 ^ 18 + f < 2 ^ 24 := by omega
  generalize 2 ^ 23 + s * 2 ^ 18 + f = v at *
  obtain ⟨S, hS⟩ : ∃ S : Int, (k * 16 - L + 2 * Q + 32 : Int) = S := ⟨_, rfl⟩
  have hS' : (((k * 16 : Nat) : Int) - (L : Int) + ((Q * 2 : Nat) : Int) + 32) = S := by omega
  rw [hS] at up down
  have v0 : (0 : Int) ≤ v := by omega
  have up' : 2 ^ 50 * (S * v) ≤ 2 ^ 50 * (2 ^ 53 + 64 * v) := by
    have a := Int.mul_le_mul_of_nonneg_right up v0
    have b := seg.1
    grind
  have down' : 2 ^ 50 * 2 ^ 53 ≤ 2 ^ 50 * ((S + 1) * v) := by
    have a := Int.mul_le_mul_of_nonneg_right down v0
    have b := seg.2
    grind
  have up'' : S * v ≤ 2 ^ 53 + 64 * v := by omega
  have down'' : (2 : Int) ^ 53 ≤ (S + 1) * v := by omega
  have S0 : 0 ≤ S := by
    refine Int.not_lt.1 fun n => ?_
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show S + 1 ≤ 0 by omega) v0
    omega
  obtain ⟨T, rfl⟩ := Int.eq_ofNat_of_zero_le S0
  have tv : ((T : Int) * v) = ((T * v : Nat) : Int) := by push_cast; rfl
  rw [Int.add_mul, tv] at down''
  rw [tv] at up''
  have T30 : T ≤ 2 ^ 30 + 64 := by
    refine Nat.le_of_not_lt fun n => ?_
    have a := Nat.mul_le_mul_right v (show 2 ^ 30 + 65 ≤ T from n)
    omega
  have w : wrap64 (((k * 16 : Nat) : Int) - (L : Int) + ((Q * 2 : Nat) : Int) + 32) = T := by rw [hS', wrap64]; omega
  refine ⟨T / 2 ^ 6, ?_, by omega, ?_, ?_⟩
  · have e : ((Q : Int) * 2) = ((Q * 2 : Nat) : Int) := by omega
    rw [show wrap64 (((k * 16 : Nat) : Int) - (L : Int) + (Q : Int) * 2 + 32) = T by rw [e]; exact w]
    omega
  all_goals
    have d := Nat.div_add_mod T (2 ^ 6)
    have small := Nat.mod_lt T (Nat.two_pow_pos 6)
    generalize T / 2 ^ 6 = C at *
    generalize T % 2 ^ 6 = r at *
    have e : T * v = 64 * (C * v) + r * v := by rw [← d, Nat.add_mul, Nat.mul_assoc]
    have x := Nat.mul_le_mul_right v (show r ≤ 63 by clear e; omega)
    omega

/-- The integer that the cubic gives, and its two bounds. -/
theorem polynomial_bounds {m : Nat} (h : m < 2 ^ 23) : ∃ C, rcpPolynomial m = 0x3e800000 + C ∧ C ≤ 2 ^ 24 + 1 ∧
    C * (2 ^ 23 + m) ≤ 2 ^ 47 + (2 ^ 23 + m) ∧ 2 ^ 47 ≤ C * (2 ^ 23 + m) + (2 ^ 23 + m) := by
  have hs : m / 2 ^ 18 < 32 := by omega
  have hf := Nat.mod_lt m (Nat.two_pow_pos 18)
  obtain ⟨k26, l22, cq⟩ := (segments _ hs).1
  have V : 2 ^ 23 + m = 2 ^ 23 + m / 2 ^ 18 * 2 ^ 18 + m % 2 ^ 18 := by omega
  rw [V]
  exact value_bounds k26 l22 (Nat.mod_lt _ (by decide)) cq hs hf (segment hs hf) rfl rfl

/-! ## The corrections -/

theorem lowerBound_range (p : Nat → Bool) : ∀ (fuel : Nat) {a b : Nat}, a ≤ b → a ≤ lowerBound p a b fuel ∧ lowerBound p a b fuel ≤ b
  | 0, _, _, h => ⟨Nat.le_refl _, h⟩
  | fuel + 1, a, b, h => by
    rw [lowerBound]
    dsimp only
    split
    · split
      · have := lowerBound_range p fuel (show a + (b - a) / 2 + 1 ≤ b by omega); omega
      · have := lowerBound_range p fuel (show a ≤ a + (b - a) / 2 by omega); omega
    · omega

/-- The result of one table entry. -/
def stepped (entry : Nat) (r : BitVec 32) : BitVec 32 := if entry &&& 0x8000 != 0 then r + 1 else r - 1

theorem corrected_cases {m k : Nat} (offsets : Vector Nat m) (corrections : Vector Nat k) (b key : Nat) (r : BitVec 32)
    (le : offsets.getD b 0 ≤ offsets.getD (b + 1) 0) :
    correctBucketed offsets corrections b key r = r ∨
      ∃ j, j < offsets.getD (b + 1) 0 - offsets.getD b 0 ∧ corrections.getD (offsets.getD b 0 + j) 0 % 2 ^ 15 = key ∧
        correctBucketed offsets corrections b key r = stepped (corrections.getD (offsets.getD b 0 + j) 0) r := by
  unfold correctBucketed
  have range := lowerBound_range (fun i => corrections.getD i 0 % 2 ^ 15 < key) 64 le
  dsimp only at range ⊢
  generalize lowerBound _ _ _ 64 = i at *
  split
  · next h =>
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le range.1
    exact .inr ⟨j, by omega, h.2, rfl⟩
  · exact .inl rfl

def Bounds (m r : Nat) : Prop := 0x3e800000 ≤ r ∧ r ≤ 0x3e800000 + 2 ^ 24 + 1 ∧
  (r - 0x3e800000) * (2 ^ 23 + m) ≤ 2 ^ 47 + (2 ^ 23 + m) ∧ 2 ^ 47 ≤ (r - 0x3e800000) * (2 ^ 23 + m) + (2 ^ 23 + m)
instance (m r : Nat) : Decidable (Bounds m r) := inferInstanceAs (Decidable (_ ∧ _))

/-- `rcpPolynomial` for the coefficients and the fraction. -/
def cubicAt (k l q c f : Nat) : Nat :=
  let shift := if l * f ≥ 2 ^ 38 then 15 else 14
  (0x3e800000 + wrap64 ((k * 16 : Nat) - ((roundEven (l * f) shift * 2 ^ (shift - 14) : Nat) : Int) +
    (wrap64 ((q * 2 ^ 18 : Nat) - (c * f : Nat)) * (f - f % 2) * (f - f % 2) % 2 ^ 128 / 2 ^ 51 % 2 ^ 64 : Nat) * 2 + 32) / 2 ^ 6) % 2 ^ 32

theorem polynomial_at (m : Nat) : rcpPolynomial m = cubicAt (cK (m / 2 ^ 18)) (cL (m / 2 ^ 18)) (cQ (m / 2 ^ 18)) (cC (m / 2 ^ 18)) (m % 2 ^ 18) := rfl

/-- One entry of the bucket `b`. -/
def entryOk (b entry : Nat) : Bool :=
  decide (Bounds (b * 2 ^ 15 + entry % 2 ^ 15) (stepped entry (BitVec.ofNat 32
    (cubicAt (cK (b / 8)) (cL (b / 8)) (cQ (b / 8)) (cC (b / 8)) (b % 8 * 2 ^ 15 + entry % 2 ^ 15)))).toNat)

def bucketOk (b first last : Nat) : Bool :=
  decide (first ≤ last) && decide (last ≤ 2761) && ((rcpCorrections.toList.drop first).take (last - first)).all (entryOk b)

def part (t : Nat) : Bool := (List.range 32).all fun i =>
  bucketOk (t * 32 + i) (rcpCorrectionOffsets.getD (t * 32 + i) 0) (rcpCorrectionOffsets.getD (t * 32 + i + 1) 0)

/-! One check for each of the 2761 entries of the table. Eight parts need less memory than one. -/
private theorem part0 : part 0 = true := by decide +kernel
private theorem part1 : part 1 = true := by decide +kernel
private theorem part2 : part 2 = true := by decide +kernel
private theorem part3 : part 3 = true := by decide +kernel
private theorem part4 : part 4 = true := by decide +kernel
private theorem part5 : part 5 = true := by decide +kernel
private theorem part6 : part 6 = true := by decide +kernel
private theorem part7 : part 7 = true := by decide +kernel

theorem parts_checked : ∀ t < 8, part t = true
  | 0, _ => part0 | 1, _ => part1 | 2, _ => part2 | 3, _ => part3
  | 4, _ => part4 | 5, _ => part5 | 6, _ => part6 | 7, _ => part7
  | n + 8, h => absurd h (by omega)

theorem bucket_member {first last j : Nat} (size : last ≤ 2761) (lt : j < last - first) :
    rcpCorrections.getD (first + j) 0 ∈ (rcpCorrections.toList.drop first).take (last - first) := by
  have size : first + j < 2761 := by omega
  generalize rcpCorrections = table at *
  have e : table.getD (first + j) 0 = table.toList[first + j]'(by simpa using size) := by
    simp [Vector.getD, size]
  rw [e, List.mem_take_iff_getElem]
  exact ⟨j, by simp; omega, by simp⟩

theorem entries {b : Nat} (hb : b < 256) : rcpCorrectionOffsets.getD b 0 ≤ rcpCorrectionOffsets.getD (b + 1) 0 ∧
    rcpCorrectionOffsets.getD (b + 1) 0 ≤ 2761 ∧
    ∀ j < rcpCorrectionOffsets.getD (b + 1) 0 - rcpCorrectionOffsets.getD b 0,
      entryOk b (rcpCorrections.getD (rcpCorrectionOffsets.getD b 0 + j) 0) = true := by
  have h := List.all_eq_true.1 (parts_checked (b / 32) (by omega)) (b % 32) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  rw [show b / 32 * 32 + b % 32 = b by omega] at h
  generalize rcpCorrectionOffsets.getD b 0 = first at *
  generalize rcpCorrectionOffsets.getD (b + 1) 0 = last at *
  rw [bucketOk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun j lt => h.2 _ (bucket_member h.1.2 lt)⟩

theorem normalized_bounds {m : Nat} (h : m < 2 ^ 23) : Bounds m (rcpNormalizedBits m).toNat := by
  obtain ⟨le, _, all⟩ := entries (show m / 2 ^ 15 < 256 by omega)
  unfold rcpNormalizedBits
  rcases corrected_cases rcpCorrectionOffsets rcpCorrections (m / 2 ^ 15) (m % 2 ^ 15) (BitVec.ofNat 32 (rcpPolynomial m)) le with e | ⟨j, lt, key, e⟩
  · rw [e]
    obtain ⟨C, eq, size, up, down⟩ := polynomial_bounds h
    rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; exact up, by rw [Nat.add_sub_cancel_left]; exact down⟩
  · rw [e]
    have a := of_decide_eq_true (all j lt)
    rw [polynomial_at]
    rw [key, show m / 2 ^ 15 * 2 ^ 15 + m % 2 ^ 15 = m by omega, show m / 2 ^ 15 / 8 = m / 2 ^ 18 by omega,
      show m / 2 ^ 15 % 8 * 2 ^ 15 + m % 2 ^ 15 = m % 2 ^ 18 by omega] at a
    exact a

/-! ## The pattern of the result -/

theorem low_bits (x : BitVec 32) : (x &&& 0x7fffff).toNat = x.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 23

theorem pattern {x : BitVec 32} (lo : 2 ^ 23 ≤ x.toNat) (hi : x.toNat < 255 * 2 ^ 23)
    (e0 : x.toNat / 2 ^ 23 < (rcpNormalizedBits (x.toNat % 2 ^ 23)).toNat / 2 ^ 23 + 127)
    (e1 : (rcpNormalizedBits (x.toNat % 2 ^ 23)).toNat / 2 ^ 23 + 127 < x.toNat / 2 ^ 23 + 255) :
    (rcpF32Bits x true).toNat = ((rcpNormalizedBits (x.toNat % 2 ^ 23)).toNat / 2 ^ 23 + 127 - x.toNat / 2 ^ 23) * 2 ^ 23 +
      (rcpNormalizedBits (x.toNat % 2 ^ 23)).toNat % 2 ^ 23 := by
  have mag : x &&& 0x7fffffff = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 31).trans (Nat.mod_eq_of_lt (by omega))
  have sign : x &&& 0x80000000 = 0 := by
    have m : x.msb = false := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have t : x.getLsbD 31 = false := by rw [← m, BitVec.msb_eq_getLsbD_last]
    rcases Nat.lt_or_ge i 31 with l | g
    · have : (0x80000000#32).getLsbD i = false := by
        have : ∀ i < 31, (0x80000000#32).getLsbD i = false := by decide
        exact this i l
      simp [this]
    · obtain rfl : i = 31 := by omega
      have t' : x[31] = false := t
      simp [t']
  unfold rcpF32Bits
  simp only [mag, sign, low_bits]
  generalize rcpNormalizedBits (x.toNat % 2 ^ 23) = N at *
  have c1 : ¬ x > 0x7f800000 := by rw [gt_iff_lt, BitVec.lt_def]; exact Nat.not_lt.2 (Nat.le_of_lt hi)
  have c2 : ¬ x < 0x800000 := by rw [BitVec.lt_def]; exact Nat.not_lt.2 lo
  have c3 : (x == 0x7f800000) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at hi; exact absurd hi (by decide)
  simp only [c1, c2, c3, ite_false, Bool.false_eq_true]
  have sN : (N >>> 23).toNat = N.toNat / 2 ^ 23 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have sx : (x >>> 23).toNat = x.toNat / 2 ^ 23 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [sN, sx]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show (((N.toNat / 2 ^ 23 : Nat) : Int) + ((127 : Nat) : Int) - ((x.toNat / 2 ^ 23 : Nat) : Int)).toNat = N.toNat / 2 ^ 23 + 127 - x.toNat / 2 ^ 23 by omega]
  generalize hE : N.toNat / 2 ^ 23 + 127 - x.toNat / 2 ^ 23 = E at *
  have El : E < 255 := by omega
  rw [show (0 : BitVec 32) ||| (BitVec.ofNat 32 E <<< 23) = BitVec.ofNat 32 E <<< 23 from BitVec.zero_or, BitVec.toNat_or, low_bits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show E < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]

/-- The result of the device is a number without a sign. Its error is at most one step. -/
theorem parts {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 251) :
    ∃ C, 2 ^ 23 ≤ C ∧ C < 2 ^ 24 ∧ (rcpF32Bits x true).toNat = (stepOf V e + 1) * 2 ^ 23 + (C - 2 ^ 23) ∧
      C * 2 ^ stepOf V e * (V * 2 ^ e) ≤ 2 ^ 149 * 2 ^ 149 + 2 ^ stepOf V e * (V * 2 ^ e) ∧
      2 ^ 149 * 2 ^ 149 ≤ C * 2 ^ stepOf V e * (V * 2 ^ e) + 2 ^ stepOf V e * (V * 2 ^ e) := by
  have hv := h.hi
  have lv := h.lo
  have nat := h.nat
  have d : x.toNat / 2 ^ 23 = e + 1 := by omega
  have m : x.toNat % 2 ^ 23 = V - 2 ^ 23 := by omega
  have pat := pattern (x := x) (by omega) (by omega)
  rw [d, m] at pat
  by_cases p : V = 2 ^ 23
  · subst p
    have one : rcpNormalizedBits (2 ^ 23 - 2 ^ 23) = 0x3f800000 := by decide +kernel
    rw [one, show (0x3f800000 : BitVec 32).toNat = 127 * 2 ^ 23 by decide] at pat
    have w : 2 ^ 149 * 2 ^ 149 = 2 ^ 23 * 2 ^ (252 - e) * (2 ^ 23 * 2 ^ e) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    refine ⟨2 ^ 23, Nat.le_refl _, by decide, ?_, ?_, ?_⟩ <;> simp only [stepOf, ite_true]
    · rw [pat (by omega) (by omega)]; omega
    · rw [← w]; exact Nat.le_add_right _ _
    · rw [← w]; exact Nat.le_add_right _ _
  · obtain ⟨b0, b1, up, down⟩ := normalized_bounds (show V - 2 ^ 23 < 2 ^ 23 by omega)
    rw [show 2 ^ 23 + (V - 2 ^ 23) = V by omega] at up down
    generalize (rcpNormalizedBits (V - 2 ^ 23)).toNat = N at *
    obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le b0
    rw [Nat.add_sub_cancel_left] at up down
    have c1 : C < 2 ^ 24 := by
      refine Nat.lt_of_not_le fun n => ?_
      have := Nat.mul_le_mul_right V n
      omega
    have c0 : 2 ^ 23 ≤ C := by
      refine Nat.le_of_not_lt fun n => ?_
      have := Nat.mul_le_mul_right V (show C ≤ 2 ^ 23 - 1 by omega)
      omega
    have w : 2 ^ 149 * 2 ^ 149 = 2 ^ 47 * (2 ^ (251 - e) * 2 ^ e) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have t1 : C * 2 ^ (251 - e) * (V * 2 ^ e) = C * V * (2 ^ (251 - e) * 2 ^ e) := by ac_rfl
    have t2 : 2 ^ (251 - e) * (V * 2 ^ e) = V * (2 ^ (251 - e) * 2 ^ e) := by ac_rfl
    have a := Nat.mul_le_mul_right (2 ^ (251 - e) * 2 ^ e) up
    have b := Nat.mul_le_mul_right (2 ^ (251 - e) * 2 ^ e) down
    rw [Nat.add_mul] at a b
    refine ⟨C, c0, c1, ?_, ?_, ?_⟩ <;> simp only [stepOf, p, ite_false]
    · rw [pat (by omega) (by omega)]; clear w t1 t2 a b up down; omega
    · rw [t1, t2, w]; exact a
    · rw [t1, t2, w]; exact b

theorem number {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 251) : nan x = false := by
  have := h.nat; have := h.hi
  exact (number_finite (by omega)).1

/-- The result of the device is one of the permitted results. So each theorem about all permitted results applies to it. -/
theorem run_permitted {x : BitVec 32} {V e : Nat} (h : Normal x V e) (top : e < 251) (n : Nat) :
    run x.toNat n = Reciprocal.run x.toNat (rcpF32Bits x true).toNat := by
  obtain ⟨C, c0, c1, pat, up, down⟩ := parts h top
  have step : stepOf V e ≤ 252 := by unfold stepOf; split <;> omega
  obtain ⟨q, nq, ql, qh, _, low⟩ := nearest_parts h (.inl top)
  have uc : units (rcpF32Bits x true) = C * 2 ^ stepOf V e :=
    Normal.units ⟨pat, c0, c1⟩ (by omega)
  simp only [run, Reciprocal.run, BitVec.ofNat_toNat, BitVec.setWidth_eq, h.ordinary top, number h top, Bool.false_eq_true, ite_true, ite_false]
  have near : Reciprocal.near x (rcpF32Bits x true) = true := by
    simp only [Reciprocal.near, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, scale_single, h.units (show e < 254 by omega), uc]
    rw [show (Reciprocal.nearest x).toNat / 2 ^ 23 - 1 = stepOf V e by 
      clear low up down pat uc; omega]
    refine ⟨?_, by omega⟩
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, pat]
    clear nq low up down pat uc
    omega
  by_cases one : Reciprocal.nearest x = Reciprocal.one
  · simp only [one, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [one, show Reciprocal.one.toNat = 126 * 2 ^ 23 + 2 ^ 23 by decide] at nq
    have s : stepOf V e = 126 ∧ q = 2 ^ 23 := by clear up down pat uc low; omega
    obtain ⟨s, rfl⟩ := s
    have hv := h.hi
    have lv := h.lo
    have x1 : x = 0x3f800000 ∨ x = 0x3f7fffff := by
      have nat := h.nat
      unfold stepOf at s
      split at s
      · next p =>
        left
        obtain rfl : e = 126 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [nat, p]
        decide
      · right
        obtain rfl : e = 125 := by omega
        have : V = 2 ^ 24 - 1 := by
          rw [show stepOf V 125 = 126 by unfold stepOf; split <;> omega] at low
          have a : 2 ^ 47 * 2 ^ 251 ≤ (2 ^ 23 + 1) * V * 2 ^ 251 := by
            refine Nat.le_trans (Nat.le_of_eq (by decide +kernel)) (Nat.le_trans low (Nat.le_of_eq ?_))
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, show 2 ^ 251 = 2 ^ 126 * 2 ^ 125 by rw [← Nat.pow_add]]
            congr 1 <;> ac_rfl
          have a := Nat.le_of_mul_le_mul_right a (Nat.two_pow_pos 251)
          omega
        apply BitVec.eq_of_toNat_eq
        rw [nat, this]
        decide
    rcases x1 with rfl | rfl
    · decide +kernel
    · exact absurd one (by decide +kernel)
  · rw [ite_eq_left]
    exact ⟨one, near⟩

end DeviceReciprocal
end GMIR
