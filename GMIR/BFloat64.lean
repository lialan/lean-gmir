import GMIR.BFloatLower

namespace GMIR.BFloat

/-- For signed inputs, count leading zeros after complementing a negative
    input. A uniform high word gives SFFBH = -1, so the low sign bit
    determines whether the left shift is capped at 31 or 32. -/
def leftShift (s : Bool) (n : Int) : Nat :=
  let m := (if n < 0 then -1 - n else n).toNat
  let hi := m / 2^32
  if hi = 0 then
    if s && decide (m % 2^32 ≥ 2^31) then 31 else 32
  else 31 - hi.log2 - s.toNat

private theorem scaleBounds (s : Bool) (n : Int)
    (hn : if s then -2^63 ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n < 2^64) :
    let k := 32 - leftShift s n
    let d : Int := 2^k
    leftShift s n ≤ 32 ∧
    (if s then -(2^31)*d ≤ n ∧ n < 2^31*d else 0 ≤ n ∧ n < 2^32*d) ∧
    (k = 0 ∨ n < -(2^30)*d ∨ 2^30*d ≤ n) := by
  let m := (if n < 0 then -1 - n else n).toNat
  let hi := m / 2^32
  have hm : (n < 0 ∧ (m : Int) = -1 - n) ∨ (0 ≤ n ∧ (m : Int) = n) := by
    unfold m
    split <;> omega
  generalize hl : leftShift s n = l
  change (if hi = 0 then if s && decide (m % 2^32 ≥ 2^31) then 31 else 32 else 31 - hi.log2 - s.toNat) = l at hl
  subst l
  dsimp only
  by_cases h : hi = 0
  · have : m < 2^32 := by have : m / 2^32 = 0 := h; omega
    simp only [h, ↓reduceIte, Nat.mod_eq_of_lt this]
    cases s <;> simp only [Bool.false_and, Bool.true_and, decide_eq_true_eq,
      Bool.false_eq_true, ite_false, ite_true] at * <;> (try split) <;> simp only [true_or, and_true, Nat.reduceSub] <;> omega
  have lo := (Nat.le_div_iff_mul_le (by decide : 0 < 2^32)).mp (Nat.log2_self_le h)
  have up := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^32)).mp
    (show hi < 2^(hi.log2+1) from Nat.lt_log2_self)
  rw [Nat.pow_succ] at up
  simp only [h, ↓reduceIte]
  have bounds : hi.log2 < (if s then 31 else 32) := by
    apply (Nat.log2_lt h).mpr
    unfold hi
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega
  have he : 32 - (31 - hi.log2 - s.toNat) = hi.log2 + (if s then 2 else 1) := by
    cases s <;> simp [Bool.toNat] at bounds ⊢ <;> omega
  have hl : (2 : Int)^hi.log2 * 2^32 ≤ m := by simpa [hi, Int.natCast_pow] using Int.ofNat_le.mpr lo
  have hu : (m : Int) < 2^hi.log2 * 2 * 2^32 := by simpa [hi, Int.natCast_pow] using Int.ofNat_lt.mpr up
  rw [he, Int.pow_add]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega

private theorem jamMagnitude (n d b : Int) (hd : 0 < d) :
    (-(2*b) < jam n d ∧ jam n d < 2*b) ↔
    (-(2*b)*d < n ∧ n < 2*b*d) := by
  have il := Int.ediv_lt_iff_lt_mul (a := n) (b := b) (show 0 < 2*d by omega)
  have ih := Int.le_ediv_iff_mul_le (a := -b) (b := n) (show 0 < 2*d by omega)
  have ie := Int.emod_add_mul_ediv n (2*d)
  have hz := Int.emod_nonneg n (show 2*d ≠ 0 by omega)
  have ha : n = -(2*b)*d ↔ n / (2*d) = -b ∧ n % (2*d) = 0 := by
    rw [Int.ediv_emod_unique (by omega : 0 < 2*d)]
    grind
  rw [show b * (2*d) = 2*b*d by grind] at il
  rw [show -b * (2*d) = -(2*b)*d by grind] at ih
  unfold jam
  split <;> omega

private theorem jamExponent (n : Int) (k e : Nat) (he : 1 ≤ e) :
    (jam n (2^k)).natAbs < 2^e ↔ n.natAbs < 2^(e+k) := by
  have h := jamMagnitude n (2^k) (2^(e-1)) (Int.pow_pos (by decide))
  rw [show 2 * (2:Int)^(e-1) = 2^e by
    rw [Int.mul_comm, ← Int.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel he], ← Int.pow_add,
    Int.neg_mul, ← Int.pow_add] at h
  have hc (i : Nat) : (2:Int)^i = ↑((2:Nat)^i) := by simp
  rw [hc e, hc (e+k)] at h
  omega

private theorem jamScale (n : Int) (k : Nat)
    (big : k = 0 ∨ 2^24 ≤ (jam n (2^k)).natAbs) :
    roundInteger (jam n (2^k)) * 2^k = roundInteger n := by
  rcases big with rfl|big
  · simp [jam]
    congr 1
    split <;> omega
  let j := jam n (2^k)
  let e := j.natAbs.log2
  have nz : j.natAbs ≠ 0 := by unfold j; omega
  have lo : 24 ≤ e := (Nat.le_log2 nz).mpr big
  have up := (jamExponent n k (e+1) (by omega)).mp Nat.lt_log2_self
  have low := mt (jamExponent n k e (by omega)).mpr (Nat.not_lt.mpr (Nat.log2_self_le nz))
  have en : n.natAbs.log2 = e+k := by
    have := Nat.two_pow_pos (e+k)
    rw [show e+1+k = e+k+1 by omega] at up
    exact (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, up⟩
  change roundInteger j * _ = _
  simp only [roundInteger, en, show j.natAbs.log2 = e from rfl,
    ite_eq_right (by omega : ¬e < 8), ite_eq_right (by omega : ¬e+k < 8)]
  have eq := jamRound n (2^k) (2^(e-9)) (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
  rw [Int.mul_comm 2, ← Int.pow_succ, Nat.succ_eq_add_one, show e-9+1 = e-8 by omega,
      ← Int.pow_add, show e-8+k = e+k-8 by omega] at eq
  rw [show nearest j (2^(e-8)) = _ from eq, Int.mul_assoc, ← Int.pow_add,
    show e-7+k = e+k-7 by omega]

private theorem setLow (s : Bool) (x : BitVec 32) :
    value s (x ||| 1) = value s x / 2 * 2 + 1 := by
  have h₁ : (x ||| 1).toNat / 2 = x.toNat / 2 := by
    rw [BitVec.toNat_or, show (2:Nat) = 2^1 from rfl, Nat.or_div_two_pow]
    exact Nat.or_zero _
  have h₂ : (x ||| 1).toNat % 2 = 1 := by
    rw [BitVec.toNat_or, show (2:Nat) = 2^1 from rfl, Nat.or_mod_two_pow]
    rcases (show x.toNat % 2^1 = 0 ∨ x.toNat % 2^1 = 1 by omega) with h|h <;> rw [h] <;> rfl
  cases s <;> simp only [value, Bool.false_eq_true, ite_false, ite_true, BitVec.toInt_eq_toNat_cond] <;> omega

/-- Unmerge the normalized integer into high and low words. Unsigned
    min with 1 tests the low word for any discarded nonzero bit. -/
def highSticky (t : Int) : BitVec 32 :=
  let hi := BitVec.ofInt 32 (t / 2^32)
  if t % 2^32 = 0 then hi else hi ||| 1

private theorem highSticky_eq (s : Bool) (n : Int) (a : Nat) (ha : a ≤ 32)
    (fits : let d : Int := 2^(32-a)
            if s then -(2^31)*d ≤ n ∧ n < 2^31*d else 0 ≤ n ∧ n < 2^32*d) :
    value s (highSticky (n*2^a)) = jam n (2^(32-a)) := by
  let d : Int := 2^(32-a)
  have hd : 0 < d := Int.pow_pos (by decide)
  have hp : 0 < (2:Int)^a := Int.pow_pos (by decide)
  have he : (2:Int)^32 = d * 2^a := by
    unfold d
    rw [← Int.pow_add, Nat.sub_add_cancel ha]
  have hq : n * 2^a / 2^32 = n / d := by
    rw [he, Int.mul_ediv_mul_of_pos_left n d hp]
  have hr : n * 2^a % 2^32 = 0 ↔ n % d = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, he]
    exact Int.mul_dvd_mul_iff_right (by omega)
  have hv : value s (BitVec.ofInt 32 (n/d)) = n/d := by
    cases s
    · have h : 0 ≤ n ∧ n < 2^32*d := fits
      have hl := Int.ediv_nonneg h.1 (Int.le_of_lt hd)
      have hu := (Int.ediv_lt_iff_lt_mul hd).mpr h.2
      simp [value, BitVec.toNat_ofInt]
      omega
    · have h : -(2^31)*d ≤ n ∧ n < 2^31*d := fits
      have hl := (Int.le_ediv_iff_mul_le hd).mpr h.1
      have hu := (Int.ediv_lt_iff_lt_mul hd).mpr h.2
      exact (BitVec.toInt_ofInt _).trans (Int.bmod_eq_of_le (by omega) (by omega))
  simp only [highSticky, hq, hr]
  have hj : jam n d = n/d/2*2 + if n % (2*d) = 0 then 0 else 1 := by
    rw [Int.ediv_ediv_of_nonneg (by omega), Int.mul_comm d]
    rfl
  change _ = jam n d
  rw [hj]
  split
  · rename_i h
    rw [hv]
    have hh : n % (2*d) = 0 ↔ n/d % 2 = 0 := by
      have eq := Int.emod_add_mul_ediv n d
      rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, Int.mul_comm 2,
          show n = d * (n/d) by omega]
      simp [Int.mul_ediv_cancel_left _ (show d ≠ 0 by omega), Int.mul_dvd_mul_iff_left (show d ≠ 0 by omega)]
    simp only [hh]
    split <;> omega
  · rename_i h
    have hn : n % (2*d) ≠ 0 := fun h' => h (Int.emod_eq_zero_of_dvd
      (Int.dvd_trans (Int.dvd_mul_left 2 d) (Int.dvd_of_emod_eq_zero h')))
    rw [setLow, hv, ite_eq_right hn]

private theorem roundScale (v : Int) (k : Nat) (hv : k = 0 ∨ 2^24 ≤ v.natAbs) :
    roundInteger (v*2^k) = roundInteger v * 2^k := by
  have h : jam (v*2^k) (2^k) = v := by
    have hp : 0 < (2:Int)^k := Int.pow_pos (by decide)
    have hz : v*2^k % (2*2^k) = 0 ↔ v % 2 = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
      exact Int.mul_dvd_mul_iff_right (by omega)
    simp only [jam, Int.mul_ediv_mul_of_pos_left _ _ hp, hz]
    split <;> omega
  rw [← jamScale _ k (by rwa [h]), h]

/-- The high word with its sticky bit is rounded to an exactly representable
    binary32 integer. Scaling by at most 32 powers of two is exact. Rounding
    this scaled value to bf16 gives the direct signed or unsigned result. -/
theorem roundToOdd64 (s : Bool) (x : BitVec 64) :
    let n : Int := if s then x.toInt else x.toNat
    let a := leftShift s n
    let y := highSticky (n * 2^a)
    let v := value s (if wide s y then sticky32 y else y)
    a ≤ 32 ∧ (v.natAbs ≤ 2^24 ∨ (v % 256 = 0 ∧ v.natAbs / 256 < 2^24)) ∧
    roundInteger (v * 2^(32-a)) = roundInteger n := by
  intro n a y v
  have hn : if s then -2^63 ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n < 2^64 := by
    have := x.isLt
    unfold n
    cases s <;> simp [BitVec.toInt_eq_toNat_cond] <;> omega
  obtain ⟨ha, fits, big⟩ := scaleBounds s n hn
  let k := 32-a
  have eq : value s y = jam n (2^k) := highSticky_eq s n a ha fits
  have hj : k = 0 ∨ 2^30 ≤ (value s y).natAbs := by
    rw [eq]
    have h := jamExponent n k 30 (by decide)
    rw [Nat.pow_add] at h
    change k = 0 ∨ n < -(2^30)*2^k ∨ 2^30*2^k ≤ n at big
    rw [show (2:Int)^k = ↑((2:Nat)^k) by simp] at big
    omega
  have hv : k = 0 ∨ 2^24 ≤ v.natAbs := by
    unfold v
    split
    · rw [sticky32_eq]
      unfold odd
      split <;> omega
    · omega
  obtain ⟨exact32, hr⟩ := roundToOdd32 s y
  refine ⟨ha, exact32, ?_⟩
  rw [roundScale v k hv, show roundInteger v = _ from hr, eq]
  apply jamScale
  rw [← eq]
  omega

end GMIR.BFloat
