import GMIR.FPConvert
import GMIR.FPExtreme

/-! Comparing after exact promotion, including arbitrary NaN choices. -/

namespace GMIR.FPConvert
open RegionCore FloatingFold FPBits FPRound

private theorem units_order {w : Nat} (x y : BitVec w) :
    units x < units y ↔ magnitude x < magnitude y := by
  have u (z : BitVec w) : units z = FPFormat.unitsAt (fraction w) (magnitude z) := by
    simp only [units, FPFormat.unitsAt, hidden, Nat.shiftLeft_eq,
      Nat.div_eq_zero_iff, Nat.ne_of_gt (Nat.two_pow_pos _), false_or]
  rw [u, u]
  exact ⟨fun h => Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt h (FPFormat.unitsAt_le ge),
    FPFormat.unitsAt_lt⟩

private theorem wide_finite {x : BitVec 16} (fin : magnitude x < infinity 16) :
    magnitude (resize 32 x) < infinity 32 ∧ (resize 32 x).msb = x.msb ∧
      units (resize 32 x) = units x * 2 ^ 125 := by
  have sc : scale 32 = 2 ^ 125 * scale 16 := by decide +kernel
  obtain ⟨fit, lt⟩ := widen_fits (v := 32) (b := 41) (d := 125) fin (by decide)
    (by decide +kernel) (by decide +kernel)
  have hi := infinity_lt 32 lt
  have pos : 0 < 32 := by decide
  rw [resize_fits sc fin fit lt, withSign_magnitude pos _ hi, withSign_msb pos _ hi, units_pattern pos _ fit lt]
  exact ⟨lt, rfl, rfl⟩

private theorem wide_number {x : BitVec 16} (hx : nan x = false) :
    nan (resize 32 x) = false ∧ (resize 32 x).msb = x.msb ∧
      (magnitude (resize 32 x) = infinity 32 ↔ magnitude x = infinity 16) := by
  rw [nan_iff] at hx ⊢
  by_cases fin : magnitude x < infinity 16
  · obtain ⟨a, b, _⟩ := wide_finite fin
    simp [b, Nat.ne_of_lt a, Nat.ne_of_lt fin, Nat.not_lt_of_ge (Nat.le_of_lt a)]
  · have eq : magnitude x = infinity 16 := by simp at hx; omega
    have e : resize 32 x = withSign x.msb (infinity 32) := by simp [resize, inf, nan_iff, eq]
    have pos : 0 < 32 := by decide
    have top : infinity 32 < 2 ^ (32 - 1) := by decide +kernel
    rw [e, withSign_magnitude pos _ top, withSign_msb pos _ top]
    simp [eq]

private theorem wide_lt {x y : BitVec 16} (hx : nan x = false) (hy : nan y = false) :
    magnitude (resize 32 x) < magnitude (resize 32 y) ↔ magnitude x < magnitude y := by
  obtain ⟨a, _, c⟩ := wide_number hx
  obtain ⟨b, _, d⟩ := wide_number hy
  simp only [nan_iff, decide_eq_false_iff_not] at a b hx hy
  by_cases fx : magnitude x < infinity 16
  · by_cases fy : magnitude y < infinity 16
    · rw [← units_order, ← units_order x y, (wide_finite fx).2.2, (wide_finite fy).2.2,
        Nat.mul_lt_mul_right (Nat.two_pow_pos _)]
    · omega
  · omega

private theorem wide_zero {x : BitVec 16} (hx : nan x = false) :
    magnitude (resize 32 x) = 0 ↔ magnitude x = 0 := by
  have z := wide_lt (x := 0#16) (by decide +kernel) hx
  rw [show magnitude (resize 32 0#16) = 0 by decide +kernel, show magnitude 0#16 = 0 by decide] at z
  omega

private theorem signed_order (s t : Bool) (x y u v : Nat) (lt : u < v ↔ x < y) (gt : v < u ↔ y < x)
    (zx : u = 0 ↔ x = 0) (zy : v = 0 ↔ y = 0) :
    let sign (b : Bool) (m : Nat) : Int := if b then -(m : Int) else m
    (sign s u = sign t v ↔ sign s x = sign t y) ∧ (sign s u < sign t v ↔ sign s x < sign t y) := by
  cases s <;> cases t <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> constructor <;> intro h <;> omega

private theorem ordered {x y : BitVec 16} (hx : nan x = false) (hy : nan y = false) :
    orderBit (resize 32 x) (resize 32 y) = orderBit x y := by
  obtain ⟨a, sx, _⟩ := wide_number hx
  obtain ⟨b, sy, _⟩ := wide_number hy
  have lt := wide_lt hx hy
  have gt := wide_lt hy hx
  have zx := wide_zero hx
  have zy := wide_zero hy
  simp only [nan, decide_eq_false_iff_not, Nat.not_le] at a b hx hy
  rw [order_key (by decide) _ _ a b, order_key (by decide) _ _ hx hy]
  simp only [key, sx, sy]
  obtain ⟨eq, less⟩ := signed_order x.msb y.msb _ _ _ _ lt gt zx zy
  simp only [eq, less] <;> rfl

private def promote (env : FPEnv) (n : Nat) (x : BitVec 16) : BitVec 32 :=
  BitVec.ofNat 32 (castRun env .half .single x.toNat n)

set_option maxRecDepth 4096 in
private theorem promote_nan (env : FPEnv) (n : Nat) {x : BitVec 16} (hx : nan x = true) :
    nan (promote env n x) = true := by
  rw [nan_half] at hx
  rw [nan_single, promote, castRun, ite_eq_left hx]
  have ok : ∀ i ∈ [(FPFormat.half.quietBit x.toNat, carry .half .single (FPFormat.half.payload x.toNat))],
      i.1 < 2 ∧ i.2 < 2 ^ (FPFormat.single.frac - 1) := by
    simp only [List.mem_singleton, forall_eq]
    change x.toNat % 1024 / 512 < 2 ∧ x.toNat % 1024 % 512 * 8192 < 4194304
    omega
  obtain ⟨h, lt⟩ := NaNAllowed.isNaN (f := .single) (by decide) ok
    (nanResult_allowed _ (env.extra (castKey .half .single) [x.toNat]) _ n)
  change _ < 2 ^ 32 at lt
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

private theorem promote_num (env : FPEnv) (n : Nat) {x : BitVec 16} (hx : nan x = false) :
    promote env n x = resize 32 x := by
  rw [nan_half] at hx
  rw [promote, castRun_value hx, castValue, ite_eq_right (by decide), ite_eq_right (by decide)]
  change BitVec.ofNat 32 (resize 32 (BitVec.ofNat 16 x.toNat)).toNat = _
  simp

/-- Every LLVM predicate tests the same outcome after f16 to f32 promotion. -/
theorem compare_half (p : Nat) (env : FPEnv) (m n : Nat) (a b : Value 16) :
    FPBits.compare p (siteValue 32 (castRun env .half .single) m a)
      (siteValue 32 (castRun env .half .single) n b) = FPBits.compare p a b := by
  cases a with
  | poison => rfl
  | val x =>
    cases b with
    | poison => rfl
    | val y =>
      suffices orderBit (promote env m x) (promote env n y) = orderBit x y by
        change Value.val (BitVec.ofBool (orderBit (promote env m x) (promote env n y) &&& p != 0)) = _
        rw [this]; rfl
      cases hx : nan x
      · cases hy : nan y
        · rw [promote_num env m hx, promote_num env n hy, ordered hx hy]
        · have h := promote_nan env n hy
          simp only [nan, decide_eq_true_eq] at h hy
          simp [orderBit, h, hy]
      · have h := promote_nan env m hx
        simp only [nan, decide_eq_true_eq] at h hx
        simp [orderBit, h, hx]

/-- A packed word built from two defined lanes can be split without propagating poison. -/
theorem unpack_low (x y : BitVec 16) :
    resizeVal (w := 16) false (mergeStep (w := 32) 16 (.val x) (resizeVal false (.val y))) = .val x := by
  simp [mergeStep, resizeVal]

theorem unpack_high (x y : BitVec 16) :
    resizeVal (w := 16) false (shift (· >>> ·)
      (mergeStep (w := 32) 16 (.val x) (resizeVal false (.val y))) (.val 16#32)) = .val y := by
  simp [shift, mergeStep, resizeVal]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  grind

theorem pack_or (x y : Value 16) :
    bor (resizeVal (w := 32) false x)
      (shift (· <<< ·) (resizeVal false y) (.val 16#32)) =
    mergeStep 16 x (resizeVal false y) := by
  cases x <;> cases y <;> rfl

theorem part_low (x y : BitVec 16) :
    extractBits (v := 16) 0 (mergeStep (w := 32) 16 (.val x) (resizeVal false (.val y))) =
      .val x :=
  unpack_low x y

theorem part_high (x y : BitVec 16) :
    extractBits (v := 16) 16 (mergeStep (w := 32) 16 (.val x) (resizeVal false (.val y))) =
      .val y :=
  unpack_high x y

/-- A source undef can choose a computed padding lane. The caller must
    discharge the poison case before using the equality. -/
theorem pick_output (w loc : Nat) (r : Option Regs) {t : Regs} (_ : r = some t) :
    ∃ n, t w loc = .poison ∨ Value.val (BitVec.ofNat w n) = t w loc := by
  cases t w loc with
  | poison => exact ⟨0, .inl rfl⟩
  | val x => exact ⟨x.toNat, .inr (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩

/-- Choose the entire target word for an old ANYEXT. The caller still has
    to prove that the low part is the actual source operand. -/
theorem anyext_output {v w : Nat} (h : v ≤ w) (loc : Nat) (r : Option Regs) {t : Regs}
    (_ : r = some t) :
    ∃ n, anyext (resizeVal (w := v) false (t w loc)) (BitVec.ofNat w n) = t w loc := by
  cases t w loc with
  | poison => exact ⟨0, rfl⟩
  | val x =>
    refine ⟨x.toNat, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact anyext_of_low h x

set_option exponentiation.threshold 1100 in
private theorem via_single {x : BitVec 16} (hx : nan x = false) :
    resize 64 (resize 32 x) = resize 64 x := by
  obtain ⟨hn, sign, infEq⟩ := wide_number hx
  by_cases fin : magnitude x < infinity 16
  · obtain ⟨fin', _, unitsEq⟩ := wide_finite fin
    obtain ⟨fit, lt⟩ := widen_fits (v := 64) (b := 41) (d := 1050) fin (by decide)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨fit', lt'⟩ := widen_fits (v := 64) (b := 278) (d := 925) fin' (by decide)
      (by decide +kernel) (by decide +kernel)
    rw [resize_fits (by decide +kernel) fin fit lt, resize_fits (by decide +kernel) fin' fit' lt',
      sign, unitsEq, Nat.mul_assoc, ← Nat.pow_add]
  · have eq : magnitude x = infinity 16 := by rw [nan_iff] at hx; simp at hx; omega
    have i : inf (resize 32 x) = true := by simp [inf, infEq.mpr eq]
    rw [resize, hn, i, sign]
    simp [resize, hx, inf, eq]

theorem number_mask {w : Nat} (x : BitVec w) :
    classify 1020 (.val x) = .val (BitVec.ofBool (!nan x)) := by
  simp only [classify, nan, classBit]
  repeat' first | rfl | split

/-- Replacing the sign bit preserves the nnan check on the magnitude source. -/
theorem number_masked_or {w : Nat} (x y a b : BitVec w) (hw : 0 < w)
    (ha : a = ~~~(BitVec.intMin w)) (hb : b = BitVec.intMin w) :
    classify 1020 (.val ((x &&& a) ||| (y &&& b))) = classify 1020 (.val x) := by
  subst a b
  have low : ((x &&& ~~~(BitVec.intMin w)) ||| (y &&& BitVec.intMin w)) &&&
      ~~~(BitVec.intMin w) = x &&& ~~~(BitVec.intMin w) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  rw [number_mask, number_mask, nan_iff, nan_iff, ← magnitude_abs hw (_ ||| _),
    low, magnitude_abs hw]

/-- With nnan on the source and the first extension, the intermediate
    format is exact and no NaN payload choice is observable. -/
theorem extend_half_nnan (env : FPEnv) (n m k : Nat) (a : Value 16) :
    let y := siteValue 32 (castRun env .half .single) m a
    let z := siteValue 64 (castRun env .half .double) n a
    requireBit (classify 1020 a) (requireBit (classify 1020 z) z) =
      siteValue 64 (castRun env .single .double) k
        (requireBit (classify 1020 a) (requireBit (classify 1020 y) y)) := by
  cases a with
  | poison => rfl
  | val x =>
    dsimp only
    rw [number_mask]
    cases hx : nan x
    · have h := hx
      rw [nan_half] at h
      have hs := (wide_number hx).1
      have ht := hs
      rw [nan_single] at ht
      have hy : siteValue 32 (castRun env .half .single) m (.val x) = .val (resize 32 x) :=
        congrArg Value.val (promote_num env m hx)
      rw [hy, siteValue, castRun_value h, half_double]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, number_mask, hs, (back_16_64 hx).2]
      change Value.val (resize 64 x) = siteValue 64 (castRun env .single .double) k (.val (resize 32 x))
      rw [siteValue, castRun_value ht, single_double]
      simp [via_single hx]
    · rfl

end GMIR.FPConvert
