import GMIR.FixedDivision
import GMIR.SpecialFolds

namespace GMIR.FixedDivision

variable {wide : Nat}

/-- The signed correction uses the sign of the XOR, after a truncating
    division and remainder. The decrement is performed at the widened width. -/
def floorDiv (expanded : Bool) (a b : BitVec wide) (dividend : Bool := false) :=
  let q := a.sdiv b
  let r := if expanded then a - q * b else a.srem b
  if r ≠ 0 ∧ ((if dividend then a else r) ^^^ b).toInt < 0 then q - 1 else q

/-- A nonzero truncating remainder has the dividend's sign. -/
private theorem correction (a b : BitVec wide) (dividend : Bool) :
    (a.srem b ≠ 0 ∧ ((if dividend then a else a.srem b) ^^^ b).toInt < 0) ↔
    (a.srem b ≠ 0 ∧ (a.srem b ^^^ b).toInt < 0) := by
  cases dividend
  · rfl
  simp only [ite_true, xorSign, Ne, ← BitVec.toInt_inj, BitVec.toInt_srem]
  by_cases ha : 0 ≤ a.toInt
  · have := Int.tmod_nonneg b.toInt ha
    grind
  · have := Int.tmod_nonneg b.toInt (show 0 ≤ -a.toInt by omega)
    rw [Int.neg_tmod] at this
    grind

private theorem halfWidth (hw : 1 < wide) :
    (↑(2^wide : Nat) : Int) = 2^(wide-1) * 2 := by
  rw [Int.natCast_pow, show (↑(2 : Nat) : Int) = 2 by rfl, ← Int.pow_succ,
      show (wide - 1).succ = wide by omega]

private theorem floorDiv_eq (expanded dividend : Bool) (a b : BitVec wide) (hw : 1 < wide)
    (lo : -2^(wide-1) < a.toInt) (hi : a.toInt < 2^(wide-1)) (nz : b.toInt ≠ 0) :
    (floorDiv expanded a b dividend).toInt = a.toInt.fdiv b.toInt := by
  have hn : a ≠ BitVec.intMin wide := by
    intro h
    rw [h, BitVec.toInt_intMin, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right
      (by decide : 1 < 2) (show wide - 1 < wide by omega)), Int.natCast_pow,
      show (↑(2 : Nat) : Int) = 2 by rfl] at lo
    omega
  have hq := BitVec.toInt_sdiv_of_ne_or_ne a b (Or.inl hn)
  have rem : a - a.sdiv b * b = a.srem b := by
    conv =>
      rhs
      rw [← BitVec.ofInt_toInt (x := a.srem b), BitVec.toInt_srem, Int.tmod_def,
        ← hq, Int.mul_comm, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.ofInt_mul]
    simp [BitVec.sub_eq_add_neg]
  have hr : a.srem b ≠ 0 ↔ a.toInt.tmod b.toInt ≠ 0 := by
    rw [← BitVec.toInt_srem, Ne, Ne, ← BitVec.toInt_inj]
    simp
  have habs := Nat.div_le_self a.toInt.natAbs b.toInt.natAbs
  have bound : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by
    rw [Int.natAbs_tdiv]
    exact habs
  rw [← floorAdjust _ _ nz]
  dsimp only [floorDiv, adjust]
  simp only [rem, ite_self, correction a b dividend]
  simp only [hr, xorSign, BitVec.toInt_srem]
  split
  · rw [BitVec.toInt_sub, hq, show (1 : BitVec wide).toInt = 1 from BitVec.toInt_one hw]
    have := halfWidth hw
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · exact hq

/-- One spare bit beyond the scaled input rules out signed division
    overflow and leaves room for the rounding correction. -/
theorem widen (w wide scale : Nat) (s saturate expanded : Bool) (dividend : Bool := false)
    (room : 0 < w ∧ w + scale + (if s then 1 else 0) ≤ wide) (x y : BitVec w) :
    spec s saturate scale x y =
      if integer s y = 0 then none else
        finish w s saturate (if s then
          (floorDiv expanded (x.signExtend wide <<< scale) (y.signExtend wide) dividend).toInt
        else (((x.setWidth wide <<< scale) / y.setWidth wide).toNat : Int)) := by
  have hw : w ≤ wide := by omega
  cases s
  · have bound := Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos scale)
    rw [← Nat.pow_add] at bound
    have lt := Nat.lt_of_lt_of_le bound
      (Nat.pow_le_pow_right (by decide) (show w + scale ≤ wide by omega))
    simp only [spec, integer, Bool.false_eq_true, ite_false, BitVec.toNat_udiv,
      BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le hw,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt]
    have nn : (0:Int) ≤ ↑x.toNat * 2^scale := Int.mul_nonneg (by omega) (Int.pow_nonneg (by decide))
    rw [Int.fdiv_eq_tdiv_of_nonneg nn (by omega)]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    simp
  · simp only [ite_true] at room
    simp only [spec, integer, ite_true]
    split
    · rfl
    · rename_i h
      have pos : (0 : Int) < 2^scale := Int.pow_pos (by decide)
      have hl := Int.mul_le_mul_of_nonneg_right (BitVec.le_toInt x) (Int.le_of_lt pos)
      have hu := Int.mul_lt_mul_of_pos_right (BitVec.toInt_lt (x := x)) pos
      rw [Int.neg_mul, ← Int.pow_add] at hl
      rw [← Int.pow_add] at hu
      have strict := Int.pow_lt_pow_of_lt (by decide : (1:Int) < 2)
        (show w - 1 + scale < wide - 1 by omega)
      have ha : (x.signExtend wide <<< scale).toInt = x.toInt * 2^scale := by
        rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul,
          BitVec.toInt_signExtend_of_le hw, BitVec.toInt_twoPow,
          ite_eq_right (by omega), ite_eq_right (by omega)]
        have := halfWidth (wide := wide) (by omega)
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hb := BitVec.toInt_signExtend_of_le (x := y) hw
      rw [floorDiv_eq expanded dividend _ _ (by omega) (by omega) (by omega) (by omega), ha, hb]

/-- Only defined source executions constrain the widened result. -/
theorem lowerWide (w wide scale : Nat) (s saturate expanded : Bool) (dividend : Bool := false)
    (room : 0 < w ∧ w + scale + (if s then 1 else 0) ≤ wide) (x y z : BitVec w)
    (defined : spec s saturate scale x y = some z) :
    let q := if s then (floorDiv expanded (x.signExtend wide <<< scale) (y.signExtend wide) dividend).toInt
             else (((x.setWidth wide <<< scale) / y.setWidth wide).toNat : Int)
    (if saturate then sat w s q else BitVec.ofInt w q) = z := by
  rw [widen w wide scale s saturate expanded dividend room] at defined
  unfold finish at defined
  dsimp only
  split at defined
  · contradiction
  · cases saturate <;> simp at defined ⊢ <;> grind

/-- A pair of signed selects clamps before the final truncation. -/
theorem signedClamp (w wide : Nat) (lo hi : BitVec wide)
    (bounds : w ≤ wide ∧ lo.toInt = -2^(w-1) ∧ hi.toInt = 2^(w-1) - 1)
    (q : BitVec wide) :
    let t := if q.toInt < hi.toInt then q else hi
    (if t.toInt > lo.toInt then t else lo).setWidth w = sat w true q.toInt := by
  obtain ⟨h, low, high⟩ := bounds
  simp only [sat, ite_true]
  rw [SpecialFolds.truncInt h, ← low, ← high]
  congr 1
  split <;> split <;> omega

/-- Unsigned division only needs an upper bound. -/
theorem unsignedClamp (w wide : Nat) (hi : BitVec wide)
    (bound : (hi.toNat : Int) = 2 * 2^(w-1) - 1) (q : BitVec wide) :
    (if q.toNat < hi.toNat then q else hi).setWidth w = sat w false q.toNat := by
  have trunc (v : BitVec wide) : v.setWidth w = BitVec.ofInt w v.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast]
  simp only [sat, Bool.false_eq_true, ite_false, ← bound]
  rw [trunc]
  congr 1
  split <;> omega

/-- The narrow path splits the scale between an exact left shift and
    an exact right shift. The caller must also ensure the machine
    quotient is representable before using a non-saturating divide. -/
theorem splitScale (a b : Int) (l r : Nat) (exactDiv : (2:Int)^r ∣ b) :
    (a * 2^(l+r)).fdiv b = (a * 2^l).fdiv (b / 2^r) := by
  rw [Int.pow_add, ← Int.mul_assoc]
  conv => lhs; arg 2; rw [← Int.ediv_mul_cancel exactDiv]
  exact Int.mul_fdiv_mul_of_pos_left _ _ (Int.pow_pos (by decide))

/-- With no fractional bits unsigned division never needs saturation. -/
theorem unsignedZero (w : Nat) (hw : 0 < w) (saturate : Bool) (x y z : BitVec w)
    (defined : spec false saturate 0 x y = some z) :
    y ≠ 0 ∧ x / y = z := by
  rw [widen w w 0 false saturate false false (by simp [hw])] at defined
  simp only [integer, Bool.false_eq_true, ite_false, BitVec.setWidth_eq,
    BitVec.shiftLeft_zero, finish] at defined
  split at defined
  · contradiction
  · rename_i nz
    refine ⟨by intro h; simp [h] at nz, ?_⟩
    have hi := (x / y).isLt
    rw [show 2^w = 2^(w-1)*2 by rw [← Nat.pow_succ]; congr; omega] at hi
    have eq : BitVec.ofInt w (x / y).toNat = x / y := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, ← Int.natCast_emod]
      rw [Nat.mod_eq_of_lt (x / y).isLt, Int.toNat_natCast]
    have upper : ((x / y).toNat : Int) ≤ 2 * 2^(w-1) - 1 := by
      rw [show (2:Int)^(w-1) = ↑((2:Nat)^(w-1)) by simp]
      omega
    cases saturate <;> simp only [sat, Bool.false_eq_true, ite_false, ite_true,
      Int.min_eq_left upper, Int.max_eq_right (Int.natCast_nonneg _), eq, Option.some.injEq] at defined <;> exact defined

/-- In the signed, non-saturating case a defined result excludes min / -1. -/
theorem signedZero (w : Nat) (hw : 1 < w) (expanded : Bool) (dividend : Bool := false) (x y z : BitVec w)
    (defined : spec true false 0 x y = some z) :
    y ≠ 0 ∧ (x ≠ BitVec.intMin w ∨ y ≠ BitVec.allOnes w) ∧ floorDiv expanded x y dividend = z := by
  simp only [spec, finish, integer, ite_true, Bool.false_eq_true, ite_false,
    Int.pow_zero, Int.mul_one] at defined
  split at defined
  · contradiction
  rename_i nz
  split at defined
  · rename_i repr
    have qeq : (x.sdiv y) = BitVec.ofInt w (x.toInt.tdiv y.toInt) := by
      rw [← BitVec.toInt_inj, BitVec.toInt_sdiv, BitVec.toInt_ofInt]
    have safe : x ≠ BitVec.intMin w ∨ y ≠ BitVec.allOnes w := by
      by_cases h : x = BitVec.intMin w
      · right
        intro e
        rw [h, e, BitVec.toInt_allOnes, ite_eq_left (by omega : 0 < w), BitVec.toInt_intMin,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)),
          Int.natCast_pow, show (↑(2 : Nat) : Int) = 2 by rfl] at repr
        have bound := BitVec.toInt_lt (x := BitVec.ofInt w ((-(2:Int)^(w-1)).fdiv (-1)))
        simp at repr bound
        omega
      · exact Or.inl h
    refine ⟨by intro h; simp [h] at nz, safe, ?_⟩
    have rem : x - x.sdiv y * y = x.srem y := by
      conv =>
        rhs
        rw [← BitVec.ofInt_toInt (x := x.srem y), BitVec.toInt_srem, Int.tmod_def,
          Int.mul_comm, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]
      simp [BitVec.sub_eq_add_neg, qeq]
    have hr : x.srem y ≠ 0 ↔ x.toInt.tmod y.toInt ≠ 0 := by
      rw [← BitVec.toInt_srem, Ne, Ne, ← BitVec.toInt_inj]
      simp
    rw [Option.some.inj defined |>.symm, ← floorAdjust _ _ nz]
    simp only [floorDiv, rem, ite_self, correction x y dividend]
    simp only [hr, xorSign, BitVec.toInt_srem, adjust]
    rw [qeq]
    split <;> simp [Int.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  · contradiction

/-- A sign-extended dividend leaves enough room for a same-width shift. -/
theorem signedExtend (w narrow scale : Nat) (expanded : Bool) (dividend : Bool := false)
    (room : 1 < w ∧ 1 < narrow ∧ narrow + scale ≤ w) (x y z : BitVec w)
    (defined : spec true false scale ((x.setWidth narrow).signExtend w) y = some z) :
    let a := (x.setWidth narrow).signExtend w <<< scale
    y ≠ 0 ∧ (a ≠ BitVec.intMin w ∨ y ≠ BitVec.allOnes w) ∧ floorDiv expanded a y dividend = z := by
  let v := x.setWidth narrow
  have hw : narrow ≤ w := by omega
  have shift : (v.signExtend w <<< scale).toInt = v.toInt * 2^scale := by
    have pos : (0 : Int) < 2^scale := Int.pow_pos (by decide)
    have hl := Int.mul_le_mul_of_nonneg_right (BitVec.le_toInt v) (Int.le_of_lt pos)
    have hu := Int.mul_lt_mul_of_pos_right (BitVec.toInt_lt (x := v)) pos
    rw [Int.neg_mul, ← Int.pow_add] at hl
    rw [← Int.pow_add] at hu
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show narrow - 1 + scale ≤ w - 1 by omega)
    have bound : (2:Int)^(narrow-1+scale) ≤ 2^(w-1) := by simpa using Int.ofNat_le.mpr hpow
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul,
        BitVec.toInt_signExtend_of_le hw, BitVec.toInt_twoPow, ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have := halfWidth (wide := w) room.1
    exact Int.bmod_eq_of_le (by omega) (by omega)
  apply signedZero w room.1 expanded dividend
  unfold v at shift
  simpa only [spec, integer, ite_true, shift, BitVec.toInt_signExtend_of_le hw,
    Int.pow_zero, Int.mul_one] using defined

/-- A constant denominator divisible by the scale can be reduced exactly. -/
theorem signedConstant (w scale : Nat) (expanded : Bool) (dividend : Bool := false) (b d : BitVec w)
    (h : 1 < w ∧ b.toInt = d.toInt * 2^scale) (x z : BitVec w)
    (defined : spec true false scale x b = some z) :
    d ≠ 0 ∧ (x ≠ BitVec.intMin w ∨ d ≠ BitVec.allOnes w) ∧ floorDiv expanded x d dividend = z := by
  apply signedZero w h.1 expanded dividend
  have hp : (0:Int) < 2^scale := Int.pow_pos (by decide)
  simpa only [spec, integer, ite_true, h.2, Int.mul_fdiv_mul_of_pos_left _ _ hp,
    Int.mul_eq_zero, Int.ne_of_gt hp, or_false, Int.pow_zero, Int.mul_one] using defined

theorem truncationWrong :
    floorDiv false (-256 : BitVec 64) 3 ≠ (-256 : BitVec 64).sdiv 3 := by decide

/-- Only bit zero of a widened predicate reaches the lane select. -/
theorem maskSelect (w : Nat) (p x y : BitVec w) :
    let m := (p.setWidth 1).signExtend w
    ((x &&& m) ||| (y &&& (m ^^^ BitVec.allOnes w))) =
      if p.getLsbD 0 then x else y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit : ((p.setWidth 1).signExtend w).getLsbD i = p.getLsbD 0 := by
    rw [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
    by_cases h : i < 1
    · have : i = 0 := by omega
      subst i
      simp [hi]
    · simp [hi, h]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_allOnes, bit]
  cases hp : p.getLsbD 0 <;> simp [hi]

/-- Small fixed-point values promoted into a register. The comparison
    operands and the remainder retain the intermediate double width. -/
def promoted (w wide scale : Nat) (s saturate : Bool) (x y : BitVec w) : BitVec wide :=
  let a := (if s then x.signExtend wide else x.setWidth wide) <<< scale
  let b := if s then y.signExtend wide else y.setWidth wide
  if s then
    let q := a.sdiv b
    let r := (a - q * b).setWidth (2*w)
    let v := if r ≠ 0 ∧ ((a.toInt < 0) ↔ 0 ≤ b.toInt) then q - 1 else q
    let hi := BitVec.ofInt wide (2^(w-1) - 1)
    let lo := BitVec.ofInt wide (-2^(w-1))
    let t := if (v.setWidth (2*w)).toInt < hi.toInt then v else hi
    if saturate then (if (t.setWidth (2*w)).toInt > lo.toInt then t else lo) else v
  else
    let q := a / b
    let hi := BitVec.ofNat wide (2^w - 1)
    if saturate && decide (q ≥ hi) then hi else q

def agrees (w wide scale : Nat) (s saturate : Bool) (x y : BitVec w) : Bool :=
  match spec s saturate scale x y with
  | none => true
  | some z => (promoted w wide scale s saturate x y).setWidth w == z

theorem promote (w wide scale : Nat) (s saturate : Bool)
    (ok : ∀ i j : Fin (2^w), agrees w wide scale s saturate ⟨i⟩ ⟨j⟩)
    (x y z : BitVec w) (defined : spec s saturate scale x y = some z) :
    (promoted w wide scale s saturate x y).setWidth w = z := by
  have h : agrees w wide scale s saturate x y := ok x.toFin y.toFin
  simpa [agrees, defined] using h

end GMIR.FixedDivision
