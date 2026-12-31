import GMIR.AMDGPUScan
import GMIR.FPInteger

namespace GMIR.AMDGPUGMIR
open FPConvert FloatingFold FPBits FPRound

/-- Register bit order, independent of memory layout. -/
def selectedByte (k : Fin 4) (x : BitVec 32) := (x >>> (8 * k.val)) &&& 255

def ubyte (k : Fin 4) : Value 32 → Value 32
  | .poison => .poison
  | .val x => .val (fromInteger 32 (selectedByte k x).toNat)

theorem ubyte_poison (k : Fin 4) (x : Value 32) : ubyte k x = .poison ↔ x = .poison := by
  cases x <;> simp [ubyte]

theorem byte_bound (k : Fin 4) (x : BitVec 32) : (selectedByte k x).toNat ≤ 255 :=
  and_le _ _ _ (by decide)

/-- Finiteness, nonnegative sign and exact value in units of the least binary32 subnormal. -/
theorem exact_byte (n : Nat) (h : n ≤ 255) :
    let y := fromInteger 32 n
    magnitude y < infinity 32 ∧ y.msb = false ∧ units y = n * 2^149 := by
  have bound : n ≤ exactLimit 32 := by rw [exactLimit_single]; omega
  have sc : scale 32 = 2^149 := by decide +kernel
  have fit : Fits 32 (n * scale 32) := by rw [sc]; exact exact_fits bound
  have lt := exact_pattern bound sc (by decide +kernel)
  have p := pack_fits false (b := 1) (by decide) fit lt
  rw [Nat.mul_one] at p
  dsimp only
  rw [fromInteger_eq (by decide), Int.natAbs_natCast, show decide ((n : Int) < 0) = false by simp, p]
  rw [withSign_magnitude (by decide) false (infinity_lt 32 lt),
      withSign_msb (by decide) false (infinity_lt 32 lt), units_pattern (by decide) false fit lt]
  exact ⟨lt, rfl, by rw [sc]⟩

theorem positive_zero (k : Fin 4) (x : BitVec 32) (h : selectedByte k x = 0) :
    ubyte k (.val x) = .val 0 := by rw [ubyte, h]; rfl

/-- Equality of only the selected eight bits suffices for arbitrary 32-bit words. -/
theorem unselected (k : Fin 4) (x y : BitVec 32)
    (h : x.extractLsb' (8 * k.val) 8 = y.extractLsb' (8 * k.val) 8) :
    ubyte k (.val x) = ubyte k (.val y) := by
  have extract (z : BitVec 32) :
      selectedByte k z = (z.extractLsb' (8 * k.val) 8).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [selectedByte, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      BitVec.extractLsb'_toNat, show (255 : BitVec 32).toNat = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [ubyte, ubyte, extract, h, extract]

/-- ANYEXT may choose any upper bits. Only a selector wholly below the cut can ignore them. -/
theorem anyext_byte (k : Fin 4) (x y : BitVec 32) (w : Nat) (inside : 8 * k.val + 8 ≤ w)
    (low : x.setWidth w = y.setWidth w) : ubyte k (.val x) = ubyte k (.val y) := by
  apply unselected
  rw [← BitVec.extractLsb'_setWidth_of_le (b := x) inside, low,
      BitVec.extractLsb'_setWidth_of_le inside]

def byteOpcode : Fin 4 → String
  | 0 => "G_AMDGPU_CVT_F32_UBYTE0"
  | 1 => "G_AMDGPU_CVT_F32_UBYTE1"
  | 2 => "G_AMDGPU_CVT_F32_UBYTE2"
  | 3 => "G_AMDGPU_CVT_F32_UBYTE3"

theorem byte_value (k : Fin 4) (x : Value 32) :
    convert false (Op.and.eval (shift (· >>> ·) x (.val (BitVec.ofNat 32 (8 * k.val)))) (.val 255)) =
      ubyte k x := by
  have lt : 8 * k.val < 32 := by omega
  cases x <;> simp [convert, Op.eval, band, strict, shift, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show 8 * k.val < 2^32 by omega), lt, ubyte, selectedByte]

theorem ubyte_steps (k : Fin 4) (w a n b dst : Nat)
    (_width : w = 32) (_fresh : n ≠ a ∧ n ≠ dst ∧ b ≠ a ∧ b ≠ n ∧ b ≠ dst) :
    TypedExpansion (byteOpcode k) 32 dst [(32, n), (32, b)] (fun s => ubyte k (s 32 a))
      [⟨32, n, .lshr (.input a) (.lit (BitVec.ofNat 32 (8 * k.val)))⟩,
       ⟨32, b, .bin .and (.input n) (.lit 255)⟩,
       ⟨32, dst, .toFP false (.input b : Expr 32)⟩] := by
  constructor
  intro s
  let y := shift (· >>> ·) (s 32 a) (.val (BitVec.ofNat 32 (8 * k.val)))
  let t := s.set 32 n y
  let u := t.set 32 b (Op.and.eval y (.val 255))
  refine ⟨u.set 32 dst (ubyte k (s 32 a)), ?_, Regs.set_same .., ?_⟩
  · simp only [execInsts, Inst.exec, Expr.traps, Expr.eval, Regs.env, Bool.false_eq_true,
      ↓reduceIte, Regs.set_same, byte_value]
    rfl
  · intro v i hi
    simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at hi
    rw [Regs.set_other _ _ _ _ _ _ (by grind)]
    unfold u
    rw [Regs.set_other _ _ _ _ _ _ (by grind)]
    exact Regs.set_other _ _ _ _ _ _ (by grind)

/-- The choice planner represents ANYEXT as a join with a defined, masked coin.
    A disjoint demand removes only that use of the coin. -/
theorem disjoint_choice (x coin : Value 32) (hi mask : BitVec 32)
    (defined : (coin != .poison) = true) (disjoint : hi &&& mask = 0) :
    Op.and.eval (Op.or.eval x (Op.and.eval coin (.val hi))) (.val mask) =
      Op.and.eval x (.val mask) := by
  cases coin <;> cases x <;> simp [Op.eval, band, bor, strict] at *
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, disjoint, BitVec.and_zero, BitVec.or_zero]

theorem shift_zero (x : Value 32) : shift (· >>> ·) x (.val (0#32)) = x := by
  cases x <;> simp [shift]

theorem mask_twice (x : Value 32) (m : BitVec 32) :
    Op.and.eval (Op.and.eval x (.val m)) (.val m) = Op.and.eval x (.val m) := by
  cases x <;> simp [Op.eval, band, strict, BitVec.and_assoc]

theorem high_mask (x : Value 32) :
    Op.and.eval (shift (· >>> ·) x (.val (24#32))) (.val (255#32)) = shift (· >>> ·) x (.val (24#32)) := by
  cases x <;> simp [shift, Op.eval, band, strict]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (255#32).toNat = 2^8 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

/-- A byte of an ANYEXT below the cut does not depend on the choice of the upper bits. -/
theorem anyext_low {v : Nat} (y : Value v) (c : BitVec 32) (h : 8 ≤ v) :
    Op.and.eval (anyext y c) (.val (255#32)) = Op.and.eval (resizeVal false y) (.val (255#32)) := by
  cases y with
  | poison => rfl
  | val y =>
    simp only [anyext, Op.eval, band, strict, resizeVal, Bool.false_eq_true, ite_false]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have low : (255#32).getLsbD i = decide (i < 8) := by
      have : 255#32 = (BitVec.allOnes 8).setWidth 32 := by decide
      rw [this, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi]
    by_cases lt : i < 8
    · have : i < v := by omega
      simp [hi, this]
    · simp [low, lt]

theorem anyext_second {v : Nat} (y : Value v) (c : BitVec 32) (h : 16 ≤ v) :
    Op.and.eval (shift (· >>> ·) (anyext y c) (.val (8#32))) (.val (255#32)) =
      Op.and.eval (shift (· >>> ·) (resizeVal false y) (.val (8#32))) (.val (255#32)) := by
  cases y with
  | poison => rfl
  | val y =>
    simp only [anyext, Op.eval, band, strict, resizeVal, shift, Bool.false_eq_true, ite_false,
      show (8#32).toNat < 32 by decide, ite_true]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have low : (255#32).getLsbD i = decide (i < 8) := by
      have : 255#32 = (BitVec.allOnes 8).setWidth 32 := by decide
      rw [this, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi]
    by_cases lt : i < 8
    · have a : 8 + i < v := by omega
      have b : 8 + i < 32 := by omega
      simp [hi, a, b]
    · simp [low, lt]

/-- Remove the parts of a byte conversion that have no effect: a shift by zero, a second mask, a mask after a shift
    by 24, and the free bits of an ANYEXT. The goal has the strict form of the mask. -/
macro "byteFold" : tactic => `(tactic| (
  have twice := mask_twice
  have high := high_mask
  have low := @anyext_low
  have second := @anyext_second
  simp only [Op.eval, band] at twice high low second
  simp (disch := decide) only [shift_zero, twice, high, low, second]))

end GMIR.AMDGPUGMIR
