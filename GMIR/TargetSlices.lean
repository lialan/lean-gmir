import GMIR.Mips
import GMIR.FPInteger
import GMIR.BFloatLower

namespace GMIR.TargetSlices

/-- The MSA address field is a signed ten-bit displacement in element units.
    Both ordered events carry the same 128 bits, including on big endian. -/
theorem msa (scale : Nat) (off baseDelta imm : Int)
    (h : baseDelta + imm = off) (aligned : imm % scale = 0)
    (fits : Mips.fits 10 (imm / scale)) :
    Mips.fits 10 (imm / scale) ∧ ∀ (base : Int) (v : BitVec 128) (src : Option Int),
      let ea := (base + baseDelta + scale * (imm / scale)) % 2^32
      [(false, src.getD ea, v), (true, ea, v)] =
        [(false, src.getD ((base + off) % 2^32), v), (true, (base + off) % 2^32, v)] := by
  refine ⟨fits, ?_⟩
  have eq := Int.emod_add_mul_ediv imm scale
  rw [aligned, Int.zero_add] at eq
  intro base v src
  simp only [eq, Int.add_assoc, h]

/-- Memory is indexed by bytes in address order, then by low bit first.
    Bits above the original memory type can be arbitrary extension bits. -/
def bit (little : Bool) (m : Nat → BitVec 8) (off bytes i : Nat) : Bool :=
  (m (off + if little then i / 8 else bytes - 1 - i / 8)).getLsbD (i % 8)

theorem narrow (little : Bool) (width kept delta : Nat)
    (sub : kept ≤ width) (whole : kept % 8 = 0)
    (offset : delta = if little then 0 else (width + 7) / 8 - kept / 8) :
    delta + kept / 8 ≤ (width + 7) / 8 ∧
    ∀ (m : Nat → BitVec 8) (fill : Nat → Bool) (i : Nat),
      ((if i < width then bit little m 0 ((width + 7) / 8) i else fill i) && decide (i < kept)) =
      (if i < kept then bit little m delta (kept / 8) i else false) := by
  constructor
  · split at offset <;> omega
  intro m fill i
  by_cases hi : i < kept
  · simp only [ite_eq_left hi, ite_eq_left (Nat.lt_of_lt_of_le hi sub), decide_eq_true hi, Bool.and_true, bit]
    cases little <;> simp at offset ⊢
    rw [show (width + 7) / 8 - 1 - i / 8 = delta + (kept / 8 - 1 - i / 8) by omega]
    simp [offset]
  · simp [hi]

/-- A known object retains its base alignment. With only a pointer alignment
    the new alignment must also divide the displacement. -/
theorem address (old new : Int) (delta base required : Nat) (known : Bool)
    (pos : new = old + delta) (bounded : -(2^63) ≤ new ∧ new < 2^63)
    (sub : required ∣ base) (step : known = true ∨ required ∣ delta) :
    new = old + delta ∧ -(2^63) ≤ new ∧ new < 2^63 ∧
    ∀ p : Nat, base ∣ p → required ∣ (if known then p else p + delta) := by
  refine ⟨pos, bounded.1, bounded.2, ?_⟩
  intro p hp
  split
  · exact Nat.dvd_trans sub hp
  · exact Nat.dvd_add (Nat.dvd_trans sub hp) (step.resolve_left (by assumption))

/-- Splitting a little-endian memory transfer at a word boundary preserves
    both the loaded value and the two words written back to memory. -/
theorem split (w : Nat) (_positive : 0 < w) :
    ∀ (lo hi : BitVec w) (x : BitVec (w+w)),
      (hi ++ lo).setWidth w = lo ∧ ((hi ++ lo) >>> w).setWidth w = hi ∧
      (((x >>> w).setWidth w) ++ x.setWidth w) = x := by
  intro lo hi x
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h <;>
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth] <;>
    grind

/-- Check all active lanes, allowing any RTZ result outside the source's
    representable range. Floating-point exception flags are not observed. -/
theorem rtz (lanes src dst : Nat) (signed : Bool) :
    ∀ (scale : Nat) (xs : Fin (scale * lanes) → BitVec src) (i : Fin (scale * lanes)) (y : BitVec dst),
      FloatingFold.integer dst (FPConvert.name signed) (xs i) = some y →
      FloatingFold.saturatingInteger dst signed (xs i) = y := by
  intro scale xs i y ok
  exact FPConvert.integer_saturating ok

/-- With VL=VLMAX, VMSET enables every lane. The inactive value may be
    arbitrary. This also applies to conversions with target-specific NaNs. -/
theorem active (lanes src dst : Nat) :
    ∀ (scale : Nat) (xs : Fin (scale * lanes) → BitVec src)
      (cast : BitVec src → BitVec dst) (inactive : BitVec dst) (i : Fin (scale * lanes)),
      (if i.val < scale * lanes then cast (xs i) else inactive) = cast (xs i) := by
  intros
  exact ite_eq_left (Fin.isLt _)

/-- A bf16 lane has its 16 bits in the high half of a binary32 word. -/
theorem widen (lanes : Nat) :
    ∀ (scale : Nat) (xs : Fin (scale * lanes) → BitVec 16) (i : Fin (scale * lanes)),
      let x := (xs i).toNat
      castValue .bfloat .single x = x * 65536 ∧
      castValue .single .double (castValue .bfloat .single x) = castValue .bfloat .double x := by
  intros
  simp only [castValue, ite_true, show FPFormat.single ≠ .bfloat by decide,
    show FPFormat.double ≠ .bfloat by decide, show FPFormat.double ≠ .single by decide, ite_false]
  exact ⟨trivial, rfl⟩

theorem roundSingle (lanes : Nat) :
    ∀ (scale : Nat) (xs : Fin (scale * lanes) → BitVec 32) (i : Fin (scale * lanes)),
      let x := (xs i).toNat
      FPFormat.single.exponent x ≠ FPFormat.single.top →
      castValue .single .bfloat x = FPFormat.bfloat.round (FPFormat.single.sign x == 1)
        (FPFormat.single.units x * FPFormat.bfloat.one) FPFormat.single.one := by
  intro scale xs i x fin
  rw [castValue, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
  exact bfloat_round_eq (xs i).isLt fin

private theorem nearest_nat (a h : Nat) (pos : 0 < h) (neg : Bool) :
    (BFloat.nearest a h).toNat = FloatingFold.roundQuotient 1 neg a (2*h) := by
  simp only [BFloat.nearest, show (2 : Int) * h = ((2*h : Nat) : Int) by simp, ← Int.natCast_ediv, ← Int.natCast_emod,
    FloatingFold.roundQuotient, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  have nonneg : 0 ≤ (a : Int) / ((2*h : Nat) : Int) := Int.ediv_nonneg (by omega) (by omega)
  split <;> split <;> omega

set_option exponentiation.threshold 1100 in
/-- ROD to a 24-bit significand followed by RNE to eight bits. Use a common
    exponent bin, including the shared subnormal bin. Clamp overflow at the
    destination. This describes the intermediate in units, not its encoding. -/
def rodBFloat (x : Nat) : Nat :=
  let n := FPFormat.double.units x * FPFormat.bfloat.one
  let shift := (n / FPFormat.double.one).log2 - 7
  let d := 2^1058 * 2^shift
  let odd := BFloat.jam n d
  let bits := shift * 128 + (BFloat.nearest odd 32768).toNat
  (if FPFormat.double.sign x == 1 then 32768 else 0) + min bits 32640

set_option exponentiation.threshold 1100 in
theorem rod (lanes : Nat) :
    ∀ (scale : Nat) (xs : Fin (scale * lanes) → BitVec 64) (i : Fin (scale * lanes)),
      let x := (xs i).toNat
      FPFormat.double.exponent x ≠ FPFormat.double.top →
      rodBFloat x = castValue .double .bfloat x := by
  intro scale xs i x fin
  rw [castValue, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right fin]
  let n := FPFormat.double.units x * FPFormat.bfloat.one
  let s := (n / FPFormat.double.one).log2 - 7
  let d : Nat := 2^1058 * 2^s
  have pos : 0 < d := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have eq := BFloat.jamRound (n : Int) d 16384 (by omega) (by decide)
  have half : (32768 : Int) * d = ((32768*d : Nat) : Int) := by simp
  have den : FPFormat.double.one <<< s = 2 * (32768*d) := by
    rw [Nat.shiftLeft_eq, show FPFormat.double.one = 65536 * 2^1058 by decide +kernel]
    simp only [d, ← Nat.mul_assoc]
  change _ + min (s * 128 + (BFloat.nearest (BFloat.jam n d) 32768).toNat) 32640 =
    _ + min (s * 128 + FloatingFold.roundQuotient 1 (FPFormat.double.sign x == 1) n
      (FPFormat.double.one <<< s)) 32640
  rw [show (32768 : Int) = 2*16384 by decide, eq, show (2 : Int)*16384 = 32768 by decide,
    half, nearest_nat n _ (by omega) (FPFormat.double.sign x == 1), den]
  rfl

end GMIR.TargetSlices
