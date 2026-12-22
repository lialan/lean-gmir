import GMIR.Flags

/-!
Pointers, objects, conversions and alignment (28A01 to 28A08).

An address is a bit vector of the pointer width. `integration/region_pointer.py`
replaces each supported pointer operation by integer operations on addresses.
The theorems here give the reasons for these replacements and their limits:

* `ptrAdd` adds in the index width and keeps the higher bits. It is the integer
  addition only if both widths are equal (`ptrAdd_eq_add`).
* To form an address is defined for each offset. Only an access needs an object
  (`Object.read`), so an address outside an object has no undefined behavior.
* Equal addresses do not give equal permissions (`address_is_not_permission`).
* `alignDown` gives exactly the aligned addresses, so an object with a known
  alignment is `alignDown k raw` for an unknown `raw`.
-/

namespace GMIR.Pointer

/-! ## Address arithmetic -/

/-- Add an offset of the index width `iw`. The bits above the index do not change. -/
def ptrAdd {w iw : Nat} (p : BitVec w) (o : BitVec iw) : BitVec w :=
  BitVec.ofNat w (p.toNat / 2 ^ iw * 2 ^ iw + (p.toNat + o.toNat) % 2 ^ iw)

theorem ptrAdd_toNat {w iw : Nat} (le : iw ≤ w) (p : BitVec w) (o : BitVec iw) :
    (ptrAdd p o).toNat = p.toNat / 2 ^ iw * 2 ^ iw + (p.toNat + o.toNat) % 2 ^ iw := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have hp := p.isLt
  have pos : 0 < 2 ^ iw := Nat.two_pow_pos iw
  have hm := Nat.mod_lt (p.toNat + o.toNat) pos
  have hq : p.toNat / 2 ^ iw < 2 ^ d := by
    apply Nat.div_lt_of_lt_mul
    rwa [← Nat.pow_add]
  have top : p.toNat / 2 ^ iw * 2 ^ iw + 2 ^ iw ≤ 2 ^ (iw + d) := by
    have := Nat.mul_le_mul_right (2 ^ iw) (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul, ← Nat.pow_add, Nat.add_comm d iw] at this
    exact this
  simp only [ptrAdd, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- With equal widths the operation is the integer addition. This is the only case that the reader accepts. -/
theorem ptrAdd_eq_add {w : Nat} (p o : BitVec w) : ptrAdd p o = p + o := by
  apply BitVec.eq_of_toNat_eq
  rw [ptrAdd_toNat (Nat.le_refl w), BitVec.toNat_add, Nat.div_eq_of_lt p.isLt]
  simp

/-- The bits above the index stay. -/
theorem ptrAdd_high {w iw : Nat} (le : iw ≤ w) (p : BitVec w) (o : BitVec iw) :
    (ptrAdd p o).toNat / 2 ^ iw = p.toNat / 2 ^ iw := by
  have pos : 0 < 2 ^ iw := Nat.two_pow_pos iw
  rw [ptrAdd_toNat le, Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt (Nat.mod_lt _ pos), Nat.add_zero]

theorem ptrAdd_low {w iw : Nat} (le : iw ≤ w) (p : BitVec w) (o : BitVec iw) :
    (ptrAdd p o).toNat % 2 ^ iw = (p.toNat + o.toNat) % 2 ^ iw := by
  rw [ptrAdd_toNat le, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]

/-- 28A01: two steps are one step with the sum of the offsets, for each index width, base and offset. -/
theorem ptrAdd_chain {w iw : Nat} (le : iw ≤ w) (p : BitVec w) (a b : BitVec iw) :
    ptrAdd (ptrAdd p a) b = ptrAdd p (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [ptrAdd_toNat le (ptrAdd p a), ptrAdd_high le, ptrAdd_toNat le p (a + b)]
  congr 1
  rw [Nat.add_mod, ptrAdd_low le, BitVec.toNat_add, ← Nat.add_mod, Nat.add_mod p.toNat (_ % _),
    Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

theorem ptrAdd_zero {w iw : Nat} (le : iw ≤ w) (p : BitVec w) : ptrAdd p 0#iw = p := by
  apply BitVec.eq_of_toNat_eq
  rw [ptrAdd_toNat le]
  simpa [Nat.mul_comm] using Nat.div_add_mod p.toNat (2 ^ iw)

/-- 28A02: an offset and its negation give the base again, also if the address between them is outside each object. -/
theorem ptrAdd_back {w iw : Nat} (le : iw ≤ w) (p : BitVec w) (o : BitVec iw) :
    ptrAdd (ptrAdd p o) (-o) = p := by
  rw [ptrAdd_chain le, BitVec.add_right_neg, ptrAdd_zero le]

/-- 28A03: with 160 bits and a 32-bit index (the buffer fat pointer), an addition of the full width is
    wrong. It carries into bit 32. -/
theorem full_width_add_is_wrong :
    ptrAdd (0xffffffff#160) (1#32) = 0#160 ∧ 0xffffffff#160 + (1#32).setWidth 160 = 0x100000000#160 := by
  decide +kernel

/-- An offset with more bits than the index has no meaning of its own: only the low bits count. -/
theorem index_is_modular {w iw : Nat} (le : iw ≤ w) (p : BitVec w) (a b : BitVec iw) :
    ptrAdd p a = ptrAdd p b ↔ a = b := by
  constructor
  · intro h
    have same := congrArg (fun q : BitVec w => q.toNat % 2 ^ iw) h
    simp only [ptrAdd_low le] at same
    apply (BitVec.add_right_inj (p.setWidth iw)).mp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth]
    simpa [Nat.add_mod] using same
  · rintro rfl
    rfl

/-! ## Objects -/

/-- One live allocation of the address space with `w` bits. It does not wrap around the address space. -/
structure Object (w : Nat) where
  base : BitVec w
  size : Nat
  fits : base.toNat + size ≤ 2 ^ w

abbrev Memory (w : Nat) := BitVec w → BitVec 8

/-- A pointer has an address and the object that it may access. -/
structure Ptr (w : Nat) where
  object : Object w
  address : BitVec w

def Ptr.add {w : Nat} (p : Ptr w) (o : BitVec w) : Ptr w := { p with address := p.address + o }

/-- The object contains the `n` bytes at the address. -/
def Ptr.mayAccess {w : Nat} (p : Ptr w) (n : Nat) : Prop :=
  p.object.base.toNat ≤ p.address.toNat ∧ p.address.toNat + n ≤ p.object.base.toNat + p.object.size

instance {w : Nat} (p : Ptr w) (n : Nat) : Decidable (p.mayAccess n) := by unfold Ptr.mayAccess; infer_instance

/-- Read one byte. `none` is undefined behavior. -/
def Ptr.read {w : Nat} (p : Ptr w) (m : Memory w) : Option (BitVec 8) :=
  if p.mayAccess 1 then some (m p.address) else none

/-- The address at an offset inside an object is the integer sum. The one-past address can wrap to zero. -/
theorem Object.address {w : Nat} (x : Object w) {o : Nat} (h : o < x.size) :
    (x.base + BitVec.ofNat w o).toNat = x.base.toNat + o := by
  have := x.fits
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- 28A04: two offsets inside one object are two addresses. -/
theorem Object.offsets_differ {w : Nat} (x : Object w) {a b : Nat} (ha : a < x.size) (hb : b < x.size) (h : a ≠ b) :
    x.base + BitVec.ofNat w a ≠ x.base + BitVec.ofNat w b := fun e =>
  h (by have := congrArg BitVec.toNat e; rw [x.address ha, x.address hb] at this; omega)

/-- Two objects that share no byte. A different name is no reason for this. -/
def Object.Apart {w : Nat} (x y : Object w) : Prop :=
  x.base.toNat + x.size ≤ y.base.toNat ∨ y.base.toNat + y.size ≤ x.base.toNat

/-- 28A04: addresses inside two objects that are apart differ. -/
theorem Object.Apart.addresses_differ {w : Nat} {x y : Object w} (h : x.Apart y) {a b : Nat} (ha : a < x.size)
    (hb : b < y.size) : x.base + BitVec.ofNat w a ≠ y.base + BitVec.ofNat w b := fun e => by
  have := congrArg BitVec.toNat e
  rw [x.address ha, y.address hb] at this
  rcases h with h | h <;> omega

/-- 28A04: two offsets from one base differ at each place of the object, or at none. A refutation shows one place. With
    this theorem it holds for the place that the compiler selects. -/
theorem offsets_differ_at_each_place {w : Nat} (x y a b : BitVec w) : x + a ≠ x + b ↔ y + a ≠ y + b := by
  rw [ne_eq, ne_eq, BitVec.add_right_inj, BitVec.add_right_inj]

/-- 28A04: the distance of two objects is no property of the objects. Two frames with the objects of 16 bytes show it:
    the second one has a gap. So a difference at one place is no refutation for another place. -/
theorem distance_depends_on_the_place :
    let a : Object 32 := ⟨4096, 16, by decide⟩
    let b : Object 32 := ⟨4112, 16, by decide⟩
    let c : Object 32 := ⟨4128, 16, by decide⟩
    a.Apart b ∧ a.Apart c ∧ b.base - a.base = 16 ∧ c.base - a.base ≠ 16 :=
  ⟨.inl (by decide), .inl (by decide), by decide, by decide⟩

/-- 28A01: `p + 4 + 8` and `p + 12` read one byte, for each object, memory and address. -/
theorem read_chain {w : Nat} (p : Ptr w) (m : Memory w) (a b : BitVec w) :
    ((p.add a).add b).read m = (p.add (a + b)).read m := by
  have : (p.add a).add b = p.add (a + b) := by simp [Ptr.add, BitVec.add_assoc]
  rw [this]

/-- 28A01: `p + 11` is wrong for each `p` with both bytes. One memory with two different bytes shows it. -/
theorem read_adjacent_differs {w : Nat} (p : Ptr w) (a b : BitVec w) (h : a ≠ b)
    (ha : (p.add a).mayAccess 1) (hb : (p.add b).mayAccess 1) :
    ∃ m : Memory w, (p.add a).read m ≠ (p.add b).read m := by
  refine ⟨fun x => if x = p.address + a then 1 else 0, ?_⟩
  have ne : p.address + b ≠ p.address + a := fun e => h ((BitVec.add_right_inj p.address).mp e).symm
  simp only [Ptr.read, ite_eq_left ha, ite_eq_left hb]
  simp [Ptr.add, ne]

/-- 28A02: an address outside the object is an ordinary value. The access is undefined, and the way back is defined. -/
theorem form_outside_object :
    let x : Object 32 := ⟨16, 8, by decide⟩
    let p : Ptr 32 := ⟨x, 16⟩
    (p.add 100).read (fun _ => 0) = none ∧ (p.add (-1)).read (fun _ => 0) = none ∧
      (p.add 8).read (fun _ => 0) = none ∧ (p.add 7).read (fun _ => 0) = some 0 ∧
      ((p.add 100).add (-100)).read (fun _ => 0) = some 0 := by
  decide +kernel

/-! ## Conversions -/

/-- 28A05: the address bits do not give the permission. The two pointers have one address. The first one is
    one past its object, and the second one is the base of the next object. -/
theorem address_is_not_permission :
    ∃ p q : Ptr 32, p.address = q.address ∧ p.object.Apart q.object ∧ q.mayAccess 1 ∧ ¬ p.mayAccess 1 :=
  ⟨⟨⟨16, 8, by decide⟩, 24⟩, ⟨⟨24, 8, by decide⟩, 24⟩, rfl, .inl (by decide), by decide, by decide⟩

/-- 28A05: the way through a narrower integer keeps the address exactly if the lost bits are zero. -/
theorem narrow_round_trip {w v : Nat} (p : BitVec w) :
    (p.setWidth v).setWidth w = p ↔ p.toNat < 2 ^ v := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at this
    have small := Nat.mod_lt p.toNat (Nat.two_pow_pos v)
    have := Nat.mod_le (p.toNat % 2 ^ v) (2 ^ w)
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt p.isLt]

/-- The null pointers of AMDGPUAddrSpace.h: 0 in the spaces 0, 1 and 4, and -1 in the spaces 3 and 5. -/
def flatNull : BitVec 64 := 0
def segmentNull : BitVec 32 := -1

/-- The cast from the local space, with the high address half `aperture`. The aperture is state of the machine
    and not an operand. AMDGPULegalizerInfo.cpp, legalizeAddrSpaceCast, builds this select. -/
def localToFlat (aperture p : BitVec 32) : BitVec 64 := if p = segmentNull then flatNull else aperture ++ p
def flatToLocal (f : BitVec 64) : BitVec 32 := if f = flatNull then segmentNull else f.setWidth 32

theorem append_bit (a p : BitVec 32) (i : Nat) :
    (a ++ p).getLsbD i = if i < 32 then p.getLsbD i else a.getLsbD (i - 32) := BitVec.getLsbD_append

theorem append_low (a p : BitVec 32) : (a ++ p).setWidth 32 = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, append_bit]
  simp [hi]

theorem append_high {a b p q : BitVec 32} (h : a ++ p = b ++ q) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x => BitVec.getLsbD x (i + 32)) h
  simp only [append_bit, show ¬ i + 32 < 32 by omega, ite_false, Nat.add_sub_cancel] at this
  exact this

/-- 28A07: null maps to null in both directions. -/
theorem local_null (aperture : BitVec 32) :
    localToFlat aperture segmentNull = flatNull ∧ flatToLocal flatNull = segmentNull := by
  simp [localToFlat, flatToLocal]

/-- 28A07: from local to flat and back is the identity, null included, if the aperture is not zero. -/
theorem local_round_trip (aperture p : BitVec 32) (h : aperture ≠ 0) :
    flatToLocal (localToFlat aperture p) = p := by
  unfold flatToLocal localToFlat
  by_cases n : p = segmentNull
  · simp [n]
  · have : aperture ++ p ≠ flatNull := fun e => h (append_high (e.trans (by decide : flatNull = 0#32 ++ 0#32)))
    simp [n, this, append_low]

/-- The rows that the reader writes for a cast from flat to local. -/
theorem flatToLocal_rows (f : BitVec 64) :
    (if f ≠ 0#64 then f.setWidth 32 else 0xffffffff#32) = flatToLocal f := by
  by_cases h : f = 0#64 <;> simp [flatToLocal, flatNull, segmentNull, h]

/-- The rows for a cast from local to flat. The aperture is the high half of `$src_shared_base`. -/
theorem localToFlat_rows (base : BitVec 64) (p : BitVec 32) :
    (if p ≠ 0xffffffff#32 then (base >>> 32).setWidth 32 ++ p else 0#64) =
      localToFlat ((base >>> 32).setWidth 32) p := by
  by_cases h : p = 0xffffffff#32 <;> simp [localToFlat, flatNull, segmentNull, h]

/-- The condition is necessary: with a zero aperture the local address 0 becomes the flat null. -/
theorem local_round_trip_needs_aperture : flatToLocal (localToFlat 0 0) ≠ 0 := by decide

/-- 28A07: from flat to local and back is not the identity, for each aperture. Local null is not 0. -/
theorem flat_round_trip_is_wrong (aperture : BitVec 32) :
    ∃ f : BitVec 64, localToFlat aperture (flatToLocal f) ≠ f := by
  refine ⟨(aperture + 1#32) ++ 1#32, fun e => ?_⟩
  have nonzero : (aperture + 1#32) ++ 1#32 ≠ flatNull := fun h => by
    have := congrArg (BitVec.setWidth 32) h
    rw [append_low] at this
    exact absurd this (by decide)
  have other : 1#32 ≠ segmentNull := by decide
  simp only [flatToLocal, ite_eq_right nonzero, append_low, localToFlat, ite_eq_right other] at e
  have := append_high e
  have := (BitVec.add_right_inj aperture).mp ((BitVec.add_zero aperture).trans this)
  exact absurd this (by decide)

/-! ## Alignment -/

/-- Clear the `k` low bits. -/
def alignDown {w : Nat} (k : Nat) (x : BitVec w) : BitVec w := x >>> k <<< k

def Aligned {w : Nat} (k : Nat) (x : BitVec w) : Prop := 2 ^ k ∣ x.toNat

theorem alignDown_toNat {w : Nat} (k : Nat) (x : BitVec w) : (alignDown k x).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have : x.toNat / 2 ^ k * 2 ^ k ≤ x.toNat := Nat.div_mul_le_self _ _
  simp only [alignDown, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this x.isLt)

/-- `G_AND` with the negative power of two is `alignDown`. -/
theorem and_mask {w : Nat} (k : Nat) (x : BitVec w) : x &&& (BitVec.allOnes w <<< k) = alignDown k x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < k
  · simp [alignDown, h, hi]
  · simp [alignDown, h, hi, show k + (i - k) = i by omega]

theorem alignDown_eq_iff {w : Nat} (k : Nat) (x : BitVec w) : alignDown k x = x ↔ Aligned k x := by
  constructor
  · intro h
    exact ⟨x.toNat / 2 ^ k, by rw [Nat.mul_comm, ← alignDown_toNat, h]⟩
  · intro h
    exact BitVec.eq_of_toNat_eq (by rw [alignDown_toNat, Nat.div_mul_cancel h])

/-- The reader writes the address of an object with alignment `2 ^ k` as `alignDown k raw`. Each value of `raw`
    gives an aligned address, and each aligned address has a `raw`. So the form states the alignment and
    nothing else. -/
theorem object_address_exact {w : Nat} (k : Nat) (a : BitVec w) : Aligned k a ↔ ∃ raw, alignDown k raw = a := by
  constructor
  · exact fun h => ⟨a, (alignDown_eq_iff k a).mpr h⟩
  · rintro ⟨raw, rfl⟩
    exact ⟨raw.toNat / 2 ^ k, by rw [alignDown_toNat, Nat.mul_comm]⟩

/-- 28A08: a mask of the known zero bits keeps the address. -/
theorem mask_aligned {w : Nat} {k : Nat} {p : BitVec w} (h : Aligned k p) : p &&& (BitVec.allOnes w <<< k) = p := by
  rw [and_mask, (alignDown_eq_iff k p).mpr h]

/-- 28A08: a mask of an aligned base and an offset masks only the offset. So the result has the same form at each place
    of the object. -/
theorem aligned_add_mask {w k : Nat} (hk : k ≤ w) {p : BitVec w} (h : Aligned k p) (c : BitVec w) :
    (p + c) &&& (BitVec.allOnes w <<< k) = p + alignDown k c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨q, hq⟩ := h
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [and_mask]
  apply BitVec.eq_of_toNat_eq
  rw [alignDown_toNat, BitVec.toNat_add, BitVec.toNat_add, alignDown_toNat, hq, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mul_add_div pos, Nat.mul_comm (c.toNat / 2 ^ k), ← Nat.mul_add, Nat.mul_mod_mul_left, Nat.mul_comm]

/-- 28A08: `p + 4` loses the alignment of `p`, and the mask changes it. -/
theorem mask_after_add {w : Nat} (hw : 4 < w) {p : BitVec w} (h : Aligned 4 p) :
    ¬ Aligned 4 (p + 4#w) ∧ (p + 4#w) &&& (BitVec.allOnes w <<< 4) ≠ p + 4#w := by
  have key : ¬ Aligned 4 (p + 4#w) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hw
    obtain ⟨q, hq⟩ := h
    have pow : 2 ^ (4 + d + 1) = 16 * 2 ^ (d + 1) := by rw [Nat.add_assoc, Nat.pow_add]
    have big : 0 < 2 ^ (d + 1) := Nat.two_pow_pos _
    have four : (4#(4 + d + 1)).toNat = 4 := by
      rw [BitVec.toNat_ofNat, pow]
      exact Nat.mod_eq_of_lt (by omega)
    rintro ⟨r, hr⟩
    rw [BitVec.toNat_add, four, hq, pow] at hr
    have := Nat.div_add_mod (2 ^ 4 * q + 4) (16 * 2 ^ (d + 1))
    have e : 16 * 2 ^ (d + 1) * ((2 ^ 4 * q + 4) / (16 * 2 ^ (d + 1))) =
        16 * (2 ^ (d + 1) * ((2 ^ 4 * q + 4) / (16 * 2 ^ (d + 1)))) := by rw [Nat.mul_assoc]
    omega
  exact ⟨key, fun e => key ((alignDown_eq_iff 4 _).mp (by rw [← and_mask, e]))⟩

/-- `G_ASSERT_ALIGN x, 2 ^ k` in the function theorem: `exact G_LSHR` by `k`, then `G_SHL` by `k`. -/
def assertAlign {w : Nat} (k : Nat) (x : Value w) : Value w :=
  match x with
  | .poison => .poison
  | .val x => if alignDown k x = x then .val x else .poison

/-- The two shifts have this meaning: the register itself if it is aligned, or else poison. -/
theorem assertAlign_shifts {w : Nat} (e : Env) (x : Expr w) {k : Nat} (hk : k < w) :
    let n : Expr w := .lit (BitVec.ofNat w k)
    (Expr.shl (.requireBit (.cmp .eq x (.shl (.lshr x n) n)) (.lshr x n) : Expr w) n).eval e =
      assertAlign k (x.eval e) := by
  have amount : (BitVec.ofNat w k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hk Nat.lt_two_pow_self)
  cases h : x.eval e with
  | poison => simp [Expr.eval, h, shift, assertAlign, compareVal, GMIR.requireBit, choose]
  | val a =>
    simp only [Expr.eval, h, shift, amount, hk, ite_true, assertAlign, alignDown, compareVal, GMIR.requireBit, choose]
    by_cases eq : a >>> k <<< k = a
    · simp [eq, amount, hk]
    · have ne : (a == a >>> k <<< k) = false := by simpa using Ne.symm eq
      simp [eq, ne]

end GMIR.Pointer
