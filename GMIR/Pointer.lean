import GMIR.WordArith
import GMIR.Flags
import GMIR.MemoryEffect

/-!
Pointers, objects, conversions and alignment (28A01 to 28A08).

An address is a bit vector of the pointer width. A program has
integer operations on addresses in the place of each supported pointer operation.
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

/-- In an integral space with full-width index the displacement of ptrmask
is the masked address minus the original address. The mask is unsigned. -/
theorem resize_mask {w v : Nat} (p : Expr w) (m : Expr v) (e : Env) :
    (Expr.bin .and p (.resize false m)).eval e =
      match p.eval e, m.eval e with
      | .val x, .val y => .val (ptrAdd x ((x &&& y.setWidth w) - x))
      | _, _ => .poison := by
  cases hp : p.eval e <;> cases hm : m.eval e <;>
    simp [Expr.eval, hp, hm, resizeVal, Op.eval, band, strict, ptrAdd_eq_add]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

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
  fits : base.toNat + size < 2 ^ w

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

/-- The address at an offset inside an object is the integer sum. Even the one-past address must fit. -/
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

/-- 28A07: the rows for a cast with `nonnull`. In a space with null 0 the pointer minus 1 wraps for null only, and
    then the result is poison (LangRef, addrspacecast). -/
theorem nonnull_rows (e : Env) (p : Expr 64) (x : BitVec 64) (h : p.eval e = .val x) :
    (Expr.bin .add (Flags.subNUW p (.lit 1)) (.lit 1)).eval e = if x = flatNull then .poison else .val x := by
  have one : (Expr.lit 1 : Expr 64).eval e = .val 1 := rfl
  have key := Flags.sub_nuw_iff e h one (.bin .sub p (.lit 1))
  by_cases n : x = flatNull
  · have wraps : ¬ (1 : BitVec 64).toNat ≤ x.toNat := by subst n; decide
    simp only [Expr.eval, Flags.subNUW] at key ⊢
    rw [key.2 wraps]
    simp [n, Op.eval, add, strict]
  · have ok : (1 : BitVec 64).toNat ≤ x.toNat := by
      have : x.toNat ≠ 0 := fun z => n (BitVec.eq_of_toNat_eq (by simpa [flatNull] using z))
      have : (1 : BitVec 64).toNat = 1 := rfl
      omega
    simp only [Expr.eval, Flags.subNUW] at key ⊢
    rw [key.1 ok, h]
    simp only [n, ite_false, Op.eval, add, sub, strict]
    exact congrArg Value.val (BitVec.sub_add_cancel x 1)

/-- The same for the local space, whose null is -1: the pointer plus 1 wraps for null only. -/
theorem nonnull_local_rows (e : Env) (p : Expr 32) (x : BitVec 32) (h : p.eval e = .val x) :
    (Expr.bin .sub (Flags.addNUW p (.lit 1)) (.lit 1)).eval e = if x = segmentNull then .poison else .val x := by
  have one : (Expr.lit 1 : Expr 32).eval e = .val 1 := rfl
  have key := Flags.add_nuw_iff e h one (.bin .add p (.lit 1))
  by_cases n : x = segmentNull
  · have wraps : ¬ x.toNat + (1 : BitVec 32).toNat < 2 ^ 32 := by subst n; decide
    simp only [Expr.eval, Flags.addNUW] at key ⊢
    rw [key.2 wraps]
    simp [n, Op.eval, sub, strict]
  · have ok : x.toNat + (1 : BitVec 32).toNat < 2 ^ 32 := by
      have : x.toNat ≠ 4294967295 := fun z => n (BitVec.eq_of_toNat_eq z)
      have : (1 : BitVec 32).toNat = 1 := rfl
      have := x.isLt
      omega
    simp only [Expr.eval, Flags.addNUW] at key ⊢
    rw [key.1 ok, h]
    simp only [n, ite_false, Op.eval, add, sub, strict]
    exact congrArg Value.val (BitVec.add_sub_cancel x 1)

/-- 28A07: a cast from flat to local with `nonnull` needs no selection. Null gives poison before the truncation. -/
theorem flatToLocal_nonnull_rows (e : Env) (p : Expr 64) (x : BitVec 64) (h : p.eval e = .val x) :
    (Expr.resize false (.bin .add (Flags.subNUW p (.lit 1)) (.lit 1)) : Expr 32).eval e =
      if x = flatNull then .poison else .val (flatToLocal x) := by
  have key := nonnull_rows e p x h
  simp only [Expr.eval] at key ⊢
  rw [key]
  by_cases n : x = flatNull <;> simp [n, resizeVal, flatToLocal]

/-- The same for local to flat: a local pointer that is not null has the aperture as its high half. -/
theorem localToFlat_nonnull (aperture p : BitVec 32) (h : p ≠ segmentNull) : localToFlat aperture p = aperture ++ p := by
  simp [localToFlat, h]

/-! ## Access to a frame object -/

/-- The permission of the store of a frame object: read and write in `[0, size)`, and nothing else. -/
def frameAccess (size : Nat) (a : Nat) : Nat := if a < size then 2 else 0

/-- 28A02: an access that is defined is inside the object. The address `a` cannot be below the base `c`: the offset
    `a - c` wraps then, and it is at or after the end of the object. -/
theorem frame_access_inside {e : MemoryEffect} {x y : World} {k b size : Nat} (place : e.place = .frame k b)
    (pos : 0 < e.size) (perm : ∀ i, x.mem.access (16 + k) i = frameAccess size i) {a c : BitVec e.aw}
    (ha : x.regs e.aw e.addr = .val a) (hc : x.regs e.aw b = .val c) (fits : c.toNat + size ≤ 2 ^ e.aw)
    (h : e.run x = some y) : c.toNat ≤ a.toNat ∧ a.toNat + e.size ≤ c.toNat + size := by
  unfold MemoryEffect.run at h
  cases cell : e.cell x.regs with
  | none => rw [cell] at h; cases h
  | some o =>
    rw [cell] at h
    unfold MemoryEffect.cell at cell
    simp only [ha, hc, place] at cell
    split at cell
    case isFalse => cases cell
    case isTrue bound =>
      cases cell
      have allowed : x.mem.allows e.level e.place.view (a - c).toNat e.size = true := by
        by_cases g : x.mem.allows e.level e.place.view (a - c).toNat e.size = true
        · exact g
        · dsimp only at h
          rw [ite_eq_right g] at h
          cases h
      have level : 1 ≤ e.level := by unfold MemoryEffect.level; split <;> omega
      have inside : ∀ i, i < e.size → (a - c).toNat + i < size := by
        intro i hi
        have := of_decide_eq_true (List.all_eq_true.mp allowed i (List.mem_range.mpr hi))
        rw [place, show (Place.frame k b).view = 16 + k from rfl, perm, frameAccess] at this
        split at this
        · assumption
        · omega
      have first := inside 0 pos
      have last := inside (e.size - 1) (by omega)
      rw [BitVec.toNat_sub] at first last
      have la := a.isLt
      have lc := c.isLt
      by_cases order : c.toNat ≤ a.toNat
      · have wrap : (2 ^ e.aw - c.toNat + a.toNat) % 2 ^ e.aw = a.toNat - c.toNat := by
          rw [show 2 ^ e.aw - c.toNat + a.toNat = a.toNat - c.toNat + 2 ^ e.aw by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [wrap] at last
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at first
        omega

/-- 28A02: an access below the base of a frame object is undefined. -/
theorem frame_access_below {e : MemoryEffect} {x : World} {k b size : Nat} (place : e.place = .frame k b)
    (pos : 0 < e.size) (perm : ∀ i, x.mem.access (16 + k) i = frameAccess size i) {a c : BitVec e.aw}
    (ha : x.regs e.aw e.addr = .val a) (hc : x.regs e.aw b = .val c) (fits : c.toNat + size ≤ 2 ^ e.aw)
    (below : a.toNat < c.toNat) : e.run x = none := by
  cases h : e.run x with
  | none => rfl
  | some y => exact absurd (frame_access_inside place pos perm ha hc fits h).1 (by omega)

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

/-! ## `nusw` -/

/-- `nusw G_PTR_ADD`: the address is an unsigned number and the offset is a signed number. The result is poison if
    their sum is not an address (LangRef, getelementptr). -/
def signedAdd {w : Nat} (p o : BitVec w) : Value w :=
  if 0 ≤ (p.toNat : Int) + o.toInt ∧ (p.toNat : Int) + o.toInt < (2 ^ w : Nat) then .val (p + o) else .poison

/-- The rows for a constant offset that is not negative: `nuw G_ADD`. -/
theorem nusw_nonneg_rows {w : Nat} (e : Env) (p o : Expr w) {x y : BitVec w} (hp : p.eval e = .val x) (ho : o.eval e = .val y)
    (s : 0 ≤ y.toInt) : (Flags.addNUW p o).eval e = signedAdd x y := by
  have key := Flags.add_nuw_iff e hp ho (.bin .add p o)
  have big : y.toInt = y.toNat := by
    rw [BitVec.toInt_eq_toNat_cond] at s ⊢
    have := y.isLt
    split at s <;> split <;> omega
  unfold signedAdd Flags.addNUW
  rw [big]
  by_cases f : x.toNat + y.toNat < 2 ^ w
  · rw [key.1 f, ite_eq_left ⟨by omega, by omega⟩]
    simp [Expr.eval, hp, ho, Op.eval, add, strict]
  · rw [key.2 f, ite_eq_right (by omega)]

/-- The rows for a constant offset that is negative: `nuw G_SUB` of its magnitude. -/
theorem nusw_neg_rows {w : Nat} (e : Env) (p o : Expr w) {x y : BitVec w} (hp : p.eval e = .val x) (ho : o.eval e = .val (-y))
    (s : y.toInt < 0) : (Flags.subNUW p o).eval e = signedAdd x y := by
  have key := Flags.sub_nuw_iff e hp ho (.bin .sub p o)
  have lt := y.isLt
  have big : y.toInt = (y.toNat : Int) - (2 ^ w : Nat) := by
    rw [BitVec.toInt_eq_toNat_cond] at s ⊢
    split at s <;> split <;> omega
  have pos : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with z | z
    · have : y = 0 := BitVec.eq_of_toNat_eq (by simpa using z)
      subst this
      simp at s
    · exact z
  have neg : (-y).toNat = 2 ^ w - y.toNat := by
    rw [BitVec.toNat_neg]
    exact Nat.mod_eq_of_lt (by omega)
  have lx := x.isLt
  unfold signedAdd Flags.subNUW
  rw [big]
  by_cases f : (-y).toNat ≤ x.toNat
  · rw [key.1 f, ite_eq_left ⟨by omega, by omega⟩]
    simp [Expr.eval, hp, ho, Op.eval, sub, strict, BitVec.sub_eq_add_neg]
  · rw [key.2 f, ite_eq_right (by omega)]

/-- The general condition: the sum is less than the address exactly if the offset is negative. -/
theorem nusw_condition {w : Nat} (p o : BitVec w) :
    ((p + o).ult p = o.slt 0) ↔ 0 ≤ (p.toNat : Int) + o.toInt ∧ (p.toNat : Int) + o.toInt < (2 ^ w : Nat) := by
  have lp := p.isLt
  have lo := o.isLt
  rw [BitVec.slt_eq_decide, BitVec.ult_eq_decide, decide_eq_decide, BitVec.toNat_add]
  have z : (0 : BitVec w).toInt = 0 := BitVec.toInt_zero
  rw [z, BitVec.toInt_eq_toNat_cond]
  by_cases c : p.toNat + o.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt c]
    split <;> omega
  · have m : (p.toNat + o.toNat) % 2 ^ w = p.toNat + o.toNat - 2 ^ w := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [m]
    split <;> omega

/-- The rows for another offset. `nuw G_ADD` of a bit and itself is poison if the bit is 1, and otherwise 0. -/
theorem nusw_rows {w : Nat} (e : Env) (p o : Expr w) {x y : BitVec w} (hp : p.eval e = .val x) (ho : o.eval e = .val y) :
    let sum : Expr w := .bin .add p o
    let bad : Expr 1 := .bin .xor (.cmp .slt o (.lit 0)) (.cmp .ult sum p)
    (Expr.bin .or sum (.resize false (Flags.addNUW bad bad))).eval e = signedAdd x y := by
  intro sum bad
  have key := nusw_condition x y
  have hs : sum.eval e = .val (x + y) := by simp [sum, Expr.eval, hp, ho, Op.eval, add, strict]
  have hb : bad.eval e = .val (BitVec.ofBool (y.slt 0) ^^^ BitVec.ofBool ((x + y).ult x)) := by
    simp only [bad, Expr.eval, hs, hp, ho, compareVal]
    rfl
  have flag := Flags.add_nuw_iff e hb hb (.bin .add bad bad)
  unfold signedAdd
  simp only [Expr.eval, Op.eval, hs]
  cases a : (x + y).ult x <;> cases b : y.slt 0
  all_goals rw [a, b] at key flag hb
  all_goals simp only [reduceCtorEq, false_iff, true_iff] at key
  all_goals first
    | rw [ite_eq_left key]
      have := flag.1 (by decide)
      simp only [Flags.addNUW] at this ⊢
      rw [this]
      simp [Expr.eval, hb, Op.eval, add, strict, resizeVal, bor]
    | rw [ite_eq_right key]
      have := flag.2 (by decide)
      simp only [Flags.addNUW] at this ⊢
      rw [this]
      simp [resizeVal, bor, strict]

/-- The offset 0 is in range at each address, so `nusw` adds no condition. -/
theorem nusw_zero_rows {w : Nat} (x : BitVec w) : signedAdd x 0 = .val (x + 0) := by
  have := x.isLt
  have z : (0 : BitVec w).toInt = 0 := BitVec.toInt_zero
  unfold signedAdd
  rw [z, ite_eq_left ⟨by omega, by omega⟩]

/-- `nuw` and `nusw` have no common address if the offset is negative. -/
theorem nusw_nuw_neg {w : Nat} (x y : BitVec w) (s : y.toInt < 0) (f : x.toNat + y.toNat < 2 ^ w) : signedAdd x y = .poison := by
  have big : y.toInt = (y.toNat : Int) - (2 ^ w : Nat) := by
    rw [BitVec.toInt_eq_toNat_cond] at s ⊢
    split at s <;> split <;> omega
  unfold signedAdd
  rw [big, ite_eq_right (by omega)]

/-- The rows for this case: `exact G_LSHR` of 1 by 1 is poison. -/
theorem poison_rows {w : Nat} (hw : 1 < w) (e : Env) :
    let one : Expr w := .lit 1
    (Expr.requireBit (.cmp .eq one (.shl (.lshr one one) one)) (.lshr one one)).eval e = .poison := by
  have unit : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have low : 1#w >>> 1 = 0#w := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, unit]
  have ne : (1#w == 0#w) = false := beq_eq_false_iff_ne.mpr fun h => by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, unit, Nat.zero_mod] at this
    omega
  simp [Expr.eval, compareVal, shift, unit, hw, GMIR.requireBit, choose, low, ne]

/-! ### Proof steps for the rows of `nusw` and `inbounds` -/

/-- `nuw G_ADD` of a bit and itself: poison if the bit is 1, and otherwise 0. -/
def poisonIf : Value 1 → Value 1
  | .val b => if b = 0 then .val 0 else .poison
  | .poison => .poison
theorem poisonIf_rows (v : Value 1) :
    GMIR.requireBit (compareVal .eq (Overflow.eval .uadd v v).2 (.val 0#1)) (add v v) = poisonIf v := by
  cases v with
  | poison => rfl
  | val b => revert b; decide

/-- A result without the condition is a refinement. -/
theorem dropped (v : Value 1) (t : Value w) : Refines (bor t (resizeVal false (poisonIf v))) t := by
  cases t with
  | poison => cases v <;> simp [bor, strict, Refines]
  | val t =>
    cases v with
    | poison => simp [poisonIf, resizeVal, bor, strict, Refines]
    | val v =>
      by_cases h : v = 0
      · simp [poisonIf, h, resizeVal, bor, strict, Refines]
      · simp only [poisonIf, h, ↓reduceIte, resizeVal, bor, strict, Refines]

/-- A result with a weaker condition is a refinement. -/
theorem weaker (v c : Value 1) (t : Value w) :
    Refines (bor t (resizeVal false (poisonIf (bor v c)))) (bor t (resizeVal false (poisonIf v))) := by
  cases t with
  | poison => simp [bor, strict, Refines]
  | val t =>
    cases v with
    | poison => simp [poisonIf, resizeVal, bor, strict, Refines]
    | val v =>
      cases c with
      | poison => simp [poisonIf, resizeVal, bor, strict, Refines]
      | val c =>
        have one : ∀ v c : BitVec 1, v ||| c = 0 → v = 0 := by decide
        by_cases h : v ||| c = 0
        · have := one v c h
          simp [poisonIf, this, resizeVal, bor, strict, Refines]
          simp_all
        · simp only [bor, strict, poisonIf, h, ↓reduceIte, resizeVal, Refines]

/-- Close a goal where only the condition of a pointer addition is different. -/
macro "pointerFlags" : tactic => `(tactic| (
  simp only [poisonIf_rows]
  first
    | exact dropped _ _
    | exact weaker _ _ _))

/-! Rows of values as one condition on the words. -/
theorem flag_row (a : Bool) (t : BitVec w) :
    bor (.val t) (resizeVal false (poisonIf (.val (BitVec.ofBool a)))) = if a then .poison else .val t := by
  cases a <;> simp [poisonIf, resizeVal, bor, strict]
theorem or_flag (a : Bool) (c : BitVec 1) :
    bor (.val (BitVec.ofBool a)) (.val c) = .val (BitVec.ofBool (a || c == 1#1)) := by
  cases a <;> revert c <;> decide
theorem xor_flag (a b : Bool) : bxor (.val (BitVec.ofBool a)) (.val (BitVec.ofBool b)) = .val (BitVec.ofBool (a ^^ b)) := by
  cases a <;> cases b <;> rfl
theorem bor_poison (y : Value w) : bor .poison y = .poison := by cases y <;> rfl
theorem check_flag (a : Bool) (y : Value w) :
    GMIR.requireBit (.val (BitVec.ofBool (BitVec.ofBool a == 0#1))) y = if a then .poison else y := by
  cases a <;> cases y <;> simp [GMIR.requireBit, choose]
theorem add_val (x y : BitVec w) : add (.val x) (.val y) = .val (x + y) := rfl
theorem add_poison (y : Value w) : add .poison y = .poison := by cases y <;> rfl
theorem cmp_slt (x y : BitVec w) : compareVal .slt (.val x) (.val y) = .val (BitVec.ofBool (x.slt y)) := rfl
theorem cmp_ult (x y : BitVec w) : compareVal .ult (.val x) (.val y) = .val (BitVec.ofBool (x.ult y)) := rfl
theorem cmp_eq (x y : BitVec w) : compareVal .eq (.val x) (.val y) = .val (BitVec.ofBool (x == y)) := rfl
theorem cmp_poison (p : Pred) (y : Value w) : compareVal p .poison y = .poison := by cases y <;> rfl
theorem xor_poison (y : Value w) : bxor y .poison = .poison := by cases y <;> rfl
theorem check_poison (y : Value w) : GMIR.requireBit .poison y = .poison := rfl
theorem poison_le (x : Value w) : Refines .poison x := by simp [Refines]
theorem over_val (x y : BitVec w) : (Overflow.eval .uadd (.val x) (.val y)).2 = .val (BitVec.ofBool (x.uaddOverflow y)) := by rfl
theorem over_poison (y : Value w) : (Overflow.eval .uadd .poison y).2 = .poison := by cases y <;> rfl

/-- Move each condition of a flagged addition to the top of the result. -/
macro "pointerRows" : tactic => `(tactic| simp only [cmp_slt, cmp_ult, cmp_eq, cmp_poison, xor_poison, xor_flag, or_flag, flag_row, bor_poison,
    check_flag, check_poison, add_val, add_poison, over_val, over_poison, poison_le])

/-- A goal about flagged pointer additions with literal widths, after the case split on the inputs. A condition stays a
condition on words until the sign of each constant offset is known: `omega` on the sign of a large literal does not end. -/
macro "pointerArith" : tactic => `(tactic| (
  simp only [*, poisonIf_rows]
  pointerRows
  all_goals repeat' (split <;> try pointerRows)
  all_goals first
    | (simp only [Refines, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]; done)
    | (exfalso
       simp_all only [WordArith.uadd_less, BitVec.reduceSLT, Bool.not_eq_true, Bool.false_xor, Bool.true_xor,
         Bool.not_eq_true', Bool.not_eq_false', Bool.not_true, Bool.not_false, reduceCtorEq]
       done)
    | (exfalso
       try simp only [BitVec.reduceSLT, Bool.not_eq_true, Bool.false_xor, Bool.true_xor, Bool.not_eq_true',
         Bool.not_eq_false'] at *
       simp only [BitVec.slt, BitVec.ult, BitVec.uaddOverflow, WordArith.xor_decide, decide_eq_true_eq,
         decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond] at *
       simp only [BitVec.toNat_add] at *
       simp only [BitVec.reduceToNat, Nat.reducePow] at *
       omega)))

end GMIR.Pointer
