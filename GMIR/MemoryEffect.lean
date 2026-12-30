import GMIR.Choice

/-!
Sequential memory of one execution context: the frozen effect, state and semantics (Phase 2.8, 28G05, 28A09 to 28A14).

Four concepts, each with one definition:

| Concept | Definition | Subject |
|---|---|---|
| memory effect | `MemoryEffect` | one access request with its attributes, as the instruction states it |
| memory state | `MemoryState` | the bytes and the permissions |
| memory semantics | `MemoryEffect.run` | the results and the next state that a state and an effect permit |
| observation policy | `ObservationPolicy` in `MemoryModel.lean`, `MemoryContract.observes` in `MemoryProgram.lean` | the memory that a caller can see |

The state is a map from a store and an address to a byte. A byte is eight bits or poison. It is never `undef`: the
contract has this assumption about the entry state (`bytes`), and docs/phase28/architecture.md has the consequences.

* The address spaces 0, 1 and 4 have one store, because their pointers name the same bytes. The spaces
  3 and 5 have one store each. A flat address of local or private memory names a byte of another store, so
  the separate stores are wrong for a program that accesses space 0 and also space 3 or 5. No `MemoryProgram`
  and no `FPMemoryProgram` can contain such accesses: `coherent` is a part of their field `supported`.
* Each frame object has its own store, `16 + k` for the row `k` of the stack table. An address in it is an
  offset from the object. Thus no other pointer reaches it, and the place of the object does not matter.
* The permission is given for each address space, not for each store: a pointer that is valid in space 1
  is not known to be valid in another space.

An access has undefined behavior if its address is poison, is not a multiple of the stated alignment, wraps
around the address space, or if a byte has no permission.

This is sequential memory. No other agent changes the bytes, and no other agent sees an intermediate state.
A `MemoryEffect` can describe more than this semantics covers: extensions, lanes, guards, address updates,
bulk operations, volatile and atomic accesses. `MemoryEffect.supported` is false for each of them. `run` alone does
not test it, so no other program and no other proof may use `run` directly for an effect of the MIR: `sequential` in
`MemoryModel.lean` gives an unsupported effect no result at all, not even undefined behavior. A `MemoryProgram`
(`MemoryProgram.lean`) contains supported effects only, so an unsupported effect never becomes a pure instruction.
-/

namespace GMIR
open Lean RegionCore

/-! ## State -/

/-- The bytes of each store and the permission of each address space: 0 is none, 1 is read, 2 is read and write. -/
structure MemoryState where
  bytes : Nat → Nat → Value 8
  access : Nat → Nat → Nat

/-- The byte of significance `i`. A poison value has poison bytes. -/
def byteOf {w : Nat} (x : Value w) (i : Nat) : Value 8 :=
  match x with
  | .poison => .poison
  | .val v => .val (BitVec.ofNat 8 (v.toNat / 256 ^ i))

/-- The position in memory of the byte of significance `i`, and back. -/
def slot (big : Bool) (n i : Nat) : Nat := if big then n - 1 - i else i

/-- The number that the bytes give, the least significant byte first. One poison byte makes it poison. -/
def joinBytes : List (Value 8) → Option Nat
  | [] => some 0
  | b :: bs =>
    match joinBytes bs with
    | none => none
    | some n =>
      match b with
      | .poison => none
      | .val x => some (x.toNat + 256 * n)

def MemoryState.load (m : MemoryState) (st at' n : Nat) (big : Bool) (w : Nat) : Value w :=
  match joinBytes ((List.range n).map fun i => m.bytes st (at' + slot big n i)) with
  | none => .poison
  | some v => .val (BitVec.ofNat w v)

def MemoryState.store {w : Nat} (m : MemoryState) (st at' n : Nat) (big : Bool) (x : Value w) : MemoryState where
  bytes st' a := if st' = st ∧ at' ≤ a ∧ a < at' + n then byteOf x (slot big n (a - at')) else m.bytes st' a
  access := m.access

def MemoryState.allows (m : MemoryState) (level view at' n : Nat) : Bool :=
  (List.range n).all fun i => decide (level ≤ m.access view (at' + i))

theorem slot_lt {big : Bool} {n i : Nat} (h : i < n) : slot big n i < n := by
  unfold slot; split <;> omega

theorem slot_slot {big : Bool} {n i : Nat} (h : i < n) : slot big n (slot big n i) = i := by
  unfold slot; split <;> omega

theorem joinBytes_digits (N : Nat) : ∀ n k,
    joinBytes ((List.range n).map fun i => .val (BitVec.ofNat 8 (N / 256 ^ (k + i)))) =
      some (N / 256 ^ k % 256 ^ n)
  | 0, k => by simp [joinBytes, Nat.mod_one]
  | n+1, k => by
    have ih := joinBytes_digits N n (k+1)
    have e : ((List.range (n+1)).map fun i => (Value.val (BitVec.ofNat 8 (N / 256 ^ (k + i))) : Value 8)) =
        .val (BitVec.ofNat 8 (N / 256 ^ k)) ::
          (List.range n).map fun i => .val (BitVec.ofNat 8 (N / 256 ^ (k + 1 + i))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show k + (i + 1) = k + 1 + i by omega]
    rw [e, joinBytes, ih]
    simp only [BitVec.toNat_ofNat, Option.some.injEq]
    rw [Nat.pow_succ 256 n, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ 256 k]

theorem joinBytes_none : ∀ {bs : List (Value 8)}, Value.poison ∈ bs → joinBytes bs = none
  | b :: bs, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e; rw [joinBytes]; cases joinBytes bs <;> rfl
    · rw [joinBytes, joinBytes_none h]

theorem joinBytes_some : ∀ {bs : List (Value 8)} {n : Nat}, joinBytes bs = some n → ∀ b ∈ bs, b ≠ .poison := by
  intro bs n h b m e
  subst e
  rw [joinBytes_none m] at h
  cases h

theorem MemoryState.load_congr {m m' : MemoryState} {st at' n : Nat} {big : Bool} {w : Nat}
    (h : ∀ i, i < n → m.bytes st (at' + i) = m'.bytes st (at' + i)) :
    m.load st at' n big w = m'.load st at' n big w := by
  unfold MemoryState.load
  rw [List.map_congr_left fun i hi => h _ (slot_lt (List.mem_range.1 hi))]

theorem joinBytes_mono {f g : Nat → Value 8} : ∀ l : List Nat, (∀ i ∈ l, GMIR.Refines (f i) (g i)) →
    joinBytes (l.map f) = none ∨ joinBytes (l.map f) = joinBytes (l.map g)
  | [], _ => .inr rfl
  | i :: l, h => by
    rcases joinBytes_mono l fun j hj => h j (.tail _ hj) with e | e
    · exact .inl (by rw [List.map_cons, joinBytes, e])
    · rcases refines_iff.1 (h i (.head _)) with p | p
      · exact .inl (joinBytes_none (List.mem_map.2 ⟨i, .head _, p⟩))
      · exact .inr (by rw [List.map_cons, List.map_cons, joinBytes, joinBytes, e, p])

/-- A load from refined bytes gives a refined value. -/
theorem MemoryState.load_mono {m m' : MemoryState} {st at' n : Nat} {big : Bool} {w : Nat}
    (h : ∀ i, i < n → GMIR.Refines (m.bytes st (at' + i)) (m'.bytes st (at' + i))) :
    GMIR.Refines (m.load st at' n big w) (m'.load st at' n big w) := by
  unfold MemoryState.load
  rcases joinBytes_mono (List.range n) fun i hi => h _ (slot_lt (big := big) (List.mem_range.1 hi)) with e | e
  · rw [e]; trivial
  · rw [e]; exact .refl _

/-- **Frame.** A store changes no byte outside its range and no other store (28A11). -/
theorem MemoryState.store_other {w : Nat} (m : MemoryState) {st at' n : Nat} (big : Bool) (x : Value w) {st' a : Nat}
    (h : ¬ (st' = st ∧ at' ≤ a ∧ a < at' + n)) : (m.store st at' n big x).bytes st' a = m.bytes st' a := by
  simp only [MemoryState.store, h, ite_false]

theorem MemoryState.store_byte {w : Nat} (m : MemoryState) {st at' n : Nat} (big : Bool) (x : Value w) {i : Nat}
    (h : i < n) : (m.store st at' n big x).bytes st (at' + i) = byteOf x (slot big n i) := by
  have c : st = st ∧ at' ≤ at' + i ∧ at' + i < at' + n := ⟨rfl, by omega, by omega⟩
  simp only [MemoryState.store, c, Nat.add_sub_cancel_left]
  simp

theorem load_of_bytes {w n : Nat} {m : MemoryState} {st at' : Nat} {big : Bool} {x : Value w} (pos : 0 < n)
    (hw : w = 8 * n) (h : ∀ i, i < n → m.bytes st (at' + i) = byteOf x (slot big n i)) :
    m.load st at' n big w = x := by
  have e : ((List.range n).map fun i => m.bytes st (at' + slot big n i)) = (List.range n).map fun i => byteOf x i := by
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    rw [h _ (slot_lt hi), slot_slot hi]
  unfold MemoryState.load
  rw [e]
  cases x with
  | poison =>
    rw [joinBytes_none (List.mem_map.2 ⟨0, List.mem_range.2 pos, rfl⟩)]
  | val v =>
    have d := joinBytes_digits v.toNat n 0
    simp only [Nat.zero_add, Nat.pow_zero, Nat.div_one] at d
    show (match joinBytes ((List.range n).map fun i => .val (BitVec.ofNat 8 (v.toNat / 256 ^ i))) with
      | none => Value.poison
      | some v => .val (BitVec.ofNat w v)) = _
    rw [d]
    have lt : v.toNat < 256 ^ n := by
      have := v.isLt
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← hw]
      exact this
    simp only [Nat.mod_eq_of_lt lt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A load of the bytes of the last store gives the stored value, poison included. -/
theorem MemoryState.load_store {w n : Nat} (m : MemoryState) (st at' : Nat) (big : Bool) (x : Value w) (pos : 0 < n)
    (hw : w = 8 * n) : (m.store st at' n big x).load st at' n big w = x :=
  load_of_bytes pos hw fun _ hi => m.store_byte big x hi

/-- A load of bytes that the store does not write is unchanged. -/
theorem MemoryState.load_store_other {w v : Nat} (m : MemoryState) {st at' n st' b k : Nat} (big big' : Bool)
    (x : Value w) (h : ∀ i, i < k → ¬ (st' = st ∧ at' ≤ b + i ∧ b + i < at' + n)) :
    (m.store st at' n big x).load st' b k big' v = m.load st' b k big' v :=
  MemoryState.load_congr fun i hi => m.store_other big x (h i hi)

theorem byteOf_mono {w : Nat} {x y : Value w} (h : GMIR.Refines x y) (i : Nat) :
    GMIR.Refines (byteOf x i) (byteOf y i) := by
  rcases refines_iff.1 h with e | e
  · rw [e]; trivial
  · rw [e]; exact .refl _

/-! ## Effects -/

inductive MemoryKind where
  | load
  | store
  | copy
  | move
  | fill
  deriving DecidableEq, Repr

/-- The high bits of the register of a load that reads fewer bits. -/
inductive Extension where
  | none
  | any
  | zero
  | sign
  deriving DecidableEq, Repr

inductive AccessOrder where
  | plain
  | volatile
  | atomic
  deriving DecidableEq, Repr

/-- The memory that an address names. `base` is the register with the address of the frame object. -/
inductive Place where
  | space (n : Nat)
  | frame (index base : Nat)
  deriving DecidableEq, Repr

/-- One memory access, as one static instruction requests it. Registers name the address and the value, so the
    concrete access follows from the state in which the instruction runs. An instruction in a loop is one
    effect with many executions.

    * `aw`, `addr`: the width and the register of the address.
    * `size`, `align`: bytes.
    * `w`, `reg`: the destination of a load or the value of a store.
    * `guard`: a register of width 1 that must be true. Control flow needs no guard: the block is the condition.
    * `update`: the register that gets the new address of an indexed access.
    * `source`: the place and the address register that a bulk operation reads.
    * `origin`: the position of the instruction in the imported function. It has no meaning for the semantics. -/
structure MemoryEffect where
  kind : MemoryKind
  place : Place
  aw : Nat
  addr : Nat
  size : Nat
  align : Nat
  w : Nat
  reg : Nat
  big : Bool := false
  lanes : Nat := 1
  extend : Extension := .none
  order : AccessOrder := .plain
  guard : Option Nat := .none
  update : Option Nat := .none
  source : Option (Place × Nat) := .none
  origin : Nat := 0
  deriving DecidableEq, Repr

/-- The number of the permission map. -/
def Place.view : Place → Nat
  | .space n => n
  | .frame k _ => 16 + k

/-- The number of the store. Flat, global and constant pointers name the same bytes. -/
def Place.store : Place → Nat
  | .space n => if n = 0 ∨ n = 1 ∨ n = 4 then 0 else n
  | .frame k _ => 16 + k

/-- The spaces that name global memory: global, constant, constant with 32 bits, and the three kinds of buffer pointer. -/
def globalSpace (n : Nat) : Bool := n == 1 || n == 4 || decide (6 ≤ n ∧ n ≤ 9)

/-- Two AMDGPU address spaces whose pointers can name the same byte. This is the table `AMDGPU::addrspacesMayAlias` of
    LLVM (AMDGPU.h), which AMDGPUAliasAnalysis.cpp uses. Flat (0) aliases with itself, with global memory, with local (3)
    and with private (5): AMDGPUUsage, "Generic", maps the two apertures of the flat address space to local and private
    memory. LLVM also has rows that say "no alias" for a space with itself, because nothing writes constant memory and
    the reserved spaces have no memory. Here a space always aliases with itself. An unknown space aliases with each space. -/
def spacesMayAlias (a b : Nat) : Bool :=
  a == b || decide (15 < a) || decide (15 < b) || (globalSpace a && globalSpace b) ||
  (a == 0 && (globalSpace b || b == 3 || b == 5)) || (b == 0 && (globalSpace a || a == 3 || a == 5))

/-- The stores show a possible alias of two places: if two pointers can name the same byte, their spaces have one store.
    A frame object is not a space. No pointer in the program reaches it, except through its own place. -/
def Place.oneStore : Place → Place → Bool
  | .space a, .space b => !spacesMayAlias a b || (Place.space a).store == (Place.space b).store
  | _, _ => true

/-- "Different stores" means "no alias" for each two places in the list. The test compares the distinct places only: a
    vector access has one entry for each lane, and all of them have the same place. -/
def coherent (l : List Place) : Bool :=
  let d := l.eraseDups
  d.all fun p => d.all p.oneStore

theorem coherent_iff {l : List Place} : coherent l = true ↔ ∀ p ∈ l, ∀ q ∈ l, p.oneStore q = true := by
  simp only [coherent, List.all_eq_true, List.mem_eraseDups]

theorem coherent.sublist {l l' : List Place} (sub : ∀ p ∈ l', p ∈ l) (h : coherent l = true) : coherent l' = true :=
  coherent_iff.2 fun p hp q hq => coherent_iff.1 h p (sub p hp) q (sub q hq)

/-- The use of `coherent`: two accesses with different stores cannot name the same byte. -/
theorem coherent.separate {l : List Place} (h : coherent l = true) {a b : Nat} (ha : .space a ∈ l) (hb : .space b ∈ l)
    (differ : (Place.space a).store ≠ (Place.space b).store) : spacesMayAlias a b = false := by
  have g := coherent_iff.1 h _ ha _ hb
  simpa [Place.oneStore, differ] using g

/-- Of the spaces with a meaning here, only flat memory together with local or private memory is not coherent. -/
theorem coherent_spaces : ([0, 1, 3, 4, 5].all fun a => [0, 1, 3, 4, 5].all fun b =>
    (Place.space a).oneStore (.space b) == !((a == 0 && (b == 3 || b == 5)) || (b == 0 && (a == 3 || a == 5)))) = true := by
  decide

def MemoryEffect.level (e : MemoryEffect) : Nat := if e.kind = .load then 1 else 2

/-- The effects that `run` interprets. Each other effect has no meaning here and stays outside every program. A store
    to space 4 is one of them: AMDGPUUsage says that constant memory does not change, and it does not say what such a
    store does. -/
def MemoryEffect.supported (e : MemoryEffect) : Bool :=
  (e.kind == .load || e.kind == .store) && decide (0 < e.size) && e.w == 8 * e.size && decide (0 < e.align) &&
  (match e.place with
    | .space n => [0, 1, 3, 4, 5].contains n && !(e.kind == .store && n == 4)
    | .frame _ _ => true) &&
  e.lanes == 1 && e.extend == .none && e.order == .plain && e.guard == .none && e.update == .none && e.source == .none

/-- The address in the store, or `none` for undefined behavior. The place of a frame object cancels out. -/
def MemoryEffect.cell (e : MemoryEffect) (s : Regs) : Option Nat :=
  match s e.aw e.addr with
  | .poison => none
  | .val a =>
    if a.toNat % e.align = 0 ∧ a.toNat + e.size ≤ 2 ^ e.aw then
      match e.place with
      | .space _ => some a.toNat
      | .frame _ b =>
        match s e.aw b with
        | .poison => none
        | .val c => some (a - c).toNat
    else none

structure World where
  regs : Regs
  mem : MemoryState

/-- **The memory semantics.** `none` is undefined behavior. The last case is for the kinds that
    `supported` excludes. -/
def MemoryEffect.run (e : MemoryEffect) (x : World) : Option World :=
  match e.cell x.regs with
  | none => none
  | some a =>
    if x.mem.allows e.level e.place.view a e.size = true then
      match e.kind with
      | .load => some ⟨x.regs.set e.w e.reg (x.mem.load e.place.store a e.size e.big e.w), x.mem⟩
      | .store => some ⟨x.regs, x.mem.store e.place.store a e.size e.big (x.regs e.w e.reg)⟩
      | _ => none
    else none

/-- The bytes that one execution can read or write: (write, store, first address, length). -/
def MemoryEffect.footprint (e : MemoryEffect) (s : Regs) : Option (Bool × Nat × Nat × Nat) :=
  (e.cell s).map fun a => (e.kind != .load, e.place.store, a, e.size)

/-! ## The effect describes the instruction (28A13, 28A14) -/

/-- **Soundness of a load.** It changes one register, which gets the bytes of the footprint. The memory stays. -/
theorem MemoryEffect.run_load {e : MemoryEffect} (k : e.kind = .load) {x y : World} (h : e.run x = some y) :
    ∃ a, e.cell x.regs = some a ∧ x.mem.allows 1 e.place.view a e.size = true ∧ y.mem = x.mem ∧
      y.regs = x.regs.set e.w e.reg (x.mem.load e.place.store a e.size e.big e.w) := by
  unfold MemoryEffect.run at h
  cases c : e.cell x.regs with
  | none => rw [c] at h; cases h
  | some a =>
    rw [c] at h
    simp only [k, show e.level = 1 by simp [level, k]] at h
    split at h
    · cases h; exact ⟨a, rfl, by assumption, rfl, rfl⟩
    · cases h

/-- **Soundness of a store.** The registers stay. The bytes of the footprint get the value. -/
theorem MemoryEffect.run_store {e : MemoryEffect} (k : e.kind = .store) {x y : World} (h : e.run x = some y) :
    ∃ a, e.cell x.regs = some a ∧ x.mem.allows 2 e.place.view a e.size = true ∧ y.regs = x.regs ∧
      y.mem = x.mem.store e.place.store a e.size e.big (x.regs e.w e.reg) := by
  unfold MemoryEffect.run at h
  cases c : e.cell x.regs with
  | none => rw [c] at h; cases h
  | some a =>
    rw [c] at h
    simp only [k, show e.level = 2 by simp [level, k]] at h
    split at h
    · cases h; exact ⟨a, rfl, by assumption, rfl, rfl⟩
    · cases h

/-- **Completeness.** Each change is inside the footprint: a register that the effect does not name keeps its value,
    a load writes no byte, and each byte outside the footprint of a store stays. No permission changes. -/
theorem MemoryEffect.run_frame {e : MemoryEffect} {x y : World} (h : e.run x = some y) :
    ∃ write st a n, e.footprint x.regs = some (write, st, a, n) ∧ y.mem.access = x.mem.access ∧
      (∀ w r, ¬ (write = false ∧ w = e.w ∧ r = e.reg) → y.regs w r = x.regs w r) ∧
      ∀ st' b, ¬ (write = true ∧ st' = st ∧ a ≤ b ∧ b < a + n) → y.mem.bytes st' b = x.mem.bytes st' b := by
  cases k : e.kind with
  | load =>
    obtain ⟨a, c, _, hm, hr⟩ := run_load k h
    refine ⟨false, e.place.store, a, e.size, by simp [footprint, c, k], by rw [hm], ?_, fun _ _ _ => by rw [hm]⟩
    intro w r no
    rw [hr]
    exact Regs.set_other _ _ _ _ _ _ fun ⟨p, q⟩ => no ⟨rfl, p, q⟩
  | store =>
    obtain ⟨a, c, _, hr, hm⟩ := run_store k h
    refine ⟨true, e.place.store, a, e.size, by simp [footprint, c, k], by rw [hm]; rfl, fun _ _ _ => by rw [hr], ?_⟩
    intro st' b no
    rw [hm]
    exact x.mem.store_other e.big _ fun g => no ⟨rfl, g⟩
  | copy | move | fill =>
    unfold MemoryEffect.run at h
    cases c : e.cell x.regs <;> simp [c, k] at h

/-- A load depends only on the bytes of its footprint. -/
theorem MemoryEffect.run_reads {e : MemoryEffect} (k : e.kind = .load) {s : Regs} {m m' : MemoryState} {a : Nat}
    (c : e.cell s = some a) (perm : m'.access = m.access)
    (same : ∀ i, i < e.size → m.bytes e.place.store (a + i) = m'.bytes e.place.store (a + i)) :
    (e.run ⟨s, m⟩).map World.regs = (e.run ⟨s, m'⟩).map World.regs := by
  have al : m'.allows e.level e.place.view a e.size = m.allows e.level e.place.view a e.size := by
    unfold MemoryState.allows; rw [perm]
  unfold MemoryEffect.run
  simp only [c, k, al]
  split
  · simp only [Option.map_some]
    rw [MemoryState.load_congr same]
  · rfl

/-- An access with a poison address is undefined. It is never skipped. -/
theorem MemoryEffect.run_poison {e : MemoryEffect} {x : World} (h : x.regs e.aw e.addr = .poison) : e.run x = none := by
  simp [run, cell, h]

/-- An access to a byte without permission is undefined. -/
theorem MemoryEffect.run_denied {e : MemoryEffect} {x : World} {a : Nat} (c : e.cell x.regs = some a)
    (h : x.mem.allows e.level e.place.view a e.size = false) : e.run x = none := by
  simp [run, c, h]

/-! ## Report -/

def MemoryKind.name : MemoryKind → String
  | .load => "load" | .store => "store" | .copy => "copy" | .move => "move" | .fill => "fill"

def Extension.name : Extension → String
  | .none => "none" | .any => "any" | .zero => "zero" | .sign => "sign"

def AccessOrder.name : AccessOrder → String
  | .plain => "plain" | .volatile => "volatile" | .atomic => "atomic"

def Place.json : Place → Json
  | .space n => toJson [toJson "space", toJson n]
  | .frame k b => toJson [toJson "frame", toJson k, toJson b]

/-- Every field. Strict replay compares it with the effect that the importer reads from the instruction. -/
def MemoryEffect.json (e : MemoryEffect) : Json :=
  Json.mkObj [("kind", toJson e.kind.name), ("place", e.place.json), ("address", toJson [e.aw, e.addr]),
    ("size", toJson e.size), ("align", toJson e.align), ("value", toJson [e.w, e.reg]), ("bigEndian", toJson e.big),
    ("lanes", toJson e.lanes), ("extend", toJson e.extend.name), ("order", toJson e.order.name),
    ("guard", toJson e.guard), ("update", toJson e.update),
    ("source", match e.source with | .none => Json.null | some (p, r) => toJson [p.json, toJson r]),
    ("origin", toJson e.origin)]

end GMIR
