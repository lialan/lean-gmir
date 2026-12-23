import GMIR

/-!
The statements of Phase 2.8, C1 and C2, for a reader. Each example names the acceptance ID.
-/

open GMIR RegionCore

/-- Memory in which each byte of store 0 is 0xee and can be written. -/
def filled : MemoryState where
  bytes _ _ := .val 0xee
  access _ _ := 2

/-- The bytes at the addresses 0, 1, ... of store 0. -/
def first (n : Nat) (m : MemoryState) : List (Value 8) := (List.range n).map (m.bytes 0)

-- 28C01: 0x11223344 at 0, then 0xaa at 1. At 2 the result is another one.
example : ((filled.store 0 0 4 false (.val 0x11223344 : Value 32)).store 0 1 1 false (.val 0xaa : Value 8)).load 0 0 4 false 32 =
    .val 0x1122aa44 := by decide
example : ((filled.store 0 0 4 false (.val 0x11223344 : Value 32)).store 0 2 1 false (.val 0xaa : Value 8)).load 0 0 4 false 32 =
    .val 0x11aa3344 := by decide

-- 28C02: a store of s8 from 0x123456ab changes one byte. A store of i32 changes four bytes.
example : first 5 (filled.store 0 0 1 false (resizeVal false (.val 0x123456ab : Value 32) : Value 8)) =
    [.val 0xab, .val 0xee, .val 0xee, .val 0xee, .val 0xee] := by decide
example : first 5 (filled.store 0 0 4 false (.val 0x123456ab : Value 32)) =
    [.val 0xab, .val 0x56, .val 0x34, .val 0x12, .val 0xee] := by decide

-- 28C02: each byte outside the memory type stays, for each truncating store.
example (e : MemoryEffect) (t : Nat) (A : List MemoryInst) (h : e.truncate t = some A) (x y : World)
    (run : MemoryRuns A x (some y)) : ∃ a, e.cell x.regs = some a ∧
      ∀ st b, ¬ (st = e.place.store ∧ a ≤ b ∧ b < a + e.size) → y.mem.bytes st b = x.mem.bytes st b := by
  have g := (MemoryEffect.truncate_runs h x (some y)).1 run
  cases c : e.cell x.regs with
  | none => rw [c] at g; cases g
  | some a =>
    rw [c] at g
    dsimp only at g
    split at g
    · cases g
      exact ⟨a, rfl, fun st b out => x.mem.store_other e.big _ out⟩
    · cases g

/-- 28C03: base in register 0, offset 4 in register 1, value in register 2. The new address goes to register 3. -/
def indexed : MemoryEffect :=
  { kind := .store, place := .space 1, aw := 64, addr := 0, size := 4, align := 4, w := 32, reg := 2, update := some 3 }
def entry : World := ⟨((Regs.set (fun _ _ => .poison) 64 0 (.val 8)).set 64 1 (.val 4)).set 32 2 (.val 0x11223344), filled⟩

/-- The new address, and the bytes 8 to 15 after the store. -/
def after (pre : Bool) : Option (Value 64 × List (Value 8)) :=
  match indexed.indexed 1 pre with
  | some [i, j] => ((i.run entry 0).bind fun x => j.run x 0).map fun x => (x.regs 64 3, (first 16 x.mem).drop 8)
  | _ => none
example : after true = some (.val 12, [.val 0xee, .val 0xee, .val 0xee, .val 0xee, .val 0x44, .val 0x33, .val 0x22, .val 0x11]) := by
  decide
example : after false = some (.val 12, [.val 0x44, .val 0x33, .val 0x22, .val 0x11, .val 0xee, .val 0xee, .val 0xee, .val 0xee]) := by
  decide

-- 28C04: the layout of <2 x i32>. The byte after the vector stays, and other orders of the lanes give other bytes.
def vector (xs : List (Value 32)) : MemoryState := filled.storeLanes 0 0 4 false xs
example : first 9 (vector [.val 0x11223344, .val 0x55667788]) = [.val 0x44, .val 0x33, .val 0x22, .val 0x11, .val 0x88, .val 0x77,
    .val 0x66, .val 0x55, .val 0xee] := by decide
example : first 9 (vector [.val 0x55667788, .val 0x11223344]) ≠ first 9 (vector [.val 0x11223344, .val 0x55667788]) := by decide

-- 28C04: a poison lane makes its own four bytes poison. The other lane comes back.
example : (vector [.poison, .val 7]).loadLane 0 0 4 false 32 0 = (.poison : Value 32) ∧
    (vector [.poison, .val 7]).loadLane 0 0 4 false 32 1 = (.val 7 : Value 32) := by decide

-- 28C04: round trip for each fixed length, each lane width and both byte orders.
example (w n st a k : Nat) (big : Bool) (xs : List (Value w)) (m : MemoryState) (x : Value w) (pos : 0 < n) (hw : w = 8 * n)
    (h : xs[k]? = some x) : (m.storeLanes st a n big xs).loadLane st a n big w k = x :=
  MemoryState.storeLanes_get pos hw xs m a k x h

/-- 28C05: a range at register 0 plus `off`. -/
def at' (off size : Nat) : Span := ⟨0, some (64, 0), off, size⟩
example : (at' 0 4).alias (at' 4 4) = .apart := by decide +kernel
example : (at' 0 4).alias (at' 3 4) = .overlap := by decide +kernel
example : (at' 0 4).alias (at' 0 4) = .same := by decide +kernel
-- The same start is not the same access: no value of one byte goes to a load of four bytes.
example : (at' 0 1).alias (at' 0 4) = .start := by decide +kernel
-- Two registers: no answer. This is no proof of an overlap.
example : (at' 0 4).alias ⟨0, some (64, 1), 0, 4⟩ = .unknown := by decide +kernel
-- Offsets go around the address space, and another store is always apart.
example : (at' (2 ^ 64 - 2) 4).alias (at' 0 4) = .overlap := by decide +kernel
example : (at' 0 4).alias { at' 0 4 with store := 3 } = .apart := by decide +kernel

-- 28C06: what the answer `apart` permits: a load of `d` after a store to `l` has the value from before the store.
example (l d : Span) (s : Regs) (m : MemoryState) (x : Value 32) (big : Bool) (w : Nat) (h : l.alias d = .apart) :
    (m.store l.store (l.at s) l.size big x).load d.store (d.at s) d.size big w = m.load d.store (d.at s) d.size big w :=
  MemoryState.load_store_other m big big x fun i hi ⟨p, q, r⟩ =>
    l.apart_sound (Span.alias_apart.1 h) s (st := d.store) (a := d.at s + i) ⟨p, q, r⟩ ⟨rfl, by omega, by omega⟩

/-- 28C07: the path knows `p ≠ q`, for the pointers in the registers 0 and 1. -/
def path : MemRel := MemRel.taken { defs := [⟨1, 5, .cmp .ne (.input 0 : Expr 64) (.input 1)⟩] } 5 true
def pair (align : Nat) : Apart := ⟨at' 0 4, align, ⟨0, some (64, 1), 0, 4⟩, align⟩
example : path.evidence (pair 4) = true := by decide +kernel
example : path.evidence (pair 1) = false ∧ path.evidence (pair 2) = false := by decide +kernel
example : MemRel.evidence { path with bits := [] } (pair 4) = false := by decide +kernel

/-- p = 8 and q = 9. -/
def near : Regs := (Regs.set (fun _ _ => .poison) 64 0 (.val 8)).set 64 1 (.val 9)
-- With the alignment 1 the claim is false for these addresses: the byte 9 is in both ranges.
example : ¬ (pair 1).Holds near := fun h => by
  have fits : ∀ r v, near 64 r = .val v → v.toNat < 16 → ∀ a, a = 1 → (⟨0, some (64, r), 0, 4⟩ : Span).Ready a near := by
    intro r v e lt a one
    subst one
    have at'' : (⟨0, some (64, r), 0, 4⟩ : Span).at near = v.toNat := by
      unfold Span.at
      simp only [e, num, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨fun w q g => ?_, fun w q g => ?_, Nat.mod_one _⟩
    · cases g; rw [at'']; dsimp only; omega
    · cases g; rw [e]; exact fun z => by cases z
  refine h (fits 0 8 rfl (by decide) 1 rfl) (fits 1 9 rfl (by decide) 1 rfl) 0 9 ?_ ?_
  · exact ⟨rfl, by decide, by decide⟩
  · exact ⟨rfl, by decide, by decide⟩

/-- 28C08: register 3 is p + 4 * n, for n in register 6 (i32), and the path knows n < `limit`. -/
def range (limit : Nat) : MemRel := MemRel.taken {
  facts := [⟨32, 7, none, 2⟩, ⟨32, 8, none, limit⟩],
  defs := [⟨64, 3, .bin .add (.input 0) (.input 2)⟩, ⟨64, 2, .shl (.input 1) (.input 7 : Expr 32)⟩,
    ⟨64, 1, .resize false (.input 6 : Expr 32)⟩, ⟨1, 5, .cmp .ult (.input 6 : Expr 32) (.input 8)⟩] } 5 true
def word : Apart := ⟨⟨0, some (64, 3), 0, 4⟩, 4, at' 16 4, 4⟩
example : (range 4).evidence word = true := by decide +kernel
example : (range 5).evidence word = false := by decide +kernel
example : MemRel.evidence { range 4 with bits := [] } word = false := by decide +kernel

-- 28C08: what the evidence says, for each state in which the facts hold.
example (J : MemRel) (s : Regs) (mo mn : MemoryState) (h : J.Holds s mo mn) (x : Apart) (e : J.evidence x = true) : x.Holds s :=
  evidence_sound h.facts h.bits h.defs e

-- 28C04, 28A13: what the instructions of a vector store do, for each address space and each object of the entry state. If they
-- have a result, the complete range is valid and each lane has its bytes.
example {e : MemoryEffect} {b : Nat} {l : List (Nat × Nat)} {c : Option Nat} {A : List MemoryInst} (h : e.vector b l c = some A)
    (kind : e.kind = .store) {C : MemoryContract} {s : Regs} {m : MemoryState} (entry : C.Entry m)
    (object : ∀ k q, e.place = .frame k q → ∃ f, C.frames[k]? = some f ∧ f.size ≤ 2 ^ e.aw) {y : World}
    (run : MemoryRuns A ⟨s, m⟩ (some y)) : ∃ a, e.whole ⟨s, m⟩ = some a ∧
      y.mem = m.storeLanes e.place.store a b e.big (l.map fun p => s (8 * b) p.2) := by
  have g := MemoryEffect.vector_store_runs h kind ⟨s, m⟩ fun i base le => by
    cases p : e.place with
    | space n => rw [p] at base; exact absurd rfl base
    | frame k q => obtain ⟨f, at', small⟩ := object k q p; exact entry.room at' small le
  cases w : e.whole ⟨s, m⟩ with
  | none => rw [w] at g; cases (g _).1 run
  | some a =>
    rw [w] at g
    obtain ⟨u, g, _⟩ := g
    cases (g _).1 run
    exact ⟨a, rfl, rfl⟩

/-- 28C09: memory has the value of register 2 at p. -/
def held : MemRel := { held := [⟨at' 0 4, false, 32, 2, true⟩] }
def store (addr : Nat) : MemoryEffect :=
  { kind := .store, place := .space 1, aw := 64, addr := addr, size := 4, align := 4, w := 32, reg := 4 }
-- After a store to an unknown address the fact is gone. The register 2 is not: no rule removes a register at a store.
example : (held.stored (store 1) [] []).held.length = 1 := by decide +kernel
example : (held.stored (store 1) [] []).implies held = false := by decide +kernel
-- An edge must give each fact of its target.
example : held.crosses [] held = true ∧ ({} : MemRel).crosses [] held = false := by decide +kernel
-- A PHI that writes the root of the address removes the fact.
example : held.crosses [⟨64, 0, .input 9⟩] held = false := by decide +kernel
