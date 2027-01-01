import GMIR

/-!
The statements of Phase 2.8, C, for a reader: vector stores (28C04), accesses with other sizes (28C10 to 28C13) and the
summary of a region (28C14, 28C15). Each example names the acceptance ID.
-/

open GMIR RegionCore

/-! ## Vector stores -/

/-- Each byte of store 0 is 0xee. The bytes 8 to 8 + `n` - 1 can be written. -/
def field (n : Nat) : MemoryState where
  bytes _ _ := .val 0xee
  access _ a := if 8 ≤ a ∧ a < 8 + n then 2 else 0

/-- The address 8 in register 0, and the lanes 0x2211 and 0x4433 in the registers 1 and 2. -/
def regs (a : Nat) : Regs := ((Regs.set (fun _ _ => .poison) 64 0 (.val (BitVec.ofNat 64 a))).set 16 1 (.val 0x2211)).set 16 2 (.val 0x4433)

def vector : Option (List MemoryInst) :=
  ({ kind := .store, place := .space 1, aw := 64, addr := 0, size := 4, align := 4, w := 16, reg := 0, lanes := 2 } : MemoryEffect).vector 2
    [(11, 1), (12, 2)] (some 9)
example : vector.isSome = true := by decide +kernel

/-- The bytes 8 to 12 after the store, or `none` for undefined behavior. -/
def stored (s : Regs) (n : Nat) : Option (List (Value 8)) :=
  vector.bind fun A => (runAll A ⟨s, field n⟩).map fun x => (List.range 5).map fun i => x.mem.bytes 0 (8 + i)

-- 28C04: the lane 0 is at the lowest address, and the byte after the vector stays.
example : stored (regs 8) 4 = some [.val 0x11, .val 0x22, .val 0x33, .val 0x44, .val 0xee] := by decide +kernel
-- 28C04: a poison lane makes only its own bytes poison.
example : stored ((regs 8).set 16 1 .poison) 4 = some [.poison, .poison, .val 0x33, .val 0x44, .val 0xee] := by decide +kernel
-- 28C04: the permission and the alignment are those of the complete range.
example : stored (regs 8) 3 = none := by decide +kernel
example : stored (regs 10) 4 = none := by decide +kernel

-- 28C04, 28A13: what the instructions of the importer do, for each vector store.
example {e : MemoryEffect} {b : Nat} {l : List (Nat × Nat)} {c : Option Nat} {A : List MemoryInst} (h : e.vector b l c = some A)
    (kind : e.kind = .store) (x y : World) (room : ∀ i, e.place.base ≠ none → 2 ^ e.aw ≤ i → x.mem.access e.place.view i = 0)
    (run : MemoryRuns A x (some y)) : ∃ a, e.whole x = some a ∧
      y.mem = x.mem.storeLanes e.place.store a b e.big (l.map fun p => x.regs (8 * b) p.2) := by
  have g := MemoryEffect.vector_store_runs h kind x room
  split at g
  · cases (g _).1 run
  · rename_i a found
    obtain ⟨s, runs, _⟩ := g
    cases (runs _).1 run
    exact ⟨a, found, rfl⟩

/-! ## Accesses with other sizes -/

/-- An access of store 0 at the register 0 plus nothing. -/
def at0 (kind : MemoryKind) (size align : Nat) : MemoryEffect :=
  { kind := kind, place := .space 1, aw := 64, addr := 0, size := size, align := align, w := 8 * size, reg := 5 }

/-- The old side stored two bytes at register 0 and two bytes at register 0 plus 2. -/
def halves (align : Nat) : MemRel := { facts := [⟨64, 7, some 0, 2⟩], done := [{ at0 .store 2 2 with addr := 7 }, at0 .store 2 align] }

-- 28C13: with the alignment 4, the range of four bytes has an end in the space. With the alignment 2 it can go around.
example : (halves 4).steady (at0 .store 4 4) (some 0, 0) = true := by decide +kernel
example : (halves 4).steady (at0 .store 4 2) (some 0, 0) = true := by decide +kernel
example : (halves 2).steady (at0 .store 4 2) (some 0, 0) = false := by decide +kernel
example : (halves 2).steady (at0 .store 4 4) (some 0, 0) = false := by decide +kernel

-- 28C13: each byte needs a permission of an old access. The bytes 4 and 5 have none.
example : (List.range 4).all ((halves 4).grants (at0 .store 4 4) ⟨0, some (64, 0), 0, 4⟩ false) = true := by decide +kernel
example : (halves 4).grants (at0 .store 6 2) ⟨0, some (64, 0), 0, 6⟩ false 4 = false := by decide +kernel
-- 28C13: a load gives no permission for a store.
example : ({ done := [at0 .load 4 4] } : MemRel).grants (at0 .store 4 4) ⟨0, some (64, 0), 0, 4⟩ false 0 = false := by decide +kernel

-- 28C12: four stores of one byte cover a store of four bytes after `split`, and no one of them covers it alone.
example : ((⟨0, some (64, 0), 0, 1⟩ : Span).covers ⟨0, some (64, 0), 0, 4⟩) = false := by decide +kernel
example {D : Rel} {J J' : MemRel} (d : Span) (ok : (J.whole d &&
    ({ J with dirty := (List.range d.size).map d.byte ++ J.dirty.filter fun x => x != d }).implies J') = true) :
    MemorySim D J [] [] D J' := .split d ok

/-- 28C11: the old memory has the four bytes of register 3 at register 0. -/
def word : MemRel := { parts := [⟨⟨0, some (64, 0), 0, 4⟩, false, 32, 3, [0, 1, 2, 3]⟩] }
-- 28C11: the two bytes at register 0 plus 1 are the bits 8 to 23 of register 3.
example : (word.gather 1 ⟨0, some (64, 0), 1, 2⟩ false).map Weave.bits =
    some ((List.range 16).map fun i => .bit 32 3 (8 + i)) := by decide +kernel
-- A big-endian load of the same bytes swaps the two groups of eight bits.
example : (word.gather 1 ⟨0, some (64, 0), 1, 2⟩ true).map Weave.bits =
    some ((List.range 16).map fun i => .bit 32 3 (if i < 8 then 16 + i else i)) := by decide +kernel
-- 28C11: one unknown byte, and nothing is known about the value.
example : word.gather 1 ⟨0, some (64, 0), 3, 2⟩ false = none := by decide +kernel

/-! ## The summary of a region -/

/-- `%1 = load i32 %0; %2 = %1 + 1; store i32 %2, %0; %4 = %0 + 4; %3 = load i32 %4`. -/
def region : List MemoryInst := [
  .access { at0 .load 4 4 with reg := 1 },
  .pure (.det ⟨32, 2, .bin .add (.input 1) (.lit 1)⟩),
  .access { at0 .store 4 4 with reg := 2 },
  .pure (.det ⟨64, 4, .bin .add (.input 0) (.lit 4)⟩),
  .access { at0 .load 4 4 with addr := 4, reg := 3 }]

-- Only the third operand depends on the load. The stored value inherits its dependency.
def ternary : List MemoryInst := [
  .access { at0 .load 4 4 with reg := 1 },
  .pure (.call₃ "third" 32 32 1 (fun _ _ d _ => d) 2 3 4 1),
  .access { at0 .store 4 4 with reg := 2 }]
example : (accesses ternary).map (·.deps) = [[], [0]] := by decide +kernel
example : (scanEnd 0 [] [] ternary).2.of (· == (32, 2)) = [0] := by decide +kernel

-- 28C14, 28C15: the position, the kind, the range and the loads that each access needs.
example : (accesses region).map (fun a => (a.pos, a.writes, a.span, a.deps)) =
    [(0, false, some ⟨0, some (64, 0), 0, 4⟩, []), (2, true, some ⟨0, some (64, 0), 0, 4⟩, [0]),
     (4, false, some ⟨0, some (64, 0), 4, 4⟩, [])] := by decide +kernel
-- 28C15: the load stays before the store. The last load has another range, so its order is free.
example : ((accesses region).map fun a => (accesses region).map a.before) =
    [[false, true, false], [true, true, false], [false, false, false]] := by decide +kernel

-- 28C14: an address that a load gives has no range. Then the access stands for the complete store.
example : (accesses [.access { at0 .load 8 8 with reg := 1 }, .access { at0 .store 4 4 with addr := 1 }]).map
    (fun a => (a.span.isSome, a.deps)) = [(true, []), (false, [0])] := by decide +kernel
example (a : Access) (s : Regs) (b : Nat) (h : a.span = none) : a.MayUse s a.effect.place.store b := by
  simp [Access.MayUse, h]

-- 28C14, frame condition: a byte that no write of the summary can use keeps its value, for each execution.
example {A : List MemoryInst} {x z : World} (h : MemoryRuns A x (some z)) (st b : Nat)
    (out : ∀ a ∈ accesses A, a.writes = true → ¬ a.MayUse x.regs st b) : z.mem.bytes st b = x.mem.bytes st b :=
  (region_frame h).2.2 st b out

-- 28C14, reads: two memories with the same bytes in the ranges that the region reads give the same registers.
example {A : List MemoryInst} {x z : World} {m : MemoryState} (h : MemoryRuns A x (some z)) (acc : m.access = x.mem.access)
    (same : ∀ a ∈ accesses A, a.writes = false → ∀ st b, a.MayUse x.regs st b → x.mem.bytes st b = m.bytes st b) :
    ∃ m', MemoryRuns A ⟨x.regs, m⟩ (some ⟨z.regs, m'⟩) :=
  let ⟨m', run, _⟩ := region_reads h acc same
  ⟨m', run⟩

-- 28C14: the register 4 is the register 0 plus 4 after the region, so a later region can use the same range.
example {x z : World} (h : MemoryRuns region x (some z)) : z.regs 64 4 = rootValue x.regs 64 (some 0, 4) :=
  region_roots h (by decide +kernel)
-- 28C14: the loads that a register needs.
example : ((scanEnd 0 [] [] region).2.of (· == (32, 2)), (scanEnd 0 [] [] region).2.of (· == (32, 3)),
    (scanEnd 0 [] [] region).2.of (· == (64, 4))) = ([0], [4], []) := by decide +kernel

-- 28C14: the same registers and another memory can give another result.
example : ∃ (s : Regs) (m m' : MemoryState) (z z' : World), m'.access = m.access ∧
    MemoryRuns oneLoad ⟨s, m⟩ (some z) ∧ MemoryRuns oneLoad ⟨s, m'⟩ (some z') ∧ z.regs 8 1 ≠ z'.regs 8 1 := reads_matter

-- 28C14: the rule of the function theorem. Only the summary says what the region does to the memory.
example {D D' : Rel} {J J' : MemRel} {A : List MemoryInst} (ok : (frameOK D (outputs A) [] [] [] [] D' &&
    (J.region ((accesses A).map (Access.through J.facts)) (outputs A)).implies J') = true) : MemorySim D J A [] D' J' := .region ok

/-! ## Arbitrary values together with a memory access (GMIR/MemoryPicks.lean) -/

def half (r : Nat) : MemoryEffect := { kind := .load, place := .space 1, aw := 64, addr := 50, size := 2, align := 2, w := 16, reg := r }
def joined (high low : Nat) : List MemoryInst :=
  [.pure (.det ⟨32, 20, .merge (.more (.input (n := 16) low) (.last (.input (n := 16) high)))⟩),
   .pure (.det ⟨32, 40, .input (n := 32) 20⟩)]
def sides : List MemoryInst → List MemoryInst → Bool := dividedOK [(64, 50)] [(32, 40)]

-- The old choice takes the value of the new choice, which can also be known.
example : sides (.access (half 1) :: .pure (.pick 16 2) :: joined 2 1) (.access (half 3) :: .pure (.pick 16 4) :: joined 4 3) = true := by
  decide +kernel
example : sides (.access (half 1) :: .pure (.pick 16 2) :: joined 2 1)
    (.access (half 3) :: .pure (.det ⟨16, 4, .lit 7⟩) :: joined 4 3) = true := by decide +kernel
-- A new choice cannot become a known value, and a loaded value cannot become a choice.
example : sides (.access (half 1) :: .pure (.det ⟨16, 2, .lit 7⟩) :: joined 2 1)
    (.access (half 3) :: .pure (.pick 16 4) :: joined 4 3) = false := by decide +kernel
example : sides (.access (half 1) :: .pure (.pick 16 2) :: joined 2 1) (.access (half 3) :: .pure (.pick 16 4) :: joined 3 4) = false := by
  decide +kernel
-- One old choice has two uses: one new choice is correct, and two independent new choices are not.
example : sides (.access (half 1) :: .pure (.pick 16 2) :: joined 2 2) (.access (half 3) :: .pure (.pick 16 4) :: joined 4 4) = true := by
  decide +kernel
example : sides (.access (half 1) :: .pure (.pick 16 2) :: joined 2 2)
    (.access (half 3) :: .pure (.pick 16 4) :: .pure (.pick 16 5) :: joined 4 5) = false := by decide +kernel
