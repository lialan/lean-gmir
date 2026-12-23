import GMIR

/-!
The statements of Phase 2.8, B3, for a reader. Each example names the acceptance ID.
-/

open GMIR RegionCore

/-- The bytes `bs` from address 16 of store 0, which can be read. Each other byte is poison. -/
def bytes (bs : List Nat) : MemoryState where
  bytes st a := if st = 0 ∧ 16 ≤ a ∧ a < 16 + bs.length then .val (BitVec.ofNat 8 (bs.getD (a - 16) 0)) else .poison
  access _ a := if 16 ≤ a ∧ a < 16 + bs.length then 1 else 0

/-- Register 0 has the address 16, and register 1 has the offset 4. -/
def start : Regs := Regs.set (Regs.set (fun _ _ => .poison) 64 0 (.val 16)) 64 1 (.val 4)

def load (size : Nat) : MemoryEffect :=
  { kind := .load, place := .space 1, aw := 64, addr := 0, size := size, align := size, w := 8 * size, reg := 2 }

/-- The value and the new address of an indexed load of i32, or `none` for undefined behavior. -/
def indexed (pre : Bool) (m : MemoryState) : Option (Value 32 × Value 64) :=
  (IndexedLoad.run { load := load 4, offset := 1, next := 3, pre := pre } ⟨start, m⟩).map fun x => (x.regs 32 2, x.regs 64 3)

-- 28B09: the memory has 1 at p and 2 at p + 4. The new address is p + 4 in both forms.
example : indexed false (bytes [1, 0, 0, 0, 2, 0, 0, 0]) = some (.val 1, .val 20) := by decide
example : indexed true (bytes [1, 0, 0, 0, 2, 0, 0, 0]) = some (.val 2, .val 20) := by decide

-- 28B09: only the address of the access needs a permission.
example : indexed false (bytes [1, 0, 0, 0]) = some (.val 1, .val 20) := by decide
example : indexed true (bytes [1, 0, 0, 0]) = none := by decide

-- 28A13: the importer's instructions for an indexed load have exactly this meaning.
example (i : IndexedLoad) (kind : i.load.kind = .load) (fresh : i.next ≠ i.load.addr)
    (object : ∀ b, i.load.place.base = some b → b ≠ i.next ∧ b ≠ i.load.addr) (x : World) (r : Option World) :
    MemoryRuns i.expand x r ↔ r = i.run x := i.expand_runs kind fresh object x r

/-- The two lanes of a load of `<2 x i16>`, or `none` for undefined behavior. -/
def lanes (m : MemoryState) : Option (Value 16 × Value 16) :=
  (({ load 4 with w := 16, lanes := 2 } : MemoryEffect).vector 2 [(12, 13), (15, 16)] (some 10)).bind fun A =>
    (runAll A ⟨start, m⟩).map fun x => (x.regs 16 13, x.regs 16 16)

/-- As `bytes`, but the byte `k` can be read and is poison. -/
def hole (bs : List Nat) (k : Nat) : MemoryState :=
  { bytes bs with bytes := fun st a => if a = 16 + k then .poison else (bytes bs).bytes st a }

-- 28A13: the lane 0 is at the lowest address, and each lane is little-endian.
example : lanes (bytes [1, 2, 3, 4]) = some (.val 0x0201, .val 0x0403) := by decide +kernel
-- 28A13: a poison byte makes only its own lane poison.
example : lanes (hole [1, 2, 3, 4] 3) = some (.val 0x0201, .poison) := by decide +kernel
-- 28A13: the importer writes a list that the theorem accepts. So `none` below is undefined behavior.
example : (({ load 4 with w := 16, lanes := 2 } : MemoryEffect).vector 2 [(12, 13), (15, 16)] (some 10)).isSome = true := by decide +kernel
-- 28A14: the complete range needs a permission, also for a lane that nothing reads.
example : lanes (bytes [1, 2, 3]) = none := by decide +kernel

/-- Nothing is known about a register except that `f` holds for its value. -/
def known (r : Nat) (f : Fact) : Nat → Nat → Option Fact := fun w q => if q = r then some f else some (.self w q)

/-- A value with 24 high zeros and its own low byte. -/
def low (r : Nat) : Fact := ⟨some (32, r), (List.range 32).map fun i => if i < 8 then .src i else .zero⟩

-- 28B11: the minimum of two bytes is a byte. If one operand can be 0xffffffff, the statement does not follow.
example : (Expr.bin .smin (.input 0) (.input 1) : Expr 32).own (fun w q => some (if q ≤ 1 then low q else .self w q)) (low 5) (32, 5) =
    true := by decide +kernel
example : (Expr.bin .smin (.input 0) (.input 1) : Expr 32).own (known 0 (low 0)) (low 5) (32, 5) = false := by decide +kernel
example : (Expr.bin .smax (.input 0) (.input 1) : Expr 32).own (known 1 (low 1)) (low 5) (32, 5) = false := by decide +kernel

-- 28B11: the smaller mask is wrong for a byte, so a fact for 7 bits does not follow.
example : (Expr.bin .smin (.input 0) (.input 1) : Expr 32).own (fun w q => some (if q ≤ 1 then low q else .self w q))
    ⟨some (32, 5), (List.range 32).map fun i => if i < 7 then .src i else .zero⟩ (32, 5) = false := by decide +kernel

-- 28B10: an edge keeps a relation of the memories only if the kernel decides it for the PHIs of this edge.
example {J J' : MemRel} {so : Regs} {mo mn : MemoryState} {po : List Inst} (h : J.Holds so mo mn)
    (once : (po.map Inst.def).Nodup) (ok : J.crosses po J' = true) : J'.Holds (transfer po so) mo mn := h.crosses once ok

-- 28B10: at the entry of the function nothing is known, and each block has its own relation.
example {C : MemoryContract} {old new : MemoryProgram} (Γ : Nat → Rel) (Λ : Nat → MemRel)
    (entry : ((Γ 0).entryOK && (Λ 0).start) = true)
    (blocks : MemoryBlocksSim C Γ Λ 0 old.blocks new.blocks) : old.Refines C new :=
  MemoryProgram.refines_of_blocks Γ Λ entry blocks
