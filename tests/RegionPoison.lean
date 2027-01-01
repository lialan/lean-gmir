import GMIR

/-!
Why two forms of a lowered load have no proof (`GMIR/MemoryPoison.lean`), and how lanes of the entry get one (`GMIR/MemoryJoined.lean`).
If one of the first two statements changes, the model of poison or of readable bytes changed.
-/

open GMIR RegionCore

def contract : MemoryContract := { frames := [] }
def pointer : GMIR.EntryContract := ⟨[(64, 100)]⟩

def readAt (addr size align w reg : Nat) : MemoryInst :=
  .access { kind := .load, place := .space 1, aw := 64, addr := addr, size := size, align := align, w := w, reg := reg }

def sumOf (dst offset : Nat) : MemoryInst :=
  .pure (.det ⟨64, dst, .bin .add (.input (n := 64) 100) (.lit (BitVec.ofNat 64 offset))⟩)

def twoHalves : List (Nat × Nat) := [(16, 20), (16, 21)]

/-- The pointer is 4096, and the first `bytes` bytes permit a read. Each byte is 0, except the poison bytes `holes`. -/
def entry (bytes : Nat) (holes : List Nat) : PoisonWitness :=
  ⟨⟨[(64, 100, 4096)], [(0, 4096, bytes, 1)], [], 1, [[]], []⟩, holes.map fun k => (0, 4096 + k)⟩

/-! ## Two lanes in one scalar -/

/-- A load of `<2 x s16>`. -/
def laneLoads : MemoryProgram := ⟨[⟨[readAt 100 2 4 16 20, sumOf 1 2, readAt 1 2 2 16 21], .ret "end" twoHalves⟩], by decide +kernel, by decide +kernel⟩
/-- A load of `s32` and its two halves. -/
def packedLoad : MemoryProgram := ⟨[⟨[readAt 100 4 4 32 2, .pure (.det ⟨16, 20, .part (.input (n := 32) 2) 0⟩),
  .pure (.det ⟨16, 21, .part (.input (n := 32) 2) 1⟩)], .ret "end" twoHalves⟩], by decide +kernel, by decide +kernel⟩

-- Byte 0 is poison. The old lane 1 has the value 0, and the new one is poison.
theorem packed_loses : ¬ laneLoads.RefinesOn contract packedLoad (GMIR.EntryContract.Holds pointer) :=
  MemoryProgram.not_refinesOn_of_loses (w := entry 4 [0]) (GMIR.EntryContract.of_entryRegs pointer (by decide +kernel)) (by decide +kernel)
-- Without a poison byte the two sides agree, so the poison byte is the only cause.
example : MemoryProgram.loses contract laneLoads packedLoad (entry 4 []) = false := by decide +kernel
-- The opposite direction loses nothing for these entry states.
example : (List.range 4).all (fun k => !MemoryProgram.loses contract packedLoad laneLoads (entry 4 [k])) = true := by decide +kernel

/-! ## A load of the aligned block -/

def narrow : MemoryProgram := ⟨[⟨[readAt 100 2 4 16 20], .ret "end" [(16, 20)]⟩], by decide +kernel, by decide +kernel⟩
def wide : MemoryProgram := ⟨[⟨[readAt 100 4 4 32 2, .pure (.det ⟨16, 20, .part (.input (n := 32) 2) 0⟩)], .ret "end" [(16, 20)]⟩],
  by decide +kernel, by decide +kernel⟩

-- The byte 2 is readable and poison. The old side does not read it.
theorem wide_loses : ¬ narrow.RefinesOn contract wide (GMIR.EntryContract.Holds pointer) :=
  MemoryProgram.not_refinesOn_of_loses (w := entry 4 [2]) (GMIR.EntryContract.of_entryRegs pointer (by decide +kernel)) (by decide +kernel)
-- The byte 2 is not readable.
theorem wide_traps : ¬ narrow.RefinesOn contract wide (GMIR.EntryContract.Holds pointer) :=
  MemoryProgram.not_refinesOn_of_loses (w := entry 2 []) (GMIR.EntryContract.of_entryRegs pointer (by decide +kernel)) (by decide +kernel)

/-! ## Arbitrary values of the old side -/

/-- One loaded lane and one `G_IMPLICIT_DEF`. -/
def half : MemoryProgram := ⟨[⟨[readAt 100 2 4 16 20, .pure (.pick 16 21)], .ret "end" twoHalves⟩], by decide +kernel, by decide +kernel⟩
/-- A new poison lane in the place of an old `G_IMPLICIT_DEF` is no difference, because poison is one of its readings. -/
example : (List.range 4).all (fun k => MemoryProgram.loses contract half packedLoad (entry 4 [k]) == decide (2 ≤ k)) = true := by decide +kernel
-- An undefined high part does not make the old value poison.
def extended : MemoryProgram := ⟨[⟨[readAt 100 2 4 16 1, .pure (.anyext 16 32 20 1)], .ret "end" [(32, 20)]⟩], by decide +kernel, by decide +kernel⟩
def word : MemoryProgram := ⟨[⟨[readAt 100 4 4 32 20], .ret "end" [(32, 20)]⟩], by decide +kernel, by decide +kernel⟩
example : (List.range 4).map (fun k => MemoryProgram.loses contract extended word (entry 4 [k])) = [false, false, true, true] := by decide +kernel
-- The state must be one that the caller can give: no frame object, and no poison byte in a hidden space.
example : MemoryProgram.loses { frames := [⟨4, true⟩] } laneLoads packedLoad (entry 4 [0]) = false := by decide +kernel
example : MemoryProgram.loses { frames := [], hidden := [0] } laneLoads packedLoad (entry 4 [0]) = false := by decide +kernel

/-! ## Lanes of the entry -/

def writeAt (addr size align w reg : Nat) : MemoryInst :=
  .access { kind := .store, place := .space 1, aw := 64, addr := addr, size := size, align := align, w := w, reg := reg }
def storeLanes : List MemoryInst := [writeAt 100 2 4 16 101, sumOf 1 2, writeAt 1 2 2 16 102]
def storeWord (a b : Nat) : List MemoryInst :=
  [.pure (.det ⟨32, 2, .merge (.more (.input (n := 16) a) (.last (.input (n := 16) b)))⟩), writeAt 100 4 4 32 2]
def joinedStores (A B : List MemoryInst) : Bool :=
  dividedOK [(32, 99), (64, 100)] [] (joinedLanes 16 2 101 99 ++ A) (joinedLanes 16 2 101 99 ++ B)

example : joinedStores storeLanes (storeWord 101 102) = true := by decide +kernel
-- Without the entry contract a poison lane makes the word poison.
example : dividedOK [(64, 100), (16, 101), (16, 102)] [] storeLanes (storeWord 101 102) = false := by decide +kernel
-- The lanes are in the wrong order, or one is lost.
example : joinedStores storeLanes (storeWord 102 101) = false := by decide +kernel
example : joinedStores storeLanes (storeWord 101 101) = false := by decide +kernel
-- The wide value must be in a register that the program does not have.
example : (storeWord 101 102).all (MemoryInst.avoids (32, 99)) = true := by decide +kernel
example : (storeWord 101 102).all (MemoryInst.avoids (32, 2)) = false := by decide +kernel
