import GMIR.MemoryVector

/-!
Four LLVM vector elements, one little-endian global store. All memory statements
are sequential in one execution context. No other agent changes memory read by
the function or observes intermediate states. Global memory need not be private.
-/

namespace GMIR.Packing

def pack (x : Fin 4 → BitVec 32) : BitVec 32 :=
  (x 0 &&& 255) ||| ((x 1 &&& 255) <<< 8) |||
    ((x 2 &&& 255) <<< 16) ||| ((x 3 &&& 255) <<< 24)

def extractByteLE (v : BitVec 32) (i : Fin 4) : BitVec 8 := v.extractLsb' (8 * i.val) 8

def trunc8 (v : BitVec 32) : BitVec 8 := v.setWidth 8

theorem extract_pack (x : Fin 4 → BitVec 32) (i : Fin 4) :
    extractByteLE (pack x) i = trunc8 (x i) := by
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rcases cases4 with rfl | rfl | rfl | rfl <;>
    simp [extractByteLE, pack, trunc8, ht, BitVec.getLsbD_shiftLeft, -BitVec.reduceAllOnes,
      show 255#32 = (BitVec.allOnes 8).setWidth 32 by rfl, show (3 : Fin 4).val = 3 by rfl] <;> grind

/-- The scalar instructions use strict GMIR operations, including the shift range check. -/
def strictPack (x : Fin 4 → Value 32) : Value 32 :=
  let mask := fun i => Op.and.eval (x i) (.val 255)
  let part := fun i (s : BitVec 32) => shift (· <<< ·) (mask i) (.val s)
  Op.or.eval (Op.or.eval (Op.or.eval (mask 0) (part 1 8)) (part 2 16)) (part 3 24)

/-- Only defined lanes permit the reduction to bit-vector packing. -/
theorem byte_strictPack (x : Fin 4 → Value 32) (defined : ∀ i, x i ≠ .poison) (i : Fin 4) :
    byteOf (strictPack x) i.val = (resizeVal false (x i) : Value 8) := by
  have val : ∀ j, ∃ b, x j = .val b := by
    intro j
    cases e : x j with
    | poison => exact False.elim (defined j e)
    | val b => exact ⟨b, rfl⟩
  obtain ⟨bits, hb⟩ := Classical.axiomOfChoice val
  have packed : strictPack x = .val (pack bits) := by
    rw [funext hb]
    rfl
  rw [packed, hb i]
  change Value.val (BitVec.ofNat 8 ((pack bits).toNat / 256 ^ i.val)) = .val (trunc8 (bits i))
  rw [← extract_pack bits i]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [byteOf_bits _ _ _ ht]
  simp [extractByteLE, ht]

def lanes (x : Fin 4 → Value 32) : List (Value 8) :=
  List.ofFn fun i => resizeVal false (x i)

private theorem load_one (m : MemoryState) (st a : Nat) :
    m.load st a 1 false 8 = m.bytes st a := by
  change (match joinBytes [m.bytes st a] with
    | none => Value.poison | some n => Value.val (BitVec.ofNat 8 n)) = _
  cases m.bytes st a with
  | poison => rfl
  | val b => simp [joinBytes]

/-- Equality of the full memories, including permissions and every other byte. -/
theorem store_pack (m : MemoryState) (st a : Nat) (x : Fin 4 → Value 32)
    (defined : ∀ i, x i ≠ .poison) :
    m.storeLanes st a 1 false (lanes x) = m.store st a 4 false (strictPack x) := by
  refine MemoryState.same rfl ?_
  intro t b
  by_cases inside : t = st ∧ a ≤ b ∧ b < a + 4
  · obtain ⟨rfl, lo, hi⟩ := inside
    let i : Fin 4 := ⟨b - a, by omega⟩
    have get : (lanes x)[i.val]? = some (resizeVal false (x i) : Value 8) := by
      unfold lanes
      rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    have read := MemoryState.storeLanes_get (w := 8) (st := t) (big := false) (n := 1)
      (by decide) rfl (lanes x) m a i.val _ get
    simp only [MemoryState.loadLane, Nat.mul_one, load_one] at read
    rw [show b = a + i.val by dsimp [i]; omega, read, MemoryState.store_byte _ _ _ i.isLt]
    exact (byte_strictPack x defined i).symm
  · rw [MemoryState.storeLanes_other _ _ _ (by simpa [lanes] using inside),
        MemoryState.store_other _ _ _ inside]

/-- Plain global store. The alignment is the MMO alignment, independent of size. -/
def word (addr reg align : Nat) : MemoryEffect :=
  { kind := .store, place := .space 1, aw := 64, addr, size := 4, align, w := 32, reg }

def vector (addr align : Nat) : MemoryEffect :=
  { word addr 0 align with lanes := 4 }

/-- The exact domain of the access, including the last byte and no others. -/
theorem whole_iff (addr align a : Nat) (s : Regs) (m : MemoryState) :
    (vector addr align).whole ⟨s, m⟩ = some a ↔
      (∃ p : BitVec 64, s 64 addr = .val p ∧ p.toNat = a) ∧
      a % align = 0 ∧ a + 4 ≤ 2 ^ 64 ∧ ∀ i < 4, 2 ≤ m.access 1 (a + i) := by
  simp only [MemoryEffect.whole, MemoryEffect.cell, vector, word, MemoryEffect.level, Place.view]
  cases s 64 addr with
  | poison => simp
  | val p =>
    split <;> simp_all [MemoryState.allows, List.all_eq_true, List.mem_range] <;> grind

/-- The expansion touches one byte per lane. Its optional range check
    reads precisely the original four bytes. Neither access can wrap. -/
theorem footprints {addr align a : Nat} (y : World)
    (cell : (vector addr align).cell y.regs = some a) (i : Fin 4) (tmp r c : Nat) :
    let e := vector addr align
    (e.lane 1 i.val tmp r).footprint (laneRegs e 1 i.val tmp y.regs) =
      some (true, 0, a + i.val, 1) ∧
    (e.range c).footprint y.regs = some (false, 0, a, 4) ∧
    a + i.val < a + 4 ∧ a + 4 ≤ 2 ^ 64 := by
  have fits := cell_space (n := 1) rfl cell
  have lane := lane_cell (n := 4) (b := 1) (t := tmp) (r := r) rfl cell fits
    (by decide) i.isLt (by intros; contradiction)
  have range : ((vector addr align).range c).cell y.regs = some a :=
    (MemoryEffect.cell_eq (e := vector addr align) (f := (vector addr align).range c)
      rfl rfl rfl rfl rfl _).trans cell
  dsimp only
  rw [MemoryEffect.footprint, lane, Nat.mul_one, MemoryEffect.footprint, range]
  exact ⟨rfl, rfl, Nat.add_lt_add_left i.isLt _, fits⟩

/-- The vector instruction list and the scalar effect have identical failure
    conditions and final memory. The caller supplies the two register files
    after truncation and strict packing. Only their address values must agree.
    The vector expansion may also write its private temporaries. -/
theorem store_runs {addr dest reg align : Nat} {l : List (Nat × Nat)}
    {c : Option Nat} {A : List MemoryInst}
    (alignment : align = 1 ∨ align = 2 ∨ align = 4)
    (expanded : (vector addr align).vector 1 l c = some A)
    (m : MemoryState) (s t : Regs) (address : t 64 dest = s 64 addr)
    (x : Fin 4 → Value 32) (defined : ∀ i, x i ≠ .poison)
    (source : (l.map fun p => s 8 p.2) = lanes x)
    (target : t 32 reg = strictPack x) :
    (word dest reg align).supported = true ∧
    (word dest reg align).footprint t = (vector addr align).footprint s ∧
    match (vector addr align).whole ⟨s, m⟩ with
    | none => (word dest reg align).run ⟨t, m⟩ = none ∧
        ∀ r, MemoryRuns A ⟨s, m⟩ r ↔ r = none
    | some a => ∃ u mem,
        (word dest reg align).run ⟨t, m⟩ = some ⟨t, mem⟩ ∧
        (∀ r, MemoryRuns A ⟨s, m⟩ r ↔ r = some ⟨u, mem⟩) ∧
        mem.access = m.access ∧
        (∀ i : Fin 4, mem.bytes 0 (a + i.val) = resizeVal false (x i)) ∧
        ∀ st b, ¬ (st = 0 ∧ a ≤ b ∧ b < a + 4) → mem.bytes st b = m.bytes st b := by
  have cell : (word dest reg align).cell t = (vector addr align).cell s := by
    simp only [MemoryEffect.cell, word, vector, address]
    cases s 64 addr <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rcases alignment with rfl | rfl | rfl <;> rfl
  · rw [MemoryEffect.footprint, MemoryEffect.footprint, cell]
    rfl
  have runs := MemoryEffect.vector_store_runs expanded rfl ⟨s, m⟩ (fun _ h => (h rfl).elim)
  have run : (word dest reg align).run ⟨t, m⟩ =
      ((vector addr align).whole ⟨s, m⟩).map
        (fun a => World.mk t (m.store 0 a 4 false (strictPack x))) := by
    unfold MemoryEffect.run MemoryEffect.whole
    simp only [cell]
    cases (vector addr align).cell s with
    | none => rfl
    | some a =>
      simp only [word, vector, MemoryEffect.level, Place.view, Place.store, target]
      by_cases h : m.allows 2 1 a 4 = true <;> simp [h]
  cases ha : (vector addr align).whole ⟨s, m⟩ with
  | none =>
    rw [ha] at runs run
    exact ⟨run, runs⟩
  | some a =>
    rw [ha] at runs run
    obtain ⟨u, hu, _⟩ := runs
    change ∀ r, MemoryRuns A ⟨s, m⟩ r ↔
      r = some ⟨u, m.storeLanes 0 a 1 false (l.map fun p => s 8 p.2)⟩ at hu
    rw [source, store_pack m 0 a x defined] at hu
    refine ⟨u, m.store 0 a 4 false (strictPack x), run, hu, rfl, ?_,
      fun _ _ h => m.store_other _ _ h⟩
    intro i
    rw [MemoryState.store_byte _ _ _ i.isLt]
    exact byte_strictPack x defined i

end GMIR.Packing
