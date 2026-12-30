import GMIR.FlatMemory

/-!
Checks of the memory architecture (Phase 2.8, 28G05 and 28G06). docs/phase28/architecture.md has the text.

A. The frozen definitions give the results that the plan names, for concrete bytes.
B. An effect outside the model has no result.
C. The observation policy finds a wrong byte that no register shows, and it does not compare lists of accesses.
D. Another execution model can use the same effects and states. `Disturbed` is only an example for this file: it is no
   model of a wave or of a thread, and no verdict uses it. It shows two facts. With an environment that does nothing,
   its results are those of `sequential`. With another environment they are not, so a sequential result is no concurrent
   result, and the interference assumption must be a part of the claim.
-/

namespace MemoryModelTest
open GMIR

def bytes (f : Nat → Nat) (level : Nat := 2) : MemoryState :=
  ⟨fun _ a => .val (BitVec.ofNat 8 (f a)), fun _ _ => level⟩

/-- 01 23 45 67 from address 8 on, and 0 in each other byte. -/
def digits : MemoryState := bytes fun a => if a = 8 then 0x01 else if a = 9 then 0x23 else if a = 10 then 0x45 else
  if a = 11 then 0x67 else 0

def at8 : Regs := fun w r => if r = 0 then .val (BitVec.ofNat w 8) else if r = 1 then .val (BitVec.ofNat w 0x11223344) else .poison

def load32 : MemoryEffect := { kind := .load, place := .space 1, aw := 64, addr := 0, size := 4, align := 4, w := 32, reg := 2 }
def store32 : MemoryEffect := { load32 with kind := .store, reg := 1 }

/-! ## A. Results -/

example : load32.supported = true ∧ store32.supported = true := by decide
example : (load32.run ⟨at8, digits⟩).map (fun x => x.regs 32 2) = some (.val 0x67452301) := by decide +kernel
example : ({ load32 with big := true }.run ⟨at8, digits⟩).map (fun x : World => x.regs 32 2) = some (.val 0x01234567) := by
  decide +kernel
example : (store32.run ⟨at8, digits⟩).map (fun x : World => (List.range 6).map fun i => x.mem.bytes 0 (7 + i)) =
    some [.val 0, .val 0x44, .val 0x33, .val 0x22, .val 0x11, .val 0] := by decide +kernel
/-- Undefined: a byte without permission, and an address that is no multiple of the stated alignment. -/
example : (load32.run ⟨at8, bytes (fun _ => 0) 0⟩).isNone = true ∧ (store32.run ⟨at8, bytes (fun _ => 0) 1⟩).isNone = true ∧
    ({ load32 with align := 16 }.run ⟨at8, digits⟩).isNone = true := by decide +kernel

/-! ## B. No meaning is not "no effect" -/

example : ({ load32 with order := .volatile }).supported = false ∧ ({ load32 with order := .atomic }).supported = false ∧
    ({ load32 with kind := .copy }).supported = false ∧ ({ load32 with guard := some 3 }).supported = false ∧
    ({ store32 with update := some 3 }).supported = false ∧ ({ store32 with lanes := 2 }).supported = false ∧
    ({ load32 with extend := .any }).supported = false ∧ ({ load32 with place := .space 2 }).supported = false ∧
    ({ load32 with place := .space 6 }).supported = false ∧ ({ load32 with place := .space 7 }).supported = false ∧
    ({ store32 with place := .space 4 }).supported = false ∧ ({ load32 with size := 0, w := 0 }).supported = false := by
  decide
example (x : World) (r : Option World) : ¬ sequential.allows { store32 with order := .volatile } x r :=
  sequential_refuses (by decide) x r

/-- A flat pointer can name local and private memory, which have their own stores. No program has both. -/
def loads (spaces : List Nat) : List MemoryBlock :=
  [⟨spaces.map fun n => .access { load32 with place := .space n }, .ret "end" []⟩]
example : ([[0, 3], [0, 5], [5, 0], [1, 5, 0], [4, 3, 0]].all fun l => !memoryBlocksOK (loads l)) = true := by decide +kernel
example : ([[0, 1, 4], [1, 3, 5], [4, 3, 5], [5, 5]].all fun l => memoryBlocksOK (loads l)) = true := by decide +kernel
/-- The two accesses can also be in different blocks. -/
example : memoryBlocksOK (loads [5] ++ loads [0]) = false := by decide +kernel

/-- The list can be long: a vector access has one entry for each lane. -/
example : memoryBlocksOK (loads (List.replicate 2000 5 ++ [3])) = true ∧
    memoryBlocksOK (loads (List.replicate 2000 5 ++ [0])) = false := by decide +kernel

/-! A real memory in which private address `a` is the flat address `2^40 + a`. A global pointer has no access there. -/

def aperture : Cell → Cell := fun c => if c.1 = 5 then (0, 2 ^ 40 + c.2) else c
def flat : MemoryState := ⟨fun st _ => if st < 16 then .val 7 else .poison, fun n _ => if n = 0 ∨ n = 5 then 2 else 0⟩

theorem aperture_flat : Aliasing aperture flat where
  same := by
    rintro ⟨s, a⟩ ⟨t, b⟩ h
    simp only [aperture] at h
    simp only [MemoryState.at, flat]
    split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> simp_all <;> omega
  inj := by
    intro s a b h
    simp only [aperture] at h
    split at h <;> simp only [Prod.mk.injEq] at h <;> omega
  frame := by
    rintro ⟨s, a⟩ ⟨t, b⟩ f h
    simp only [aperture] at h f
    split at h <;> split at h <;> simp only [Prod.mk.injEq] at h ⊢ <;> omega
  space := by
    intro n k a b _ _ ha hb
    simp only [flat] at ha hb
    have hn : n = 0 ∨ n = 5 := by split at ha <;> first | assumption | omega
    have hk : k = 0 ∨ k = 5 := by split at hb <;> first | assumption | omega
    rcases hn with rfl | rfl <;> rcases hk with rfl | rfl <;> decide

/-- The two sides of a claim can use the two names of one byte, and the claim holds also in this memory. -/
example (old new : MemoryProgram) (h : old.Refines ⟨[]⟩ new) (s : Regs) :
    RegionCore.SetRefines (MemoryObsRefines ⟨[]⟩) ((old.realMachine aperture).behaviors (MemoryProgram.init (s, flat)))
      ((new.realMachine aperture).behaviors (MemoryProgram.init (s, flat))) :=
  h.aliased aperture s flat ⟨by simp, by simp, by simp [flat]⟩ aperture_flat

/-- In this memory a store through the flat name changes the private byte. The model alone does not show that. -/
example : (flat.spread aperture (flat.store 0 (2 ^ 40 + 8) 1 false (.val (1#8)))).bytes 5 8 = .val 1 := by
  have h : ∃ c, aperture c = aperture (5, 8) ∧ (flat.store 0 (2 ^ 40 + 8) 1 false (.val (1#8))).at c ≠ flat.at c :=
    ⟨(0, 2 ^ 40 + 8), by decide, by decide +kernel⟩
  show spreadByte _ _ _ (aperture (5, 8)) _ = _
  unfold spreadByte
  rw [dite_eq_left h]
  obtain ⟨e, ne⟩ := h.choose_spec
  generalize h.choose = c at e ne
  obtain ⟨st, a⟩ := c
  by_cases g : st = 0 ∧ 2 ^ 40 + 8 ≤ a ∧ a < 2 ^ 40 + 8 + 1
  · obtain ⟨rfl, lo, hi⟩ := g
    have : a = 2 ^ 40 + 8 := by omega
    subst this
    decide +kernel
  · exact absurd (flat.store_other false _ g) ne

/-! ## C. Observation -/

def wrong : MemoryState := digits.store 0 12 1 false (.val (1#8))

/-- One wrong byte next to the range is a difference. -/
example : ¬ ObservationPolicy.all.Permits digits wrong :=
  ObservationPolicy.not_permits (st := 0) (a := 12) (x := 0) (y := 1) rfl (by decide +kernel) (by decide +kernel) (by decide)

/-- A policy that sees no byte would accept it. So neither program may select the policy. -/
example : (ObservationPolicy.mk fun _ _ => false).Permits digits wrong := by
  intro _ _ h
  cases h

/-- Two equal stores and one store leave the same memory. The number of accesses is not a result. -/
theorem store_twice {w : Nat} (m : MemoryState) (st at' n : Nat) (big : Bool) (x : Value w) :
    ObservationPolicy.all.Permits ((m.store st at' n big x).store st at' n big x) (m.store st at' n big x) := by
  intro st' a _
  by_cases c : st' = st ∧ at' ≤ a ∧ a < at' + n
  · obtain ⟨rfl, lo, hi⟩ := c
    obtain ⟨i, rfl⟩ : ∃ i, a = at' + i := ⟨a - at', by omega⟩
    rw [(m.store st' at' n big x).store_byte big x (by omega), m.store_byte big x (by omega)]
    exact .refl _
  · rw [(m.store st at' n big x).store_other big x c]
    exact .refl _

/-! ## D. Another execution model -/

/-- The memory can change by `env` before each access. -/
def Disturbed (env : World → World → Prop) (stay : ∀ x, env x x) : MemorySemantics World where
  covers := sequential.covers
  allows e x r := ∃ y, env x y ∧ sequential.allows e y r
  progress e x h := by
    obtain ⟨r, a⟩ := sequential.progress e x h
    exact ⟨r, x, stay x, a⟩
  closed e _ _ := fun ⟨y, _, a⟩ => sequential.closed e y _ a

/-- The assumption `no-other-agent` is the environment that does nothing. -/
theorem no_other_agent (e : MemoryEffect) (x : World) (r : Option World) :
    (Disturbed Eq fun _ => rfl).allows e x r ↔ sequential.allows e x r :=
  ⟨fun ⟨_, h, a⟩ => h ▸ a, fun a => ⟨x, rfl, a⟩⟩

/-- Without the assumption the same load can give another value: a sequential result does not hold there. -/
theorem not_concurrent : ∃ env stay e x r, (Disturbed env stay).allows e x r ∧ ¬ sequential.allows e x r := by
  refine ⟨fun _ _ => True, fun _ => trivial, load32, ⟨at8, digits⟩, load32.run ⟨at8, bytes fun _ => 0⟩,
    ⟨⟨at8, bytes fun _ => 0⟩, trivial, by decide, rfl⟩, ?_⟩
  rintro ⟨_, h⟩
  have := congrArg (Option.map fun x : World => x.regs 32 2) h
  revert this
  decide +kernel

end MemoryModelTest

#print axioms GMIR.sequential_refuses
#print axioms GMIR.MemoryEffect.supported_plain
#print axioms GMIR.MemoryEffect.supported_kind
#print axioms GMIR.MemoryEffect.run_frame
#print axioms GMIR.MemoryState.load_store
#print axioms GMIR.ObservationPolicy.permits_hidden
#print axioms GMIR.ObservationPolicy.not_permits
#print axioms MemoryModelTest.store_twice
#print axioms MemoryModelTest.no_other_agent
#print axioms MemoryModelTest.not_concurrent
