import GMIR

/-!
The statements of Phase 2.8, A3 and A4, for a reader. Each example names the acceptance ID.
-/

open GMIR RegionCore

-- 28A13: a load of the bytes of the last store gives the stored value, poison included.
example (m : MemoryState) (st a : Nat) (x : Value 32) : (m.store st a 4 false x).load st a 4 false 32 = x :=
  m.load_store st a false x (by decide) rfl

-- 28A13: a load has the result of the sequential memory, and it changes one register.
example (e : MemoryEffect) (k : e.kind = .load) (x y : World) (h : e.run x = some y) :
    ∃ a, e.cell x.regs = some a ∧ y.mem = x.mem ∧
      y.regs = x.regs.set e.w e.reg (x.mem.load e.place.store a e.size e.big e.w) :=
  let ⟨a, c, _, m, r⟩ := MemoryEffect.run_load k h
  ⟨a, c, m, r⟩

-- 28A13: a store changes the memory state as the sequential memory states it.
example (e : MemoryEffect) (k : e.kind = .store) (x y : World) (h : e.run x = some y) :
    ∃ a, e.cell x.regs = some a ∧ y.regs = x.regs ∧
      y.mem = x.mem.store e.place.store a e.size e.big (x.regs e.w e.reg) :=
  let ⟨a, c, _, r, m⟩ := MemoryEffect.run_store k h
  ⟨a, c, r, m⟩

-- 28A13: poison addresses and accesses without permission are undefined. They are not skipped.
example (e : MemoryEffect) (x : World) (h : x.regs e.aw e.addr = .poison) : e.run x = none :=
  MemoryEffect.run_poison h

-- 28A11, 28A14: each byte outside the footprint, each other register and each permission stay.
example (e : MemoryEffect) (x y : World) (h : e.run x = some y) :
    ∃ write st a n, e.footprint x.regs = some (write, st, a, n) ∧ y.mem.access = x.mem.access ∧
      (∀ w r, ¬ (write = false ∧ w = e.w ∧ r = e.reg) → y.regs w r = x.regs w r) ∧
      ∀ st' b, ¬ (write = true ∧ st' = st ∧ a ≤ b ∧ b < a + n) → y.mem.bytes st' b = x.mem.bytes st' b :=
  MemoryEffect.run_frame h

-- 28A14: no program contains an effect without a meaning.
def someStore : MemoryEffect := { kind := .store, place := .space 1, aw := 64, addr := 0, size := 4, align := 4, w := 32, reg := 1 }
example : someStore.supported = true := by decide
example : ({ someStore with order := .volatile } : MemoryEffect).supported = false := by decide
example : ({ someStore with order := .atomic } : MemoryEffect).supported = false := by decide
example : ({ someStore with guard := some 3 } : MemoryEffect).supported = false := by decide
example : ({ someStore with update := some 3 } : MemoryEffect).supported = false := by decide
example : ({ someStore with extend := .sign } : MemoryEffect).supported = false := by decide
example : ({ someStore with lanes := 2 } : MemoryEffect).supported = false := by decide
example : ({ someStore with kind := .copy } : MemoryEffect).supported = false := by decide
example : ({ someStore with size := 2 } : MemoryEffect).supported = false := by decide

-- 28A15: the theorem compares complete behaviors. The accesses are internal, and the log of the machine has no event.
example (C : MemoryContract) (old new : MemoryProgram) (h : old.Refines C new) (r : Regs) (m : MemoryState)
    (entry : C.Entry m) (o' : MemoryObs) (run : new.machine.Returns (MemoryProgram.init (r, m)) [] o') :
    old.machine.Undefined (MemoryProgram.init (r, m)) [] ∨
      ∃ o, old.machine.Returns (MemoryProgram.init (r, m)) [] o ∧ MemoryObsRefines C o o' := by
  obtain ⟨s, hs, al⟩ := (h (r, m) entry).2 (.ret [] o') run
  cases s with
  | ret l o => obtain ⟨rfl, rel⟩ := al; exact .inr ⟨o, hs, rel⟩
  | ub l =>
    have e : l = [] := List.prefix_nil.1 al
    subst e
    exact .inl hs
  | div d => exact al.elim

-- 28A16: the observation has each byte of each address space that the contract does not hide. The only other bytes outside of it
-- are those of an object that does not escape. A proof hides no space.
example (C : MemoryContract) (visible : C.hidden = []) (st : Nat) (h : st < 16) : C.observes st = true := by
  simp [MemoryContract.observes, h, visible]
example (C : MemoryContract) (st : Nat) (h : st < 16) : C.observes st = !C.hidden.contains st := by
  simp [MemoryContract.observes, h]
example : MemoryContract.observes {frames := [⟨4, false⟩]} 16 = false := by decide
example : MemoryContract.observes {frames := [⟨4, true⟩]} 16 = true := by decide
example : MemoryContract.observes {frames := [⟨4, true⟩], hidden := [5]} 5 = false := by decide
example : MemoryContract.observes {frames := [⟨4, true⟩], hidden := [5]} 0 = true := by decide

-- 28A12, 28A16: two results with one different observable byte are not related, also without a register.
example (C : MemoryContract) (visible : C.hidden = []) (o o' : MemoryObs) (a : Nat) (x y : BitVec 8) (hx : o.mem.bytes 0 a = .val x)
    (hy : o'.mem.bytes 0 a = .val y) (ne : x ≠ y) : ¬ MemoryObsRefines C o o' := by
  intro h
  have r := h.2 0 a (by simp [MemoryContract.policy, MemoryContract.observes, visible])
  rw [hx, hy] at r
  exact ne r

-- The entry states of the contract exist, so no claim is vacuous for lack of an entry state.
example (C : MemoryContract) : ∃ m, C.Entry m := ⟨_, entryMemory_entry C [] []⟩

-- A 32-aligned address with exactly 24 readable bytes. This is a permission
-- countermodel, independent of the stricter witness policy for AMDGPU.
private def readable (n : Nat) : MemoryState where
  bytes _ _ := .val 0
  access _ a := if 32 ≤ a ∧ a < 32 + n then 1 else 0

example (view : Nat) : (readable 24).allows 1 view 32 24 = true ∧
    (readable 24).allows 1 view 32 32 = false := by
  constructor <;> rfl

example (view : Nat) : (readable 32).allows 1 view 32 (24 + 8) = true :=
  ((readable 32).allows_suffix 1 view 32 24 8 rfl).mpr rfl

-- A sublist suffices, but retained facts may also be reordered or repeated.
example : retained [1, 3] [1, 2, 3] = true := by decide +kernel
example : retained [2, 1, 2] [1, 2] = true := by decide +kernel
example : retained [1, 3] [1, 2] = false := by decide +kernel

-- The frame must reject a clobbered pair even on the sublist path.
private def paired : Rel := { kill := 7, pairs := [(32, 1, 2)] }
example : frameOK paired [] [] [] [] [] paired = true := by decide +kernel
example : frameOK paired [(32, 1)] [] [] [] [] paired = false := by decide +kernel
example : frameOK paired [] [(32, 2)] [] [] [] paired = false := by decide +kernel
example : frameOK paired [(32, 1)] [] [(32, 1, 2)] [] [] paired = true := by decide +kernel
example : paired.keeps [(32, 3, 3)] = true := by decide +kernel
example : paired.keeps [(32, 1, 1)] = false := by decide +kernel
