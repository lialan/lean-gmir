import GMIR.MemoryLoad

/-!
The meaning of an indexed load (Phase 2.8, B3; 28A13 and 28A14 for this form). GMIR/MemoryVector.lean has the vector accesses.

The importer (`integration/region_load.py`) writes this load as ordinary instructions. This file states what it
means and proves that the instructions compute exactly this. So `MemoryEffect.run` stays the only definition that reads
memory, and no rule of the proof search and no part of a refutation knows an index.

* **Indexed load.** The new address is the base plus the offset, modulo the width of the address. The value comes from the new
  address (pre-indexed) or from the base (post-indexed). Both are results of one execution. If the access is undefined, the
  complete instruction is undefined, also if nothing reads the value.
-/

namespace GMIR
open RegionCore

/-! ## Instructions without a choice -/

def MemoryInst.fixed : MemoryInst → Bool
  | .pure (.det _) => true
  | .access _ => true
  | _ => false

def runFixed : List MemoryInst → World → Option World
  | [], x => some x
  | i :: A, x => (i.run x 0).bind (runFixed A)

theorem MemoryInst.run_fixed {i : MemoryInst} (h : i.fixed = true) (x : World) (n : Nat) : i.run x n = i.run x 0 := by
  cases i with
  | access e => rfl
  | pure i => cases i <;> first | rfl | cases h

theorem runFixed_spec : ∀ {A : List MemoryInst}, A.all MemoryInst.fixed = true → ∀ (x : World) (r : Option World),
    MemoryRuns A x r ↔ r = runFixed A x
  | [], _, x, r => by
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .nil x
  | i :: A, h, x, r => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [runFixed]
    constructor
    · intro m
      cases m with
      | trap e => rw [MemoryInst.run_fixed h.1] at e; rw [e]; rfl
      | cons e rest => rw [MemoryInst.run_fixed h.1] at e; rw [e]; exact (runFixed_spec h.2 _ _).1 rest
    · intro m
      cases e : i.run x 0 with
      | none => rw [e] at m; subst m; exact .trap e
      | some y => rw [e] at m; exact .cons e ((runFixed_spec h.2 _ _).2 m)

theorem runFixed_append (A B : List MemoryInst) (x : World) : runFixed (A ++ B) x = (runFixed A x).bind (runFixed B) := by
  induction A generalizing x with
  | nil => rfl
  | cons i A ih =>
    simp only [List.cons_append, runFixed]
    cases i.run x 0 with
    | none => rfl
    | some y => exact ih y

/-! ## Indexed loads -/

/-- `load` is the load at the base. `offset` has the width of the address, and `next` gets the new address. -/
structure IndexedLoad where
  load : MemoryEffect
  offset : Nat
  next : Nat
  pre : Bool

/-- The new address. -/
def IndexedLoad.sum (i : IndexedLoad) (s : Regs) : Value i.load.aw :=
  Op.add.eval (s i.load.aw i.load.addr) (s i.load.aw i.offset)

/-- The registers after the address update, and the load at its address. The load is an ordinary `MemoryEffect`. -/
def IndexedLoad.run (i : IndexedLoad) (x : World) : Option World :=
  -- The address operand of the access gets the old or the new address. Nothing else in the effect changes.
  let at' : Value i.load.aw := if i.pre then i.sum x.regs else x.regs i.load.aw i.load.addr
  match i.load.cell (x.regs.set i.load.aw i.load.addr at') with
  | none => none
  | some a =>
    if x.mem.allows 1 i.load.place.view a i.load.size = true then
      some ⟨(x.regs.set i.load.aw i.next (i.sum x.regs)).set i.load.w i.load.reg
        (x.mem.load i.load.place.store a i.load.size i.load.big i.load.w), x.mem⟩
    else none

/-- The instructions of the importer. -/
def IndexedLoad.expand (i : IndexedLoad) : List MemoryInst :=
  [.pure (.det ⟨i.load.aw, i.next, .bin .add (.input i.load.addr) (.input i.offset)⟩),
   .access { i.load with addr := if i.pre then i.next else i.load.addr }]

/-- The base register of a frame object. -/
def Place.base : Place → Option Nat
  | .space _ => none
  | .frame _ b => some b

/-- The cell depends only on the value of the address and on the base of the object. -/
theorem MemoryEffect.cell_at {e : MemoryEffect} {addr reg w size align : Nat} {s t : Regs} (sz : size = e.size) (al : align = e.align)
    (h : s e.aw addr = t e.aw e.addr) (b : ∀ q, e.place.base = some q → s e.aw q = t e.aw q) :
    ({ e with addr := addr, reg := reg, w := w, size := size, align := align } : MemoryEffect).cell s = e.cell t := by
  subst sz al
  unfold MemoryEffect.cell
  dsimp only
  rw [h]
  cases t e.aw e.addr with
  | poison => rfl
  | val a =>
    dsimp only
    split
    · cases p : e.place with
      | space n => rfl
      | frame k q => dsimp only; rw [b q (by rw [p]; rfl)]; cases t e.aw q <;> rfl
    · rfl

/-- **The instructions of the importer are the indexed load**, for the value, the new address and undefined behavior. -/
theorem IndexedLoad.expand_runs (i : IndexedLoad) (kind : i.load.kind = .load) (fresh : i.next ≠ i.load.addr)
    (object : ∀ b, i.load.place.base = some b → b ≠ i.next ∧ b ≠ i.load.addr) (x : World) (r : Option World) :
    MemoryRuns i.expand x r ↔ r = i.run x := by
  rw [runFixed_spec (by rfl)]
  have first : (MemoryInst.pure (.det ⟨i.load.aw, i.next, .bin .add (.input i.load.addr) (.input i.offset)⟩)).run x 0 =
      some ⟨x.regs.set i.load.aw i.next (i.sum x.regs), x.mem⟩ := by
    simp [MemoryInst.run, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, IndexedLoad.sum]
  have cell : ({ i.load with addr := if i.pre then i.next else i.load.addr } : MemoryEffect).cell
      (x.regs.set i.load.aw i.next (i.sum x.regs)) =
      i.load.cell (x.regs.set i.load.aw i.load.addr (if i.pre then i.sum x.regs else x.regs i.load.aw i.load.addr)) := by
    refine MemoryEffect.cell_at rfl rfl ?_ fun b hb => ?_
    · rw [Regs.set_same]
      cases i.pre with
      | true => simp only [ite_true, Regs.set_same]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Regs.set_other _ _ _ _ _ _ fun ⟨_, q⟩ => fresh q.symm
    · have o := object b hb
      rw [Regs.set_other _ _ _ _ _ _ fun ⟨_, q⟩ => o.1 q, Regs.set_other _ _ _ _ _ _ fun ⟨_, q⟩ => o.2 q]
  have eq : runFixed i.expand x = i.run x := by
    simp only [IndexedLoad.expand, runFixed, first, Option.bind_some]
    show (MemoryEffect.run _ _).bind _ = _
    unfold MemoryEffect.run IndexedLoad.run
    rw [cell]
    dsimp only
    cases i.load.cell _ with
    | none => rfl
    | some a =>
      simp only [MemoryEffect.level, kind, ite_true]
      split <;> rfl
  rw [eq]

end GMIR
