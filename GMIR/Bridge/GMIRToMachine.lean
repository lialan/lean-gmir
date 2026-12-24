import GMIR.Bridge.MemoryMapping
import GMIR.Machine.Observation
import GMIR.Machine.Arithmetic

namespace GMIR.Bridge
open Machine

/-- One scalar GMIR environment per work-item, with the surrounding wave context. -/
structure Source where
  regs : Lane → Regs
  memory : MemoryState
  control : Control

/-- Only the ordinary physical live-ins (represented by their COPY results
and the untouched frame) have fixed, defined bits. Other IDs are unrestricted. -/
def Domain (m : RegisterMapping) (s : Source) : Prop :=
  ∀ r l, s.regs l 32 (m.input r) ≠ .poison

structure Related (loc : Reg → Nat) (s : Source) (t : State) : Prop where
  regs : RegistersMatch loc s.regs t.vgpr
  memory : MemoryMapping s.memory t.memory
  control : s.control = t.control

def Entry (m : RegisterMapping) (z : Source × State) : Prop :=
  Domain m z.1 ∧ Related m.input z.1 z.2

theorem coverage (m : RegisterMapping) (s : Source) (h : Domain m s) :
    ∃ t, Entry m (s, t) := by
  obtain ⟨mem, hm⟩ := memoryCoverage s.memory
  exact ⟨⟨fun r l => bits (s.regs l 32 (m.input r)), mem, s.control⟩, h,
    fun _ _ => bits_spec _, hm, rfl⟩

/-- Conversely the ABI never excludes a concrete register file, memory or mask. -/
theorem targetCoverage (m : RegisterMapping) (t : State) : ∃ s, Entry m (s, t) := by
  classical
  let regs : Lane → Regs := fun l w i =>
    if h : ∃ r, m.input r = i then .val ((t.vgpr h.choose l).setWidth w) else .poison
  have read (r l) : regs l 32 (m.input r) = .val (t.vgpr r l) := by
    have h : ∃ q, m.input q = m.input r := ⟨r, rfl⟩
    simp [regs, h, m.distinct _ _ h.choose_spec]
  let mem : MemoryState := ⟨fun k i => .val (t.memory.bytes k i), t.memory.access⟩
  refine ⟨⟨regs, mem, t.control⟩, ?_, ?_, ⟨rfl, fun _ _ => rfl⟩, rfl⟩
  · intro r l
    dsimp only
    simp [read]
  · intro r l
    dsimp only
    rw [read]
    rfl

theorem inhabitedEntry (m : RegisterMapping) (c : Control) (mem : MemoryState) :
    ∃ z, Entry m z ∧ z.2.control = c := by
  let s : Source := ⟨fun _ _ _ => .val 0, mem, c⟩
  obtain ⟨t, ht⟩ := coverage m s (by intro r l e; cases e)
  exact ⟨(s, t), ht, ht.2.control.symm⟩

/-- The scalar expression has no overflow flags. The ABI binds a nonexecuting
work-item to the incoming destination, even if it aliases an operand. -/
def gAdd (m : RegisterMapping) (a : Add) (s : Source) : Source :=
  { s with
    regs := fun l => (s.regs l).set 32 m.result
      (if s.control.active l then
        GMIR.add (s.regs l 32 (m.input a.lhs)) (s.regs l 32 (m.input a.rhs))
       else s.regs l 32 (m.input a.dst))
    control := s.control.fallThrough }

/-- The active result is exactly the existing arithmetic family's unflagged expression. -/
theorem gAdd_expr (m : RegisterMapping) (a : Add) (s : Source) (l : Lane)
    (h : s.control.active l = true) :
    (gAdd m a s).regs l 32 m.result =
      (Expr.bin .add (.input (m.input a.lhs)) (.input (m.input a.rhs))).eval (s.regs l).env := by
  simp only [gAdd, Regs.set_same, h, ↓reduceIte]
  rfl

/-- Include the actual entry memory to require preservation even at poison bytes. -/
def observe (transform : State → State) (t : State) := (transform t, t.memory)

def Exit (m : RegisterMapping) (a : Add) (s : Source) (o : State × Machine.Memory) : Prop :=
  Related (m.exit a.dst) s o.1 ∧ o.1.memory = o.2

def Refines (m : RegisterMapping) (a : Add) (transform : State → State) : Prop :=
  RegionCore.BehaviorRefines (block (gAdd m a)).nondet (block (observe transform)).nondet
    Prod.fst Prod.snd (Entry m) (Exit m a)

theorem add_concretizes {x y : Value 32} {u v : Word}
    (hx : Concretizes x u) (hy : Concretizes y v) : Concretizes (add x y) (u + v) := by
  cases x <;> cases y <;> simp_all [add, strict, Concretizes]

/-- Every concretization works, including all choices for poison bytes. -/
theorem add_related (m : RegisterMapping) (a : Add) {s : Source} {t : State}
    (h : Related m.input s t) : Exit m a (gAdd m a s) (observe a.run t) := by
  refine ⟨⟨?_, h.memory, congrArg Control.fallThrough h.control⟩, rfl⟩
  intro r l
  by_cases hr : r = a.dst
  · subst r
    simp only [RegisterMapping.exit, ↓reduceIte, gAdd, Regs.set_same, observe, Add.run,
      h.control, true_and]
    split
    · exact add_concretizes (h.regs a.lhs l) (h.regs a.rhs l)
    · exact h.regs a.dst l
  · simp only [RegisterMapping.exit, hr, ↓reduceIte, gAdd, observe, Add.run, false_and]
    rw [Regs.set_other _ _ _ _ _ _ (fun h' => m.fresh r h'.2)]
    exact h.regs r l

theorem add_refines (m : RegisterMapping) (a : Add) : Refines m a a.run :=
  (block_iff _ _ _ _ _ _).mpr fun _ h => add_related m a h.2

end GMIR.Bridge
