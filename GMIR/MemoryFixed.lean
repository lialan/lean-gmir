import GMIR.MemoryForms

namespace GMIR
open RegionCore

/-- A block with a memory-only exit. Failure still denotes undefined behavior. -/
def finalMemory (code : List MemoryInst) (s : Regs) (m : MemoryState) : Option MemoryState :=
  (runFixed code ⟨s, m⟩).map World.mem

theorem finalMemory.nil (s : Regs) (m : MemoryState) : finalMemory [] s m = some m := rfl

theorem finalMemory.det (i : Inst) (rest : List MemoryInst) (s : Regs) (m : MemoryState) :
    finalMemory (.pure (.det i) :: rest) s m =
      if i.e.traps s.env then none else finalMemory rest (s.set i.w i.dst (i.e.eval s.env)) m := by
  simp only [finalMemory, runFixed, MemoryInst.run, ChoiceInst.run, Inst.exec]
  split <;> rfl

/-- Keep each access in order. Bind the continuation to the actual memory
    after the access, including the range check of a vector store. -/
theorem finalMemory.access (e : MemoryEffect) (rest : List MemoryInst) (s : Regs) (m : MemoryState) :
    finalMemory (.access e :: rest) s m =
      (e.cell s).bind fun a =>
        if m.allows e.level e.place.view a e.size then
          match e.kind with
          | .store => finalMemory rest s (m.store e.place.store a e.size e.big (s e.w e.reg))
          | .load => finalMemory rest (s.set e.w e.reg (m.load e.place.store a e.size e.big e.w)) m
          | _ => none
        else none := by
  simp only [finalMemory, runFixed, MemoryInst.run, MemoryEffect.run]
  cases e.cell s with
  | none => rfl
  | some a =>
    simp only [Option.bind_some] <;> split <;> try rfl
    cases e.kind <;> rfl

def checkedAddress {w : Nat} (align size : Nat) (addr : Value w) : Option Nat :=
  match addr with
  | .poison => none
  | .val a => if a.toNat % align = 0 ∧ a.toNat + size ≤ 2 ^ w then some a.toNat else none

theorem MemoryEffect.spaceCell (e : MemoryEffect) (s : Regs) (h : ∃ n, e.place = .space n) :
    e.cell s = checkedAddress e.align e.size (s e.aw e.addr) := by
  obtain ⟨n, h⟩ := h
  unfold MemoryEffect.cell checkedAddress
  cases s e.aw e.addr <;> simp [h]

theorem finalMemory.sameGuard {p : Prop} [Decidable p] {a b : Option MemoryState}
    (h : ¬ p → a = b) : (if p then none else a) = (if p then none else b) := by
  split <;> simp_all

/-- Consecutive plain writes of the same bytes have one effect, including
    failure. The instruction origins remain distinct in the program. -/
theorem finalMemory.repeatStore (e f : MemoryEffect) (rest : List MemoryInst)
    (s : Regs) (m : MemoryState) (hk : e.kind = .store)
    (hs : ∃ n, e.place = .space n)
    (hf : f = { e with origin := f.origin }) :
    finalMemory (.access e :: .access f :: rest) s m =
      finalMemory (.access e :: rest) s m := by
  have same : f.cell s = e.cell s := by
    rw [MemoryEffect.spaceCell f s (by rw [hf]; exact hs), MemoryEffect.spaceCell e s hs, hf]
  rw [finalMemory.access, finalMemory.access]
  cases hc : e.cell s with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, hk]
    split
    · rw [finalMemory.access, same, hc, hf]
      clear hf
      simp_all [MemoryEffect.level, MemoryState.allows, MemoryState.store]
    · rfl

/-- Run through the actual terminator so dead temporaries are not observed. -/
def fixedExit (j : Jump) (code : List MemoryInst) (s : Regs) (m : MemoryState) :=
  j.close (runFixed code ⟨s, m⟩)

theorem fixedExit.nil (j : Jump) (s : Regs) (m : MemoryState) :
    fixedExit j [] s m = j.close (some ⟨s, m⟩) := rfl

theorem fixedExit.det (j : Jump) (i : Inst) (rest : List MemoryInst) (s : Regs) (m : MemoryState) :
    fixedExit j (.pure (.det i) :: rest) s m =
      if i.e.traps s.env then .undef else fixedExit j rest (s.set i.w i.dst (i.e.eval s.env)) m := by
  simp only [fixedExit, runFixed, MemoryInst.run, ChoiceInst.run, Inst.exec]
  split <;> rfl

theorem fixedExit.store (j : Jump) (e : MemoryEffect) (rest : List MemoryInst)
    (s : Regs) (m : MemoryState) (h : e.kind = .store) :
    fixedExit j (.access e :: rest) s m =
      match e.cell s with
      | none => .undef
      | some a =>
        if m.allows e.level e.place.view a e.size then
          fixedExit j rest s (m.store e.place.store a e.size e.big (s e.w e.reg))
        else .undef := by
  simp only [fixedExit, runFixed, MemoryInst.run, MemoryEffect.run, h]
  cases e.cell s with
  | none => rfl
  | some a =>
    simp only
    split <;> rfl

theorem fixedExit.load (j : Jump) (e : MemoryEffect) (rest : List MemoryInst)
    (s : Regs) (m : MemoryState) (h : e.kind = .load) :
    fixedExit j (.access e :: rest) s m =
      match e.cell s with
      | none => .undef
      | some a =>
        if m.allows e.level e.place.view a e.size then
          fixedExit j rest (s.set e.w e.reg (m.load e.place.store a e.size e.big e.w)) m
        else .undef := by
  simp only [fixedExit, runFixed, MemoryInst.run, MemoryEffect.run, h]
  cases e.cell s with
  | none => rfl
  | some a =>
    simp only
    split <;> rfl

/-- Shift counts can be legalized at a different width from their operands. -/
theorem fixedExit.shiftLiteral {w v : Nat} (fn : BitVec w → Nat → BitVec w) (x : Value w) (y : BitVec v) :
    shift fn x (.val y) =
      match x with
      | .poison => .poison
      | .val a => if y.toNat < w then .val (fn a y.toNat) else .poison := by
  cases x <;> rfl

/-- Compare the joint exit, including every returned register, memory and undefined behavior. -/
theorem MemoryProgram.refines_of_fixedExit {C : MemoryContract} {A B : List MemoryInst} {tag : String}
    {obs : List (Nat × Nat)}
    {ha : closedTerms ([(⟨A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨A, .ret tag obs⟩ : MemoryBlock)] = true}
    {kb : memoryBlocksOK [(⟨B, .ret tag obs⟩ : MemoryBlock)] = true}
    (fa : A.all MemoryInst.fixed = true) (fb : B.all MemoryInst.fixed = true)
    (eq : ∀ s m, fixedExit (.ret tag obs) A s m = fixedExit (.ret tag obs) B s m) :
    (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).Refines C ⟨[⟨B, .ret tag obs⟩], hb, kb⟩ := by
  let old : MemoryProgram := ⟨[⟨A, .ret tag obs⟩], ha, ka⟩
  let new : MemoryProgram := ⟨[⟨B, .ret tag obs⟩], hb, kb⟩
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := MemoryObsRefines C)
    (is := MemoryProgram.init) (it := MemoryProgram.init) (A := fun z => C.Entry z.2)
    { V := fun c c' => c = c' ∧ c.pc = 0, rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ }
    fun _ _ => ⟨rfl, rfl⟩
  rintro ⟨pc, w⟩ c' ⟨rfl, z⟩
  obtain rfl : pc = 0 := z
  have step : old.StepTo ⟨0, w⟩ ((Jump.ret tag obs).close (runFixed A w)) :=
    .inr ⟨_, _, rfl, (runFixed_spec fa w _).2 rfl, rfl⟩
  cases a : runFixed A w with
  | none =>
    rw [a] at step
    exact .inl ⟨_, ⟨0, .refl _⟩, step, rfl⟩
  | some x =>
    rw [a] at step
    have key : ∀ r, new.StepTo ⟨0, w⟩ r → r = (Jump.ret tag obs).close (some x) := by
      rintro r (⟨g, _⟩ | ⟨b, m, g, run, rfl⟩)
      · cases g
      cases g
      have same := eq w.regs w.mem
      unfold fixedExit at same
      rw [(runFixed_spec fb w m).1 run, ← same, a]
    refine .inr ⟨fun st => ?_, fun o st => ?_, fun t st => ?_⟩
    · cases key _ st
    · cases key _ st
      exact ⟨_, ⟨_, ⟨0, .refl _⟩, step, rfl⟩, MemoryObsRefines.refl _ _⟩
    · cases key _ st

/-- Equality includes both failure and all final bytes, for every initial
    register file and memory. No register is returned by either program. -/
theorem MemoryProgram.refines_of_finalMemory {C : MemoryContract} {A B : List MemoryInst} {tag : String}
    {ha : closedTerms ([(⟨A, .ret tag []⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, .ret tag []⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨A, .ret tag []⟩ : MemoryBlock)] = true}
    {kb : memoryBlocksOK [(⟨B, .ret tag []⟩ : MemoryBlock)] = true}
    (fa : A.all MemoryInst.fixed = true) (fb : B.all MemoryInst.fixed = true)
    (eq : ∀ s m, finalMemory A s m = finalMemory B s m) :
    (⟨[⟨A, .ret tag []⟩], ha, ka⟩ : MemoryProgram).Refines C ⟨[⟨B, .ret tag []⟩], hb, kb⟩ := by
  refine MemoryProgram.refines_of_fixedExit fa fb fun s m => ?_
  have h := eq s m
  unfold fixedExit
  unfold finalMemory at h
  cases a : runFixed A ⟨s, m⟩ <;> cases b : runFixed B ⟨s, m⟩ <;>
    simp [a, b] at h <;> simp [Jump.close, Jump.exec, h]

end GMIR
