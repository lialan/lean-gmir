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

/-- Equality includes both failure and all final bytes, for every initial
    register file and memory. No register is returned by either program. -/
theorem MemoryProgram.refines_of_finalMemory {C : MemoryContract} {A B : List MemoryInst} {tag : String}
    {ha : closedTerms ([(⟨A, .ret tag []⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, .ret tag []⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : ([(⟨A, .ret tag []⟩ : MemoryBlock)].all fun b => b.insts.all MemoryInst.ok) = true}
    {kb : ([(⟨B, .ret tag []⟩ : MemoryBlock)].all fun b => b.insts.all MemoryInst.ok) = true}
    (fa : A.all MemoryInst.fixed = true) (fb : B.all MemoryInst.fixed = true)
    (eq : ∀ s m, finalMemory A s m = finalMemory B s m) :
    (⟨[⟨A, .ret tag []⟩], ha, ka⟩ : MemoryProgram).Refines C ⟨[⟨B, .ret tag []⟩], hb, kb⟩ := by
  let old : MemoryProgram := ⟨[⟨A, .ret tag []⟩], ha, ka⟩
  let new : MemoryProgram := ⟨[⟨B, .ret tag []⟩], hb, kb⟩
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := MemoryObsRefines C)
    (is := MemoryProgram.init) (it := MemoryProgram.init) (A := fun z => C.Entry z.2)
    { V := fun c c' => c = c' ∧ c.pc = 0, rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ }
    fun _ _ => ⟨rfl, rfl⟩
  rintro ⟨pc, w⟩ c' ⟨rfl, z⟩
  obtain rfl : pc = 0 := z
  have step : old.StepTo ⟨0, w⟩ ((Jump.ret tag []).close (runFixed A w)) :=
    .inr ⟨_, _, rfl, (runFixed_spec fa w _).2 rfl, rfl⟩
  cases a : runFixed A w with
  | none =>
    rw [a] at step
    exact .inl ⟨_, ⟨0, .refl _⟩, step, rfl⟩
  | some x =>
    rw [a] at step
    have key : ∀ r, new.StepTo ⟨0, w⟩ r → r = .done ⟨⟨tag, []⟩, x.mem⟩ := by
      rintro r (⟨g, _⟩ | ⟨b, m, g, run, rfl⟩)
      · cases g
      cases g
      have h := eq w.regs w.mem
      unfold finalMemory at h
      rw [a, ← (runFixed_spec fb w m).1 run] at h
      cases m with
      | none => contradiction
      | some y =>
        have e : x.mem = y.mem := Option.some.inj h
        rw [e]
        rfl
    refine .inr ⟨fun st => ?_, fun o st => ?_, fun t st => ?_⟩
    · cases key _ st
    · cases key _ st
      exact ⟨_, ⟨_, ⟨0, .refl _⟩, step, rfl⟩, MemoryObsRefines.refl _ _⟩
    · cases key _ st

end GMIR
