import GMIR.MatchFlow

/-!
A changed list of integer instructions in a function with more than one block.

`GMIR/MatchFlow.lean` compares equal expressions. A legalizer replaces an operation by other ones, for example an addition
of 64 bits by two additions of 32 bits. Here the proof of a block is one local `Rule.Valid`, as in `GMIR/Simulation.lean`.
The theorem about the complete function is the one for blocks of `GMIR/MemoryFlow.lean`. So the PHIs of each edge and the
condition of each branch have the same checks as before.
-/

namespace GMIR
open RegionCore

/-- Instructions without a choice and without a floating-point site. -/
def pureSites (A : List Inst) : List FPInst := (A.map ChoiceInst.det).map .base

/-- No instruction changes the memory or reads it. -/
theorem FPMemorySim.pureSites {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D')
    (ok : (({} : MemRel).freeFP (GMIR.pureSites A) && (({} : MemRel).forgetFP (GMIR.pureSites A)).implies {}) = true) :
    FPMemorySim D {} ((GMIR.pureSites A).map .fp) ((GMIR.pureSites B).map .fp) D' {} := by
  intro env
  rw [compileMemory_fp, compileMemory_fp]
  exact (FPMemoryStep.sites (env := env) (F := []) (FPSim.base (ChoicesSim.det h)).forget ok).plain

/-- A changed region of one block, from its local certificate. -/
theorem FPMemorySim.region {D D' : Rel} {A B : List Inst} {ins outs : List (Nat × Nat × Nat)}
    (valid : (regionRule A B ins [] [] outs).Valid) (ok : regionOK D A B ins [] [] outs D' = true)
    (free : (({} : MemRel).freeFP (GMIR.pureSites A) && (({} : MemRel).forgetFP (GMIR.pureSites A)).implies {}) = true) :
    FPMemorySim D {} ((GMIR.pureSites A).map .fp) ((GMIR.pureSites B).map .fp) D' {} :=
  .pureSites (.region valid ok) free

/-- A region without a claim about its results. -/
theorem regionRule_unread (A B : List Inst) (ins : List (Nat × Nat × Nat)) : (regionRule A B ins [] [] []).Valid :=
  fun _ _ _ _ m => by cases m

/-- The blocks from the number `i`, with the relation at the end of each block. -/
inductive FlowBlocksSim (C : MemoryContract) (Γ : List Rel) : Nat → List FPMemoryBlock → List FPMemoryBlock → Prop where
  | nil (i : Nat) : FlowBlocksSim C Γ i [] []
  | cons {i : Nat} {A B : List FPMemoryInst} {ja jb : Jump} {D' : Rel} {os ns : List FPMemoryBlock}
      (insts : FPMemorySim (flowRel Γ i) {} A B D' {})
      (term : memoryTermOK C (flowRel Γ) (fun _ => {}) D' {} ja jb = true) (rest : FlowBlocksSim C Γ (i+1) os ns) :
      FlowBlocksSim C Γ i (⟨A, ja⟩ :: os) (⟨B, jb⟩ :: ns)

theorem FlowBlocksSim.at {C : MemoryContract} {Γ : List Rel} {i : Nat} {os ns : List FPMemoryBlock}
    (h : FlowBlocksSim C Γ i os ns) (env : FPEnv) :
    MemoryBlocksSim C (flowRel Γ) (fun _ => {}) i (os.map fun b => ⟨compileMemory env b.insts, b.term⟩)
      (ns.map fun b => ⟨compileMemory env b.insts, b.term⟩) := by
  induction h with
  | nil i => exact .nil i
  | cons insts term _ ih => exact .cons (.mk (insts env) term) ih

/-- **The claim of a generated file** for changed regions. Each block needs the relation of `Γ` at its start, and each edge
to the block must give this relation. -/
theorem FPMemoryProgram.refines_of_regions {C : MemoryContract} (Γ : List Rel) {old new : FPMemoryProgram}
    (entry : (flowRel Γ 0).entryOK = true) (blocks : FlowBlocksSim C Γ 0 old.blocks new.blocks) : old.Refines C new :=
  fun env => MemoryProgram.refines_of_blocks (flowRel Γ) (fun _ => {}) (by rw [entry]; rfl) (blocks.at env)

end GMIR
