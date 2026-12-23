import GMIR.MemoryFlow

/-!
Changed calculations under facts, in a program with memory (Phase 2.8, B3).

`Facts.lean` has the statement of a changed region that is right only in its place: the equations of instructions that ran
before, and the conditions of the branches on the path, are premises. This file uses the same statement in a program with
memory. `MemRel.defs` has the equations. An instruction adds its own (`MemRel.after`), a branch adds the value of its
condition on each edge (`MemRel.taken`), and `MemRel.crosses` keeps an equation at a join only if each edge gives it.

A loaded value has no equation, because the memory gives it. An extending load is a load of the narrow bytes and an
ordinary extension (`MemoryEffect.expand`). So the equation of the extension carries the range of the loaded value into the
local statement, and it holds for an execution whose access is defined.
-/

namespace GMIR

/-- The equations of the relation are facts about the old registers. -/
theorem MemRel.Holds.factsOn {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {fs : List Inst}
    (sub : ∀ f ∈ fs, f ∈ J.defs) : FactsOn s fs := fun f m => h.defs f (sub f m)

/-- **A changed calculation that is right under the facts `fs`.** `h` is the statement about the next new instructions `B`,
    whose old side is in the equations. `InstsSimUnder.context` gives it from a local certificate. -/
theorem MemorySim.contextual {D D₁ D' : Rel} {J J' : MemRel} {fs B : List Inst} (outs : List (Nat × Nat × Nat))
    (h : InstsSimUnder fs D [] B D₁)
    (ok : (fs.all (fun f => decide (f ∈ J.defs)) && outs.all (fun o => D₁.related o.1 o.2.1 o.2.2) &&
      frameOK D [] (B.map Inst.def) outs [] (litsOf B) D' && J.implies J') = true) :
    MemorySim D J [] ((B.map ChoiceInst.det).map .pure) D' J' := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨given, rel⟩, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  obtain ⟨m, rb, rfl⟩ := memoryRuns_pure.1 run
  obtain ⟨tn, en, hn⟩ := h so sn (hj.factsOn given) hd so rfl
  have em : m = some tn := (runs_det_iff.1 rb).symm.trans en
  subst em
  refine .inr ⟨⟨so, mo⟩, ⟨tn, mn⟩, .nil _, rfl, ?_, hj.weaken im⟩
  have e := execInsts_pure en
  refine hd.frame fo (fun _ _ _ => rfl) (e ▸ pureExec_keep B sn) ?_ (by simp) (e ▸ pureExec_lits B sn)
  intro w a b m
  exact hn.related (rel _ m)

end GMIR
