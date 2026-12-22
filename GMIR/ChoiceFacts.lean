import GMIR.Choice
import GMIR.Facts

/-!
Facts in programs with choice sites (27A16, 27C17).

A fact is about one register. A choice site writes one register, so each other fact stays. The site gives no
equation for its result: two sites with the same operand can give different values, and a fact about the result of one
`G_FREEZE` says nothing about the result of another one. But the result is one register. All its readers, in each
block, read the same value, and the facts about this register hold for all of them.

The structure is that of `Facts.lean`:

* `ChoiceFlow`  the facts after a list of instructions and sites
* `ChoicesSimOn`  a step with its facts. `ChoicesSimOn.det` takes a step of `Facts.lean` without a change, so a
  changed region with premises needs no second rule.
* `ChoiceProgram.refines_of_factBlocks`  the function result

The facts are about the old side only. The old execution is the one that the simulation chooses, and its facts hold
in each execution.
-/

namespace GMIR
open RegionCore

/-- A fact holds after a site that does not write its registers, for each choice. -/
theorem Inst.On.site {f : Inst} {i : ChoiceInst} {s t : Regs} {n : Nat} (h : f.On s) (run : i.run s n = some t)
    (c : f.clear [i.def] = true) : f.On t :=
  h.keep c fun _ _ other => ChoiceInst.run_keep run fun e => other (List.mem_singleton.2 e)

/-- In each execution of `A` from a state with the facts `fs`, the facts `gs` hold at the end. -/
def ChoiceFlow (fs : List Inst) (A : List ChoiceInst) (gs : List Inst) : Prop :=
  ∀ s m, FactsOn s fs → Runs A s (some m) → FactsOn m gs

/-- `ks` names the facts that stay. No instruction or site writes one of their registers. -/
theorem ChoiceFlow.kept {fs gs : List Inst} {A : List ChoiceInst} (ks : List Nat)
    (ok : (pickFacts fs ks).all (fun f => f.clear (A.map ChoiceInst.def)) = true)
    (facts : pickFacts fs ks = gs) : ChoiceFlow fs A gs := by
  subst facts
  intro s m hf run f mf
  exact (hf.pick ks f mf).keep (List.all_eq_true.1 ok f mf) fun _ _ no => run.keep no

theorem FactFlow.det {fs gs : List Inst} {A : List Inst} (h : FactFlow fs A none [] gs) :
    ChoiceFlow fs (A.map ChoiceInst.det) gs :=
  fun s m hf run => h s m hf (runs_det_iff.1 run) fun _ x => by cases x

/-- `ChoicesSim` for the old states that satisfy the facts. -/
def ChoicesSimUnder (fs : List Inst) (D : Rel) (A B : List ChoiceInst) (D' : Rel) : Prop :=
  ∀ so sn, FactsOn so fs → D.Holds so sn → ∀ rn, Runs B sn rn →
    Runs A so none ∨ ∃ to tn, Runs A so (some to) ∧ rn = some tn ∧ D'.Holds to tn

/-- A step from the facts `fs` to the facts `gs`. -/
def ChoicesSimOn (fs : List Inst) (D : Rel) (A B : List ChoiceInst) (D' : Rel) (gs : List Inst) : Prop :=
  ChoicesSimUnder fs D A B D' ∧ ChoiceFlow fs A gs

/-- A step with a site. It uses no fact, and `flow` says which facts stay. -/
theorem ChoicesSimOn.step {fs gs : List Inst} {D D' : Rel} {A B : List ChoiceInst} (sim : ChoicesSim D A B D')
    (flow : ChoiceFlow fs A gs) : ChoicesSimOn fs D A B D' gs :=
  ⟨fun so sn _ => sim so sn, flow⟩

/-- A step without a site, for example a changed region with premises. -/
theorem ChoicesSimOn.det {fs gs : List Inst} {D D' : Rel} {A B : List Inst} (h : InstsSimOn fs D A B D' gs) :
    ChoicesSimOn fs D (A.map ChoiceInst.det) (B.map ChoiceInst.det) D' gs := by
  refine ⟨fun so sn hf hd rn run => ?_, h.2.det⟩
  have eb := runs_det_iff.mp run
  cases ea : execInsts A so with
  | none => exact .inl (runs_det_iff.mpr ea)
  | some to =>
    obtain ⟨tn, en, ht⟩ := h.1 so sn hf hd to ea
    exact .inr ⟨to, tn, runs_det_iff.mpr ea, eb.symm.trans en, ht⟩

theorem ChoicesSimOn.nil (fs : List Inst) (D : Rel) : ChoicesSimOn fs D [] [] D fs :=
  .step (ChoicesSim.nil D) fun s m h run => by cases run; exact h

theorem ChoicesSimOn.append {fs gs hs : List Inst} {D D₁ D₂ : Rel} {A B A' B' : List ChoiceInst}
    (h : ChoicesSimOn fs D A B D₁ gs) (k : ChoicesSimOn gs D₁ A' B' D₂ hs) :
    ChoicesSimOn fs D (A ++ A') (B ++ B') D₂ hs := by
  constructor
  · intro so sn hf hd rn run
    rcases run.append_split with ⟨b, _⟩ | ⟨mn, b, b'⟩
    · rcases h.1 so sn hf hd none b with u | ⟨_, _, _, e, _⟩
      · exact .inl (u.append_none A')
      · cases e
    · rcases h.1 so sn hf hd (some mn) b with u | ⟨mo, tn, a, e, hm⟩
      · exact .inl (u.append_none A')
      · have e := Option.some.inj e
        rw [← e] at hm
        rcases k.1 mo mn (h.2 so mo hf a) hm rn b' with u | ⟨to, tn', a', e', ht⟩
        · exact .inl (a.append u)
        · exact .inr ⟨to, tn', a.append a', e', ht⟩
  · intro s m hf run
    rcases run.append_split with ⟨_, e⟩ | ⟨u, a, a'⟩
    · cases e
    · exact k.2 u m (h.2 s u hf a) a'

/-- The next states have the relation of their block, and the old one has the facts of its block. -/
def FactAnswer (Φ : Nat → List Inst) (Γ : Nat → Rel) : Step Config Obs → Step Config Obs → Prop :=
  StepAnswer fun c c' => c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs ∧ FactsOn c.regs (Φ c.pc)

/-- `ChoiceBlockSim` for the old states that satisfy the facts at the start of the block. -/
def ChoiceBlockSimOn (Φ : Nat → List Inst) (Γ : Nat → Rel) (fs : List Inst) (D : Rel) (bo bn : ChoiceBlock) : Prop :=
  ∀ so sn, FactsOn so fs → D.Holds so sn → ∀ m, Runs bn.insts sn m →
    Runs bo.insts so none ∨ ∃ to tn, Runs bo.insts so (some to) ∧ m = some tn ∧
      FactAnswer Φ Γ (bo.term.exec to) (bn.term.exec tn)

theorem ChoiceBlockSimOn.mk {Φ : Nat → List Inst} {Γ : Nat → Rel} {fs gs : List Inst} {D D' : Rel}
    {io inw : List ChoiceInst} {xo xn : Jump} (insts : ChoicesSimOn fs D io inw D' gs) (jump : xo.Carries Φ gs)
    (term : termOK Γ D' xo xn = true) : ChoiceBlockSimOn Φ Γ fs D ⟨io, xo⟩ ⟨inw, xn⟩ := by
  intro so sn hf h m run
  rcases insts.1 so sn hf h m run with u | ⟨to, tn, a, e, ht⟩
  · exact .inl u
  · refine .inr ⟨to, tn, a, e, ?_⟩
    have facts : FactsOn to gs := insts.2 so to hf a
    have t := term_sound ht term
    show FactAnswer Φ Γ (xo.exec to) (xn.exec tn)
    unfold FactAnswer StepAnswer
    cases r : xo.exec to with
    | undef => trivial
    | done o => rw [r] at t; exact t
    | next c =>
      rw [r] at t
      obtain ⟨c', x, y, z⟩ := t
      exact ⟨c', x, y, z, jump.next facts r⟩

/-- Block `i` of the old program faces block `i` of the new one, with the facts at its start. -/
inductive ChoiceFactBlocks (Φ : Nat → List Inst) (Γ : Nat → Rel) : Nat → List ChoiceBlock → List ChoiceBlock → Prop where
  | nil (i : Nat) : ChoiceFactBlocks Φ Γ i [] []
  | cons {i : Nat} {bo bn : ChoiceBlock} {os ns : List ChoiceBlock} :
    ChoiceBlockSimOn Φ Γ (Φ i) (Γ i) bo bn → ChoiceFactBlocks Φ Γ (i+1) os ns →
      ChoiceFactBlocks Φ Γ i (bo :: os) (bn :: ns)

theorem ChoiceFactBlocks.get {Φ : Nat → List Inst} {Γ : Nat → Rel} {i : Nat} {os ns : List ChoiceBlock}
    (h : ChoiceFactBlocks Φ Γ i os ns) :
    ∀ k bo, os[k]? = some bo → ∃ bn, ns[k]? = some bn ∧ ChoiceBlockSimOn Φ Γ (Φ (i+k)) (Γ (i+k)) bo bn := by
  induction h with
  | nil => intro k bo e; simp at e
  | @cons j _ _ _ _ b _ ih =>
    intro k bo e
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      exact ⟨_, rfl, b⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at e
      obtain ⟨bn, g, s⟩ := ih k bo e
      refine ⟨bn, by simpa using g, ?_⟩
      have : j + 1 + k = j + (k + 1) := by omega
      rw [this] at s
      exact s

/-- The function theorem with facts and choices. The entry block has no fact, so the inputs stay unrestricted. -/
theorem ChoiceProgram.refines_of_factBlocks {old new : ChoiceProgram} (Φ : Nat → List Inst) (Γ : Nat → Rel)
    (start : Φ 0 = []) (entry : (Γ 0).entryOK = true)
    (blocks : ChoiceFactBlocks Φ Γ 0 old.blocks new.blocks) : old.Refines new := by
  refine ChoiceProgram.refines_of_steps
    (fun c c' => c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs ∧ FactsOn c.regs (Φ c.pc))
    (fun z => ⟨rfl, Rel.holds_entry entry z, ?_⟩) ?_
  · show FactsOn z (Φ 0)
    rw [start]
    exact .nil _
  rintro c c' ⟨pc, h, hf⟩ u r' st
  cases eo : old.blocks[c.pc]? with
  | none => exact absurd (show old.StepTo c .undef from Or.inl ⟨eo, rfl⟩) u
  | some bo =>
    obtain ⟨bn, en, sim⟩ := blocks.get c.pc bo eo
    rw [Nat.zero_add] at sim
    rw [← pc] at en
    rcases st with ⟨g, _⟩ | ⟨b', m, g, run, z⟩
    · rw [en] at g; cases g
    · have same : bn = b' := Option.some.inj (en.symm.trans g)
      rw [← same] at run z
      rcases sim c.regs c'.regs hf h m run with u' | ⟨to, tn, ro, e, a⟩
      · exact absurd (show old.StepTo c .undef from Or.inr ⟨bo, none, eo, u', rfl⟩) u
      · refine ⟨bo.term.exec to, Or.inr ⟨bo, some to, eo, ro, rfl⟩, ?_⟩
        rw [z, e]
        exact a

end GMIR
