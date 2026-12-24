import GMIR.ChoiceFacts
import GMIR.FPProgram

/-!
Facts of branches and definitions in programs with a floating-point site (Phase 2.9, 29C07).

A fact is an equation about the old side, as in `Facts.lean` and `ChoiceFacts.lean`. It is no fact about the result of a
floating-point operation: `OldFact` has those, and they hold in one block only. A site writes one register, so each fact about
another register stays.

* `FPSimOn`  a step with both kinds of facts. `FPSimOn.base` takes a step of `ChoiceFacts.lean`, and `FPSimOn.step` a step with a site.
* `FPProgram.refines_of_factBlocks`  the function result, for each `FPEnv`
-/

namespace GMIR
open RegionCore

/-- In each execution of `A` from a state with the facts `fs`, the facts `gs` hold at the end. -/
def FPFlow (fs : List Inst) (A : List FPInst) (gs : List Inst) : Prop := ∀ env, ChoiceFlow fs (compileAll env A) gs

/-- `ks` names the facts that stay. No instruction writes one of their registers. -/
theorem FPFlow.kept {fs gs : List Inst} {A : List FPInst} (ks : List Nat)
    (ok : (pickFacts fs ks).all (fun f => f.clear (A.map FPInst.def)) = true) (facts : pickFacts fs ks = gs) : FPFlow fs A gs := by
  intro env
  refine .kept ks ?_ facts
  have e : (compileAll env A).map ChoiceInst.def = A.map FPInst.def := by
    rw [compileAll, List.map_map]
    exact List.map_congr_left fun i _ => compile_def env i
  rw [e]
  exact ok

/-- `FPSim` for the old states that satisfy the facts `fs`, and the facts `gs` after the step. -/
def FPSimOn (fs : List Inst) (D : Rel) (F : List OldFact) (A B : List FPInst) (D' : Rel) (F' : List OldFact) (gs : List Inst) : Prop :=
  (∀ env so sn, FactsOn so fs → D.Holds so sn → FactsHold env F so → ∀ rn, Runs (compileAll env B) sn rn →
    Runs (compileAll env A) so none ∨
      ∃ to tn, Runs (compileAll env A) so (some to) ∧ rn = some tn ∧ D'.Holds to tn ∧ FactsHold env F' to) ∧ FPFlow fs A gs

/-- A step with a site. It uses no fact, and `flow` says which facts stay. -/
theorem FPSimOn.step {fs gs : List Inst} {D D' : Rel} {F F' : List OldFact} {A B : List FPInst} (sim : FPSim D F A B D' F')
    (flow : FPFlow fs A gs) : FPSimOn fs D F A B D' F' gs :=
  ⟨fun env so sn _ => sim env so sn, flow⟩

/-- A step without a floating-point site, for example a changed region with premises. -/
theorem FPSimOn.base {fs gs : List Inst} {D D' : Rel} {F : List OldFact} {A B : List ChoiceInst} (h : ChoicesSimOn fs D A B D' gs) :
    FPSimOn fs D F (A.map .base) (B.map .base) D' (keepFacts (A.map .base) F) gs := by
  refine ⟨fun env so sn hs hd hf rn run => ?_, fun env => by rw [compileAll_base]; exact h.2⟩
  rw [compileAll_base] at run
  have keep := fun t => hf.keep (A := A.map .base) (t := t)
  rw [compileAll_base] at keep ⊢
  rcases h.1 so sn hs hd rn run with u | ⟨to, tn, a, e, ht⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht, keep to a⟩

theorem FPSimOn.nil (fs : List Inst) (D : Rel) (F : List OldFact) : FPSimOn fs D F [] [] D F fs :=
  .step (FPSim.nil D F) fun _ s m h run => by cases run; exact h

/-- The later steps need no fact about a result. -/
theorem FPSimOn.forget {fs gs : List Inst} {D D' : Rel} {F F' : List OldFact} {A B : List FPInst} (h : FPSimOn fs D F A B D' F' gs) :
    FPSimOn fs D F A B D' [] gs := by
  refine ⟨fun env so sn hs hd hf rn run => ?_, h.2⟩
  rcases h.1 env so sn hs hd hf rn run with u | ⟨to, tn, a, e, ht, _⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht, fun _ m => by cases m⟩

theorem FPSimOn.append {fs gs hs : List Inst} {D D₁ D₂ : Rel} {F F₁ F₂ : List OldFact} {A B A' B' : List FPInst}
    (h : FPSimOn fs D F A B D₁ F₁ gs) (k : FPSimOn gs D₁ F₁ A' B' D₂ F₂ hs) : FPSimOn fs D F (A ++ A') (B ++ B') D₂ F₂ hs := by
  constructor
  · intro env so sn hs hd hf rn run
    simp only [compileAll, List.map_append] at run ⊢
    rcases run.append_split with ⟨b, _⟩ | ⟨mn, b, b'⟩
    · rcases h.1 env so sn hs hd hf none b with u | ⟨_, _, _, e, _⟩
      · exact .inl (u.append_none _)
      · cases e
    · rcases h.1 env so sn hs hd hf (some mn) b with u | ⟨mo, tn, a, e, hm, fm⟩
      · exact .inl (u.append_none _)
      · cases e
        rcases k.1 env mo mn (h.2 env so mo hs a) hm fm rn b' with u | ⟨to, tn', a', e', ht⟩
        · exact .inl (a.append u)
        · exact .inr ⟨to, tn', a.append a', e', ht⟩
  · intro env s m hs run
    simp only [compileAll, List.map_append] at run
    rcases run.append_split with ⟨_, e⟩ | ⟨u, a, a'⟩
    · cases e
    · exact k.2 env u m (h.2 env s u hs a) a'

/-! ## Functions -/

def FPBlockSimOn (Φ : Nat → List Inst) (Γ : Nat → Rel) (fs : List Inst) (D : Rel) (o n : FPBlock) : Prop :=
  ∀ env, ChoiceBlockSimOn Φ Γ fs D (o.at env) (n.at env)

theorem FPBlockSimOn.mk {Φ : Nat → List Inst} {Γ : Nat → Rel} {fs gs : List Inst} {D D' : Rel} {F : List OldFact}
    {io inw : List FPInst} {xo xn : Jump} (insts : FPSimOn fs D [] io inw D' F gs) (jump : xo.Carries Φ gs)
    (term : termOK Γ D' xo xn = true) : FPBlockSimOn Φ Γ fs D ⟨io, xo⟩ ⟨inw, xn⟩ := by
  intro env
  refine .mk ⟨fun so sn hs hd rn run => ?_, insts.2 env⟩ jump term
  rcases insts.1 env so sn hs hd (fun _ m => by cases m) rn run with u | ⟨to, tn, a, e, ht, _⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht⟩

inductive FPFactBlocks (Φ : Nat → List Inst) (Γ : Nat → Rel) : Nat → List FPBlock → List FPBlock → Prop where
  | nil (i : Nat) : FPFactBlocks Φ Γ i [] []
  | cons {i : Nat} {o n : FPBlock} {os ns : List FPBlock} :
    FPBlockSimOn Φ Γ (Φ i) (Γ i) o n → FPFactBlocks Φ Γ (i+1) os ns → FPFactBlocks Φ Γ i (o :: os) (n :: ns)

theorem FPFactBlocks.at {Φ : Nat → List Inst} {Γ : Nat → Rel} (env : FPEnv) {i : Nat} {os ns : List FPBlock}
    (h : FPFactBlocks Φ Γ i os ns) : ChoiceFactBlocks Φ Γ i (os.map (FPBlock.at env)) (ns.map (FPBlock.at env)) := by
  induction h with
  | nil i => exact .nil i
  | cons block _ ih => exact .cons (block env) ih

/-- The function theorem with facts. The entry block has no fact, so the inputs stay unrestricted. -/
theorem FPProgram.refines_of_factBlocks {old new : FPProgram} (Φ : Nat → List Inst) (Γ : Nat → Rel) (start : Φ 0 = [])
    (entry : (Γ 0).entryOK = true) (blocks : FPFactBlocks Φ Γ 0 old.blocks new.blocks) : old.Refines new :=
  fun env => ChoiceProgram.refines_of_factBlocks Φ Γ start entry (blocks.at env)

end GMIR
