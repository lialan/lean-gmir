import GMIR.Choice
import GMIR.Rename

/-!
Block order and register numbers of programs with choices.

`Relabel.lean` and `Rename.lean` carry a composed proof to the block order and
the register numbers of the claim. This file does the same for a
`ChoiceProgram`, with the same tables and the same kernel tests of the tables.
The renamed program takes the same choice numbers as the first one.
-/

namespace GMIR
open RegionCore

/-! ## Block order -/

/-- A block that only returns. It fills a position that names no block. -/
def ChoiceBlock.stop : ChoiceBlock := ⟨[], .ret "" []⟩

def ChoiceBlock.retarget (f : Nat → Nat) (b : ChoiceBlock) : ChoiceBlock := ⟨b.insts, b.term.retarget f⟩

/-- The two lists are inverse on the blocks of `p`, and the entry block stays first. -/
def ChoiceProgram.relabelOK (p : ChoiceProgram) (order inv : List Nat) : Bool :=
  inv.getD 0 0 == 0 && (List.range p.blocks.length).all fun i => order[inv.getD i 0]? == some i

theorem ChoiceProgram.relabelOK_at {p : ChoiceProgram} {order inv : List Nat}
    (ok : p.relabelOK order inv = true) {i : Nat} (lt : i < p.blocks.length) :
    order[inv.getD i 0]? = some i := by
  simpa using List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 i (List.mem_range.mpr lt)

def relabelChoices (bs : List ChoiceBlock) (order inv : List Nat) : List ChoiceBlock :=
  order.map fun i => ((bs[i]?).getD ChoiceBlock.stop).retarget (fun t => inv.getD t 0)

theorem ChoiceProgram.entry_lt (p : ChoiceProgram) : 0 < p.blocks.length := by
  have ok := p.closed
  simp only [closedTerms, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at ok
  exact ok.1

theorem ChoiceProgram.target_lt (p : ChoiceProgram) {b : ChoiceBlock} (hb : b ∈ p.blocks) {t : Nat}
    (ht : t ∈ b.term.targets) : t < p.blocks.length := by
  have ok := p.closed
  simp only [closedTerms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    List.mem_map] at ok
  exact ok.2 _ ⟨b, hb, rfl⟩ t ht

theorem ChoiceProgram.relabel_closed {p : ChoiceProgram} {order inv : List Nat}
    (ok : p.relabelOK order inv = true) :
    closedTerms ((relabelChoices p.blocks order inv).map ChoiceBlock.term) = true := by
  have inside : ∀ i, i < p.blocks.length → inv.getD i 0 < order.length := fun i lt =>
    (List.getElem?_eq_some_iff.mp (ChoiceProgram.relabelOK_at ok lt)).1
  simp only [closedTerms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, relabelChoices,
    List.length_map, List.map_map, List.mem_map]
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (inside 0 p.entry_lt), ?_⟩
  rintro _ ⟨i, _, rfl⟩ t ht
  simp only [Function.comp, ChoiceBlock.retarget, Jump.retarget_targets, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  cases hb : p.blocks[i]? with
  | none => rw [hb] at hu; cases hu
  | some b =>
    rw [hb] at hu
    exact inside u (p.target_lt (List.mem_of_getElem? hb) hu)

/-- `order[j]` is the index in `p` of the block at position `j` of the result.
    `inv[i]` is the position in the result of block `i` of `p`. -/
def ChoiceProgram.relabel (p : ChoiceProgram) (order inv : List Nat)
    (ok : p.relabelOK order inv = true := by decide +kernel) : ChoiceProgram :=
  ⟨relabelChoices p.blocks order inv, ChoiceProgram.relabel_closed ok⟩

theorem ChoiceProgram.relabel_refines {p : ChoiceProgram} {order inv : List Nat}
    (ok : p.relabelOK order inv = true) : p.Refines (p.relabel order inv ok) := by
  refine ChoiceProgram.refines_of_steps (fun c d => d = c.move inv) ?_ ?_
  · intro z
    have e := ((Bool.and_eq_true _ _).mp ok).1
    simp [Config.move, Program.init] at e ⊢
    exact e.symm
  · rintro c _ rfl u r' st
    cases hb : p.blocks[c.pc]? with
    | none => exact absurd (show p.StepTo c .undef from Or.inl ⟨hb, rfl⟩) u
    | some b =>
      have lt : c.pc < p.blocks.length := (List.getElem?_eq_some_iff.mp hb).1
      have here : (p.relabel order inv ok).blocks[inv.getD c.pc 0]? =
          some (b.retarget (fun t => inv.getD t 0)) := by
        show (order.map _)[inv.getD c.pc 0]? = _
        rw [List.getElem?_map, ChoiceProgram.relabelOK_at ok lt]
        simp [hb]
      rcases st with ⟨g, _⟩ | ⟨b', m, g, run, z⟩
      · have g : (p.relabel order inv ok).blocks[inv.getD c.pc 0]? = none := g
        rw [here] at g; cases g
      · have g : (p.relabel order inv ok).blocks[inv.getD c.pc 0]? = some b' := g
        rw [here] at g
        cases Option.some.inj g
        refine ⟨Jump.after b.term m, Or.inr ⟨b, m, hb, run, rfl⟩, ?_⟩
        subst z
        cases m with
        | none => trivial
        | some s =>
          show StepAnswer _ (b.term.exec s) ((b.term.retarget _).exec s)
          rw [Jump.retarget_exec]
          cases b.term.exec s with
          | undef => trivial
          | done o => exact ⟨o, rfl, ObsRefines.refl o⟩
          | next d => exact ⟨_, rfl, rfl⟩

/-- The claim does not depend on the block order of the new side. -/
theorem ChoiceProgram.Refines.relabel {old new : ChoiceProgram} {order inv : List Nat}
    (h : old.Refines new) (ok : new.relabelOK order inv = true) :
    old.Refines (new.relabel order inv ok) :=
  h.trans (ChoiceProgram.relabel_refines ok)

/-! ## Register numbers -/

def ChoiceInst.rename (f : Nat → Nat) : ChoiceInst → ChoiceInst
  | .det i => .det (i.rename f)
  | .pick w d => .pick w (f d)
  | .freeze w d s => .freeze w (f d) (f s)
  | .anyext v w d s => .anyext v w (f d) (f s)
  | .use w d s g => .use w (f d) (f s) (f g)
  | .call k v w c run d s => .call k v w c run (f d) (f s)
  | .call₂ k v w c run d a b => .call₂ k v w c run (f d) (f a) (f b)
  | .call₃ k v w c run d a b e => .call₃ k v w c run (f d) (f a) (f b) (f e)

def ChoiceBlock.rename (f : Nat → Nat) (b : ChoiceBlock) : ChoiceBlock :=
  ⟨b.insts.map (ChoiceInst.rename f), b.term.rename f⟩

theorem ChoiceProgram.rename_closed (p : ChoiceProgram) (f : Nat → Nat) :
    closedTerms ((p.blocks.map (ChoiceBlock.rename f)).map ChoiceBlock.term) = true := by
  have ok := p.closed
  simp only [closedTerms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    List.mem_map] at ok ⊢
  refine ⟨ok.1, ?_⟩
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ t ht
  exact ok.2 _ ⟨b, hb, rfl⟩ t (by simpa only [ChoiceBlock.rename, Jump.rename_targets] using ht)

/-- The program with each register `r` replaced by `f r`. -/
def ChoiceProgram.rename (p : ChoiceProgram) (f : Nat → Nat) : ChoiceProgram :=
  ⟨p.blocks.map (ChoiceBlock.rename f), p.rename_closed f⟩

section
variable {f : Nat → Nat} (inj : ∀ i j, f i = f j → i = j)
include inj

theorem ChoiceInst.run_rename (i : ChoiceInst) (t : Regs) (n : Nat) :
    ((i.rename f).run t n).map (Regs.pull f) = i.run (t.pull f) n := by
  cases i with
  | det i =>
    have h := execInsts_rename inj [i] t
    simp only [List.map_cons, List.map_nil, execInsts] at h
    show ((i.rename f).exec t).map (Regs.pull f) = i.exec (t.pull f)
    cases a : (i.rename f).exec t <;> cases b : i.exec (t.pull f) <;> rw [a, b] at h <;> exact h
  | pick w d => simp only [ChoiceInst.rename, ChoiceInst.run, Option.map_some, Regs.pull_set inj]
  | freeze w d s =>
    simp only [ChoiceInst.rename, ChoiceInst.run, Option.map_some, Regs.pull_set inj]; rfl
  | anyext v w d s =>
    simp only [ChoiceInst.rename, ChoiceInst.run, Option.map_some, Regs.pull_set inj]; rfl
  | use w d s g =>
    simp only [ChoiceInst.rename, ChoiceInst.run, Option.map_some, Regs.pull_set inj]; rfl
  | call | call₂ | call₃ =>
    simp only [ChoiceInst.rename, ChoiceInst.run, Option.map_some, Regs.pull_set inj]; rfl

theorem Runs.of_rename : ∀ {A : List ChoiceInst} {t : Regs} {r : Option Regs},
    Runs (A.map (ChoiceInst.rename f)) t r → Runs A (t.pull f) (r.map (Regs.pull f))
  | [], _, _, h => by cases h; exact .nil _
  | i :: A, t, r, h => by
    have h : Runs (i.rename f :: A.map (ChoiceInst.rename f)) t r := h
    cases h with
    | @trap _ _ _ n e =>
      have g := i.run_rename inj t n
      rw [e] at g
      exact .trap g.symm
    | @cons _ _ _ u n _ e rest =>
      have g := i.run_rename inj t n
      rw [e] at g
      exact .cons g.symm (Runs.of_rename rest)

/-- The renamed program on `z` refines the first program on the state that `z` gives it. -/
theorem ChoiceProgram.rename_refines (keep : ∀ i, place (f i) = place i) (p : ChoiceProgram) :
    BehaviorRefines p.machine (p.rename f).machine
      (fun z : Regs => Program.init (z.pull f)) Program.init (fun _ => True) ObsRefines := by
  refine ChoiceProgram.refines_of_steps (V := fun c c' => c = ⟨c'.pc, c'.regs.pull f⟩)
    (fun _ => rfl) ?_
  rintro _ c rfl u r' st
  have get : (p.rename f).blocks[c.pc]? = (p.blocks[c.pc]?).map (ChoiceBlock.rename f) :=
    List.getElem?_map
  cases hb : p.blocks[c.pc]? with
  | none => exact absurd (Or.inl ⟨hb, rfl⟩) u
  | some b =>
    rw [hb] at get
    rcases st with ⟨g, _⟩ | ⟨b', m, g, run, z⟩
    · rw [get] at g; cases g
    · rw [get] at g
      cases Option.some.inj g
      refine ⟨Jump.after b.term (m.map (Regs.pull f)), Or.inr ⟨b, _, hb, run.of_rename inj, rfl⟩, ?_⟩
      subst z
      cases m with
      | none => trivial
      | some s =>
        have h := Block.rename_exec inj keep ⟨[], b.term⟩ s
        show StepAnswer _ (b.term.exec (s.pull f)) ((b.term.rename f).exec s)
        have ea : (⟨[], b.term⟩ : Block).exec (s.pull f) = b.term.exec (s.pull f) := rfl
        have eb : (Block.rename f ⟨[], b.term⟩).exec s = (b.term.rename f).exec s := rfl
        rw [ea, eb] at h
        cases e : b.term.exec (s.pull f) <;> rw [e] at h <;> exact h

end

/-! ## Reads of unwritten registers -/

/-- The operands of one instruction are equal in both executions. -/
def ChoiceInst.readsOK (S : Nat → Nat → Bool) : ChoiceInst → Bool
  | .det i => i.e.reads S
  | .pick _ _ => true
  | .freeze w _ s => S w s
  | .anyext v _ _ s => S v s
  | .use w _ s f => S w s && S 1 f
  | .call _ v _ _ _ _ s => S v s
  | .call₂ _ v _ _ _ _ a b => S v a && S v b
  | .call₃ _ v _ _ _ _ a b e => S v a && S v b && S v e

/-- As `readsInsts`. -/
def readsSites (x : Layout) (B f : Nat) (k : Nat → Nat → Bool) : List ChoiceInst → Nat → Nat → Bool
  | [], n, M => k n M
  | i :: xs, n, M => i.readsOK (x.known B f n M) &&
    force (x.next i.def.1 i.def.2 n) fun n => force (x.more i.def.1 i.def.2 M) fun M => readsSites x B f k xs n M

theorem readsSites_cut {x : Layout} {B f n M n' M' : Nat} {k : Nat → Nat → Bool} {g r w : List ChoiceInst}
    (cut : Cut g r w) (part : readsSites x B f (ends n' M') g n M = true)
    (rest : readsSites x B f k r n' M' = true) : readsSites x B f k w n M = true := by
  rw [cut.eq]
  clear cut
  induction g generalizing n M with
  | nil => obtain ⟨rfl, rfl⟩ := ends_eq part; exact rest
  | cons i g ih =>
    simp only [List.cons_append, readsSites, force_eq, Bool.and_eq_true] at part ⊢
    exact ⟨part.1, ih part.2⟩

/-- One instruction with one choice number gives results that agree. -/
theorem Equal.site {x : Layout} {B f m M : Nat} {s t : Regs} (h : Equal x B f m M s t) {i : ChoiceInst}
    (ok : i.readsOK (x.known B f m M) = true) (n : Nat) :
    match i.run t n with
    | none => i.run s n = none
    | some t' => ∃ s', i.run s n = some s' ∧
        Equal x B f (x.next i.def.1 i.def.2 m) (x.more i.def.1 i.def.2 M) s' t' := by
  cases i with
  | det i =>
    simp only [ChoiceInst.readsOK] at ok
    simp only [ChoiceInst.run, Inst.exec, ← h.agree.traps i.e ok, ← h.agree.eval i.e ok]
    by_cases trap : i.e.traps s.env = true
    · simp [trap]
    · simp only [trap, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, h.set _ _ _⟩
  | pick w d => exact ⟨_, rfl, h.set _ _ _⟩
  | freeze w d a =>
    simp only [ChoiceInst.readsOK] at ok
    simp only [ChoiceInst.run, ← h.agree w a ok]
    exact ⟨_, rfl, h.set _ _ _⟩
  | anyext v w d a =>
    simp only [ChoiceInst.readsOK] at ok
    simp only [ChoiceInst.run, ← h.agree v a ok]
    exact ⟨_, rfl, h.set _ _ _⟩
  | use w d a g =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h.agree w a ok.1, ← h.agree 1 g ok.2]
    exact ⟨_, rfl, h.set _ _ _⟩
  | call k v w c run d a =>
    simp only [ChoiceInst.readsOK] at ok
    simp only [ChoiceInst.run, ← h.agree v a ok]
    exact ⟨_, rfl, h.set _ _ _⟩
  | call₂ k v w c run d a b =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h.agree v a ok.1, ← h.agree v b ok.2]
    exact ⟨_, rfl, h.set _ _ _⟩
  | call₃ k v w c run d a b e =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h.agree v a ok.1.1, ← h.agree v b ok.1.2, ← h.agree v e ok.2]
    exact ⟨_, rfl, h.set _ _ _⟩

theorem Equal.runs {x : Layout} {B f : Nat} {k : Nat → Nat → Bool} : ∀ {xs : List ChoiceInst} {m M : Nat}
    {s t : Regs} {r : Option Regs}, Equal x B f m M s t → readsSites x B f k xs m M = true → Runs xs t r →
      match r with
      | none => Runs xs s none
      | some t' => ∃ s' m' M', Runs xs s (some s') ∧ Equal x B f m' M' s' t' ∧ k m' M' = true
  | [], m, M, s, _, _, h, ok, e => by cases e; exact ⟨s, m, M, .nil s, h, ok⟩
  | i :: xs, m, M, s, t, r, h, ok, e => by
    simp only [readsSites, force_eq, Bool.and_eq_true] at ok
    cases e with
    | @trap _ _ _ n e =>
      have g := h.site ok.1 n
      rw [e] at g
      exact .trap g
    | @cons _ _ _ u n _ e rest =>
      have g := h.site ok.1 n
      rw [e] at g
      obtain ⟨s1, es, h1⟩ := g
      have later := Equal.runs h1 ok.2 rest
      cases r with
      | none => exact .cons es later
      | some t' =>
        obtain ⟨s', m', M', a, b, c⟩ := later
        exact ⟨s', m', M', .cons es a, b, c⟩

def readsChoiceBlocks (x : Layout) : Nat → List ChoiceBlock → Bool
  | _, [] => true
  | b, c :: bs => readsSites x (x.block.at b).before (x.block.at b).first (c.term.readsOK x b) c.insts
      (x.block.at b).start (x.block.at b).extra && readsChoiceBlocks x (b+1) bs

/-- Each execution writes a virtual register before it reads it. -/
def ChoiceProgram.readsOK (p : ChoiceProgram) (x : Layout) : Bool := x.fresh && readsChoiceBlocks x 0 p.blocks

/-- As `ReadsAll`. -/
inductive ReadsAllSites (x : Layout) : Nat → List ChoiceBlock → Prop
  | nil {b : Nat} : ReadsAllSites x b []
  | cons {b m : Nat} {c : ChoiceBlock} {bs : List ChoiceBlock} : readsSites x (x.block.at b).before
      (x.block.at b).first (c.term.readsOK x b) c.insts (x.block.at b).start (x.block.at b).extra = true →
      b + 1 = m → ReadsAllSites x m bs → ReadsAllSites x b (c :: bs)

theorem ReadsAllSites.ok {x : Layout} {b : Nat} {bs : List ChoiceBlock} (h : ReadsAllSites x b bs) :
    readsChoiceBlocks x b bs = true := by
  induction h with
  | nil => rfl
  | cons h e _ ih => subst e; simp only [readsChoiceBlocks, h, ih, Bool.and_self]

theorem ChoiceProgram.readsOK_of_blocks {p : ChoiceProgram} {x : Layout} (fresh : x.fresh = true)
    (all : ReadsAllSites x 0 p.blocks) : p.readsOK x = true := by
  simp only [ChoiceProgram.readsOK, fresh, all.ok, Bool.and_self]

theorem readsChoiceBlocks_get {x : Layout} : ∀ {bs : List ChoiceBlock} {n : Nat},
    readsChoiceBlocks x n bs = true → ∀ k b, bs[k]? = some b →
      readsSites x (x.block.at (n+k)).before (x.block.at (n+k)).first (b.term.readsOK x (n+k)) b.insts
        (x.block.at (n+k)).start (x.block.at (n+k)).extra = true
  | [], _, _, _, _, e => by simp at e
  | a :: bs, n, ok, k, b, e => by
    simp only [readsChoiceBlocks, Bool.and_eq_true] at ok
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      exact ok.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at e
      have r := readsChoiceBlocks_get ok.2 k b e
      rwa [show n + 1 + k = n + (k + 1) by omega] at r

/-- A program that reads no unwritten register below `lim` does not see a change of `z` there. -/
theorem ChoiceProgram.entry_irrelevant {p : ChoiceProgram} {x : Layout} (ok : p.readsOK x = true)
    (g : Regs → Regs) (same : ∀ z w i, x.lim ≤ i → z w i = g z w i) :
    BehaviorRefines p.machine p.machine Program.init (fun z => Program.init (g z))
      (fun _ => True) ObsRefines := by
  simp only [ChoiceProgram.readsOK, Bool.and_eq_true] at ok
  refine ChoiceProgram.refines_of_steps
    (V := fun c c' => c.pc = c'.pc ∧ Equal x (x.block.at c.pc).before (x.block.at c.pc).first
      (x.block.at c.pc).start (x.block.at c.pc).extra c.regs c'.regs) ?_ ?_
  · exact fun z => ⟨rfl, Layout.fresh_equal ok.1 (same z)⟩
  · rintro c c' ⟨pc, h⟩ u r' st
    cases hb : p.blocks[c.pc]? with
    | none => exact absurd (Or.inl ⟨hb, rfl⟩) u
    | some b =>
      have reads := readsChoiceBlocks_get ok.2 c.pc b hb
      rw [Nat.zero_add] at reads
      rcases st with ⟨g, _⟩ | ⟨b', m, g, run, z⟩
      · rw [← pc, hb] at g; cases g
      · rw [← pc, hb] at g
        cases Option.some.inj g
        subst z
        have a := h.runs reads run
        cases m with
        | none => exact ⟨.undef, Or.inr ⟨b, none, hb, a, rfl⟩, trivial⟩
        | some t' =>
          obtain ⟨s', n', M', run', h', okj⟩ := a
          refine ⟨b.term.exec s', Or.inr ⟨b, some s', hb, run', rfl⟩, ?_⟩
          have q := Block.reads_exec (b := ⟨[], b.term⟩) h' okj
          have ea : (⟨[], b.term⟩ : Block).exec s' = b.term.exec s' := rfl
          have eb : (⟨[], b.term⟩ : Block).exec t' = b.term.exec t' := rfl
          rw [ea, eb] at q
          show StepAnswer _ (b.term.exec s') (b.term.exec t')
          cases e : b.term.exec s' <;> rw [e] at q <;> exact q

/-- The claim does not depend on the register numbers of the new side. -/
theorem ChoiceProgram.Refines.rename {old new : ChoiceProgram} {N : Nat} {T : Shifts} {x : Layout}
    (h : old.Refines new) (ok : renamingOK N T = true) (reads : old.readsOK x = true)
    (all : x.lim = N) : old.Refines (new.rename (tableMap N T)) := by
  subst all
  have first := ChoiceProgram.entry_irrelevant reads (fun z => z.pull (tableMap x.lim T)) fun z w i lt => by
    show z w i = z w (tableMap x.lim T i)
    simp only [tableMap, Nat.not_lt.mpr lt, ite_false]
  have middle : BehaviorRefines old.machine new.machine
      (fun z : Regs => Program.init (z.pull (tableMap x.lim T)))
      (fun z => Program.init (z.pull (tableMap x.lim T))) (fun _ => True) ObsRefines :=
    fun z _ => h (z.pull (tableMap x.lim T)) trivial
  have last := ChoiceProgram.rename_refines (renaming_inj ok) (renaming_place ok) new
  have c : ∀ a b c, ObsRefines a b → ObsRefines b c → ObsRefines a c := fun _ _ _ => .trans
  exact BehaviorRefines.trans (Ma := old.machine) (Mb := new.machine) c
    (BehaviorRefines.trans (Ma := old.machine) (Mb := old.machine) c first middle) last

end GMIR
