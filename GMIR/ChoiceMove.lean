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

def ChoiceInst.readsOK (x : Widths) (M : Nat) : ChoiceInst → Bool
  | .det i => i.readsOK x M
  | .pick w d => x.only w d
  | .freeze w d s => x.known M w s && x.only w d
  | .anyext v w d s => x.known M v s && x.only w d
  | .use w d s f => x.known M w s && x.known M 1 f && x.only w d
  | .call _ v w _ _ d s => x.known M v s && x.only w d
  | .call₂ _ v w _ _ d a b => x.known M v a && x.known M v b && x.only w d
  | .call₃ _ v w _ _ d a b e => x.known M v a && x.known M v b && x.known M v e && x.only w d

/-- As `readsInsts`: the `match` makes the kernel compute the new bit set first. -/
def readsSites (x : Widths) (k : Nat → Bool) : List ChoiceInst → Nat → Bool
  | [], M => k M
  | i :: xs, M => i.readsOK x M &&
    match x.add M i.def.2 with
    | 0 => readsSites x k xs 0
    | m+1 => readsSites x k xs (m+1)

theorem readsSites_cons {x : Widths} {k : Nat → Bool} {i : ChoiceInst} {xs : List ChoiceInst} {M : Nat} :
    readsSites x k (i :: xs) M = (i.readsOK x M && readsSites x k xs (x.add M i.def.2)) := by
  simp only [readsSites]
  cases x.add M i.def.2 <;> rfl

/-- One instruction with one choice number gives results that agree. -/
theorem Agree.site {x : Widths} {M : Nat} {s t : Regs} (h : Agree (x.known M) s t) {i : ChoiceInst}
    (ok : i.readsOK x M = true) (n : Nat) :
    match i.run t n with
    | none => i.run s n = none
    | some t' => ∃ s', i.run s n = some s' ∧ Agree (x.known (x.add M i.def.2)) s' t' := by
  cases i with
  | det i =>
    simp only [ChoiceInst.readsOK, Inst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, Inst.exec, ← h.traps i.e ok.1, ← h.eval i.e ok.1]
    by_cases trap : i.e.traps s.env = true
    · simp [trap]
    · simp only [trap, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, h.set ok.2 _⟩
  | pick w d => exact ⟨_, rfl, h.set ok _⟩
  | freeze w d a =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h w a ok.1]
    exact ⟨_, rfl, h.set ok.2 _⟩
  | anyext v w d a =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h v a ok.1]
    exact ⟨_, rfl, h.set ok.2 _⟩
  | use w d a g =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h w a ok.1.1, ← h 1 g ok.1.2]
    exact ⟨_, rfl, h.set ok.2 _⟩
  | call k v w c run d a =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h v a ok.1]
    exact ⟨_, rfl, h.set ok.2 _⟩
  | call₂ k v w c run d a b =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h v a ok.1.1, ← h v b ok.1.2]
    exact ⟨_, rfl, h.set ok.2 _⟩
  | call₃ k v w c run d a b e =>
    simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
    simp only [ChoiceInst.run, ← h v a ok.1.1.1, ← h v b ok.1.1.2, ← h v e ok.1.2]
    exact ⟨_, rfl, h.set ok.2 _⟩

theorem Agree.runs {x : Widths} {k : Nat → Bool} : ∀ {xs : List ChoiceInst} {M : Nat} {s t : Regs}
    {r : Option Regs}, Agree (x.known M) s t → readsSites x k xs M = true → Runs xs t r →
      match r with
      | none => Runs xs s none
      | some t' => ∃ s' M', Runs xs s (some s') ∧ Agree (x.known M') s' t' ∧ k M' = true
  | [], M, s, _, _, h, ok, e => by cases e; exact ⟨s, M, .nil s, h, ok⟩
  | i :: xs, M, s, t, r, h, ok, e => by
    rw [readsSites_cons, Bool.and_eq_true] at ok
    cases e with
    | @trap _ _ _ n e =>
      have g := h.site ok.1 n
      rw [e] at g
      exact .trap g
    | @cons _ _ _ u n _ e rest =>
      have g := h.site ok.1 n
      rw [e] at g
      obtain ⟨s1, es, h1⟩ := g
      have later := Agree.runs h1 ok.2 rest
      cases r with
      | none => exact .cons es later
      | some t' =>
        obtain ⟨s', M', a, b, c⟩ := later
        exact ⟨s', M', .cons es a, b, c⟩

def readsChoiceBlocks (x : Widths) (G : List Nat) : Nat → List ChoiceBlock → Bool
  | _, [] => true
  | n, b :: bs => readsSites x (b.term.readsOK x G) b.insts (G.getD n 0) && readsChoiceBlocks x G (n+1) bs

/-- Each execution writes a virtual register before it reads it. -/
def ChoiceProgram.readsOK (p : ChoiceProgram) (x : Widths) (G : List Nat) : Bool :=
  G.getD 0 0 == 0 && readsChoiceBlocks x G 0 p.blocks

theorem readsChoiceBlocks_get {x : Widths} {G : List Nat} : ∀ {bs : List ChoiceBlock} {n : Nat},
    readsChoiceBlocks x G n bs = true → ∀ k b, bs[k]? = some b →
      readsSites x (b.term.readsOK x G) b.insts (G.getD (n+k) 0) = true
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
theorem ChoiceProgram.entry_irrelevant {p : ChoiceProgram} {x : Widths} {G : List Nat}
    (ok : p.readsOK x G = true) (g : Regs → Regs) (same : ∀ z w i, x.lim ≤ i → z w i = g z w i) :
    BehaviorRefines p.machine p.machine Program.init (fun z => Program.init (g z))
      (fun _ => True) ObsRefines := by
  simp only [ChoiceProgram.readsOK, Bool.and_eq_true, beq_iff_eq] at ok
  refine ChoiceProgram.refines_of_steps
    (V := fun c c' => c.pc = c'.pc ∧ Agree (x.known (G.getD c.pc 0)) c.regs c'.regs) ?_ ?_
  · refine fun z => ⟨rfl, fun w i k => same z w i ?_⟩
    simp only [Program.init, ok.1, Widths.known, Nat.zero_testBit, Bool.false_and, Bool.or_false,
      decide_eq_true_eq] at k
    exact k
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
          obtain ⟨s', M', run', h', okj⟩ := a
          refine ⟨b.term.exec s', Or.inr ⟨b, some s', hb, run', rfl⟩, ?_⟩
          have q := Block.reads_exec (b := ⟨[], b.term⟩) h' okj
          have ea : (⟨[], b.term⟩ : Block).exec s' = b.term.exec s' := rfl
          have eb : (⟨[], b.term⟩ : Block).exec t' = b.term.exec t' := rfl
          rw [ea, eb] at q
          show StepAnswer _ (b.term.exec s') (b.term.exec t')
          cases e : b.term.exec s' <;> rw [e] at q <;> exact q

/-- The claim does not depend on the register numbers of the new side. -/
theorem ChoiceProgram.Refines.rename {old new : ChoiceProgram} {N : Nat} {T : Shifts} {W : List (Nat × Nat)}
    {G : List Nat} (h : old.Refines new) (ok : renamingOK N T = true)
    (reads : old.readsOK ⟨N, W⟩ G = true) : old.Refines (new.rename (tableMap N T)) := by
  have first := ChoiceProgram.entry_irrelevant reads (fun z => z.pull (tableMap N T)) fun z w i lt => by
    show z w i = z w (tableMap N T i)
    simp only [tableMap, Nat.not_lt.mpr lt, ite_false]
  have middle : BehaviorRefines old.machine new.machine
      (fun z : Regs => Program.init (z.pull (tableMap N T)))
      (fun z => Program.init (z.pull (tableMap N T))) (fun _ => True) ObsRefines :=
    fun z _ => h (z.pull (tableMap N T)) trivial
  have last := ChoiceProgram.rename_refines (renaming_inj ok) (renaming_place ok) new
  have c : ∀ a b c, ObsRefines a b → ObsRefines b c → ObsRefines a c := fun _ _ _ => .trans
  exact BehaviorRefines.trans (Ma := old.machine) (Mb := new.machine) c
    (BehaviorRefines.trans (Ma := old.machine) (Mb := old.machine) c first middle) last

end GMIR
