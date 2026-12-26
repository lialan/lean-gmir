import GMIR.ChoiceReorder
import GMIR.EntryContract
import GMIR.MemorySites

namespace GMIR.ChoiceProgram
open RegionCore

private def outside (K : Nat) : Rel := ⟨K, [], [], [], []⟩

private def drops (K : Nat) (i : ChoiceInst) : Bool :=
  i.chooses && K.testBit i.def.2

private def shared (K : Nat) : ChoiceInst → Bool
  | .det i => sameOK (outside K) i (outside K)
  | i => siteOK (outside K) i i (outside K)

private def stripSites (K : Nat) (b : ChoiceBlock) : ChoiceBlock :=
  ⟨b.insts.filter fun i => !drops K i, b.term⟩

def without (K : Nat) (p : ChoiceProgram) : ChoiceProgram where
  blocks := p.blocks.map (stripSites K)
  closed := by simpa only [List.map_map, Function.comp_def, stripSites] using p.closed

/-- Every retained instruction, branch, parallel transfer and return must respect
    the relation that forgets the proposed choice destinations. -/
def unread (K : Nat) (p : ChoiceProgram) : Bool :=
  p.blocks.all fun b => b.insts.all (fun i => drops K i || shared K i) &&
    termOK (fun _ => outside K) (outside K) b.term b.term

private theorem stripSites_sound {K : Nat} : ∀ {xs : List ChoiceInst},
    (xs.all fun i => drops K i || shared K i) = true →
    ChoicesSim (outside K) (xs.filter fun i => !drops K i) xs (outside K) ∧
    ChoicesSim (outside K) xs (xs.filter fun i => !drops K i) (outside K)
  | [], _ => ⟨.nil _, .nil _⟩
  | i :: xs, ok => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at ok
    obtain ⟨forward, back⟩ := stripSites_sound (K := K) (xs := xs) ok.2
    cases d : drops K i with
    | true =>
      rw [List.filter_cons_of_neg (by simp [d])]
      simp [drops, Bool.and_eq_true] at d
      exact ⟨ChoicesSim.append (A := []) (B := [i]) (.newSite (by simp [outside, frameOK, Rel.keeps_eq, d.1, d.2])) forward,
        ChoicesSim.append (A := [i]) (B := []) (.oldSite (by simp [outside, frameOK, Rel.keeps_eq, d.1, d.2])) back⟩
    | false =>
      rw [List.filter_cons_of_pos (by simp [d])]
      have h := ok.1.resolve_left (by simp [d])
      have same : ChoicesSim (outside K) [i] [i] (outside K) := by
        cases i with
        | det j => exact ChoicesSim.det (A := [j]) (B := [j]) (.step h)
        | _ => exact .same h
      exact ⟨same.append forward, same.append back⟩

private theorem without_refines {p : ChoiceProgram} {K : Nat} (ok : p.unread K = true) :
    (p.without K).Refines p ∧ p.Refines (p.without K) := by
  unfold unread at ok
  suffices ∀ n, ChoiceBlocksSim (fun _ => outside K) n (p.blocks.map (stripSites K)) p.blocks ∧
      ChoiceBlocksSim (fun _ => outside K) n p.blocks (p.blocks.map (stripSites K)) from
    ⟨refines_of_blocks (fun _ => outside K) rfl (this 0).1, refines_of_blocks (fun _ => outside K) rfl (this 0).2⟩
  generalize p.blocks = bs at ok ⊢
  induction bs with
  | nil => exact fun n => ⟨.nil n, .nil n⟩
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨forward, back⟩ := stripSites_sound ok.1.1
    exact fun n => ⟨.cons (.mk forward ok.1.2) (ih ok.2 _).1, .cons (.mk back ok.1.2) (ih ok.2 _).2⟩

/-- Progress supplies a behavior at every entry. Excluding UB and divergence
    leaves only normal returns, for every source choice on the domain. -/
def Total (p q : ChoiceProgram) (A : Regs → Prop) : Prop :=
  ((∃ z, A z) ∧ ∀ z, A z → (∀ l, ¬ p.machine.Undefined (Program.init z) l) ∧
    (∀ d, ¬ p.machine.Diverges (Program.init z) d)) ∧ p.RefinesOn q A

/-- The rank checker runs on these blocks only after binding their lift to
    the result of the checked unread-site elimination. -/
def deterministic (p : ChoiceProgram) : Program where
  blocks := p.blocks.map fun b => ⟨b.insts.filterMap (·.fix .keep), b.term⟩
  closed := by simpa [closedBlocks, closedTerms] using p.closed

theorem total_of_certificate {p q : ChoiceProgram} {Γ : Nat → TermFacts} {ins : List (Nat × Nat)}
    (K : Nat) (refines : p.Refines q) (idle : p.unread K = true)
    (bind : p.without K = p.deterministic.withChoices)
    (ok : p.deterministic.countdownOK Γ = true) (entry : (Γ 0).entryOK ins = true) :
    p.Total q (DefinedOn ins) := by
  refine ⟨⟨DefinedOn.nonempty ins, ?_⟩, refines.restrict⟩
  intro z az
  obtain ⟨o, ret⟩ := Program.returns_of_countdownOK ok (fun _ a => TermFacts.holds_of_entryOK entry a) z az
  have sim := (without_refines idle).1
  rw [bind] at sim
  specialize sim z trivial
  have lift (S T : Config → Step Config Obs → Prop) (e : S = T)
      (a : ∀ c, ∃ r, S c r) (d : ∀ c, ∃ r, T c r) :
      (choiceMachine S a).behaviors (Program.init z) = (choiceMachine T d).behaviors (Program.init z) := by
    subst e
    rfl
  have eq : p.deterministic.withChoices.machine.behaviors (Program.init z) =
      p.deterministic.machine.nondet.behaviors (Program.init z) :=
    lift p.deterministic.withChoices.StepTo (fun c r => p.deterministic.step c = r)
      (funext fun c => funext fun r => propext (p.deterministic.withChoices_step c r)) _ (fun _ => ⟨_, rfl⟩)
  rw [eq] at sim
  have safe (l) (h : p.deterministic.machine.nondet.Undefined (Program.init z) l) :=
    Machine.not_returns_of_undefined (Machine.nondet_undefined.mp h).2 ret
  constructor
  · intro l h
    obtain ⟨_, u, _⟩ := sim.target_ub (l := l) h
    exact safe _ u
  · intro d h
    rcases sim.target_div (d := d) h with ⟨_, _, u, _⟩ | ⟨_, v, _⟩
    · exact safe _ u
    · exact Machine.not_returns_of_diverges (Machine.nondet_diverges.mp v).2 ret

/-- The same legal entry and target trace separate all readings. -/
def TotalRefutedInRange (p q : ChoiceProgram) (A : Regs → Prop) (z : Regs) (coins : List (List Nat)) : Prop :=
  p.RefutedInRangeOn q A z coins ∧ ∀ e r, ¬ (p.read e r).Total (q.read e r) A

theorem totalRefutedInRange_of_refuted {p q : ChoiceProgram} {A : Regs → Prop} {z : Regs} {coins}
    (bad : p.RefutedInRangeOn q A z coins) : p.TotalRefutedInRange q A z coins :=
  ⟨bad, fun e r h => bad.not_refines ⟨e, r, h.2⟩⟩

/-- Every execution of the full source is matched by the smaller source.
    Only the smaller source needs to enumerate choices for a refutation. -/
theorem not_refinesOn_without {p q : ChoiceProgram} {A : Regs → Prop} (K : Nat)
    (ok : p.unread K = true) (bad : ¬ (p.without K).RefinesOn q A) : ¬ p.RefinesOn q A := by
  have sim := (without_refines ok).1
  intro h
  exact bad (BehaviorRefines.trans (Ma := (p.without K).machine) (Mb := p.machine) (Mc := q.machine)
    (R := ObsRefines) (R' := ObsRefines) (Q := ObsRefines) (fun _ _ _ => ObsRefines.trans) sim.restrict h)

/-- A witness from the reduced target must also be allowed by the original
    target. This uses the opposite simulation to source elimination. -/
theorem not_refinesOn_without_both {p q : ChoiceProgram} {A : Regs → Prop} (K L : Nat)
    (old : p.unread K = true) (new : q.unread L = true)
    (bad : ¬ (p.without K).RefinesOn (q.without L) A) : ¬ p.RefinesOn q A := by
  apply not_refinesOn_without K old
  intro h
  exact bad (BehaviorRefines.trans (Ma := (p.without K).machine) (Mb := q.machine) (Mc := (q.without L).machine)
    (R := ObsRefines) (R' := ObsRefines) (Q := ObsRefines) (fun _ _ _ => ObsRefines.trans) h
    (without_refines new).2.restrict)

/-! Operand ranges require equality of the operands, even for an instruction
    whose result is never observed. Track those reads across every source run. -/

private theorem decided_eq {S : List (Nat × Nat)} {s t : Regs} (h : SliceEq S s t)
    {w : Nat} (x : Expr w) (ok : x.monoOn (inSlice S) = true) :
    x.decided s.env = x.decided t.env := by
  induction x using Expr.flagInduction with
  | flag c a ih => exact ih ((Bool.and_eq_true _ _).mp ok).2
  | other x no =>
    cases x <;> try rfl
    · exact absurd rfl (no _ _)
    · simp only [Expr.monoOn] at ok
      rw [Expr.decided, Expr.decided, h.eval _ ok]
    · simp only [Expr.monoOn, Bool.and_eq_true] at ok
      rw [Expr.decided, Expr.decided, h.eval _ ok.1.2, h.eval _ ok.2]
    · simp only [Expr.monoOn, Bool.and_eq_true] at ok
      rw [Expr.decided, Expr.decided, h.eval _ ok.1.1, h.eval _ ok.1.2]

private def tracks (K : Nat) (S : List (Nat × Nat)) (i : ChoiceInst) : Bool :=
  if drops K i then !inSlice S i.def.1 i.def.2 else i.readsOK (inSlice S)

private theorem keep_step {S : List (Nat × Nat)} {s t u : Regs} {i : ChoiceInst} {n : Nat}
    (h : SliceEq S s t) (ok : i.readsOK (inSlice S) = true) (run : i.run s n = some u) :
    ∃ v, i.run t n = some v ∧ SliceEq S u v := by
  have a : Agree (inSlice S) s t := fun w r m => h w r (of_decide_eq_true m)
  have eq : i.value s n = i.value t n ∧ i.stops s = i.stops t := by
    cases i with
    | det j => exact ⟨a.eval j.e ok, a.traps j.e ok⟩
    | pick => exact ⟨rfl, rfl⟩
    | freeze | anyext | call =>
      simp only [ChoiceInst.readsOK] at ok
      exact ⟨by simp only [ChoiceInst.value, a _ _ ok] <;> rfl, rfl⟩
    | use | call₂ =>
      simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
      exact ⟨by simp only [ChoiceInst.value, a _ _ ok.1, a _ _ ok.2] <;> rfl, rfl⟩
    | call₃ =>
      simp only [ChoiceInst.readsOK, Bool.and_eq_true] at ok
      exact ⟨by simp only [ChoiceInst.value, a _ _ ok.1.1, a _ _ ok.1.2, a _ _ ok.2]; rfl, rfl⟩
  rw [ChoiceInst.run_eq] at run ⊢
  rw [eq.1, eq.2] at run
  split at run
  · contradiction
  · rename_i no
    cases run
    simp only [no]
    exact ⟨_, rfl, fun w r m => Regs.set_equal _ _ _ fun _ => h w r m⟩

private theorem track_runs {K : Nat} {S : List (Nat × Nat)} {xs : List ChoiceInst} {s t : Regs}
    (ok : xs.all (tracks K S) = true) (h : SliceEq S s t)
    (d : EachRun (fun r i => i.decided r) (xs.filter fun i => !drops K i) t) :
    EachRun (fun r i => i.decided r) xs s ∧
    ∀ u, Runs xs s (some u) → ∃ v, Runs (xs.filter fun i => !drops K i) t (some v) ∧ SliceEq S u v := by
  induction xs generalizing s t with
  | nil =>
    refine ⟨trivial, fun u run => ?_⟩
    cases run
    exact ⟨_, .nil _, h⟩
  | cons i xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, tracks] at ok
    cases gone : drops K i with
    | true =>
      simp only [gone, ite_true, Bool.not_eq_true'] at ok
      rw [List.filter_cons_of_neg (by simp [gone])] at d ⊢
      have step : ∀ {n u}, i.run s n = some u → SliceEq S u t := by
        intro n u run
        rw [ChoiceInst.run_eq] at run
        split at run
        · contradiction
        cases run
        intro w r m
        rw [Regs.set_other]
        · exact h w r m
        · rintro ⟨rfl, rfl⟩
          exact of_decide_eq_false ok.1 m
      refine ⟨⟨?_, fun _ _ run => (ih ok.2 (step run) d).1⟩, fun u run => ?_⟩
      · cases i <;> first | rfl | cases gone
      · cases run with
        | cons e rest => exact (ih ok.2 (step e) d).2 _ rest
    | false =>
      simp only [gone, Bool.false_eq_true, ite_false] at ok
      rw [List.filter_cons_of_pos (by simp [gone])] at d ⊢
      rw [EachRun] at d
      refine ⟨⟨?_, ?_⟩, fun u run => ?_⟩
      · cases i with
        | det j =>
          have m := (Expr.monoOn_eq_reads (inSlice S) j.e).trans ok.1
          exact (decided_eq h j.e m).trans d.1
        | _ => rfl
      · intro n u run
        obtain ⟨v, g, eq⟩ := keep_step h ok.1 run
        exact (ih ok.2 eq (d.2 n v g)).1
      · cases run with
        | @cons _ _ _ _ n _ e rest =>
          obtain ⟨v, g, eq⟩ := keep_step h ok.1 e
          obtain ⟨w, more, last⟩ := (ih ok.2 eq (d.2 n v g)).2 _ rest
          exact ⟨w, .cons g more, last⟩

def tracksRanges (K : Nat) (S : List (Nat × Nat)) (p : ChoiceProgram) : Bool :=
  p.blocks.all fun b => b.insts.all (tracks K S) && match b.term with
    | .ret .. => true
    | j => j.sliceOK S

private theorem decided_without {K : Nat} {S : List (Nat × Nat)} {p : ChoiceProgram} {z : Regs}
    (ok : p.tracksRanges K S = true) (d : (p.without K).DecidedAt z) : p.DecidedAt z := by
  refine ⟨by simpa only [plainEdges, without, List.all_map, Function.comp_def, stripSites] using d.1, ?_⟩
  simp only [tracksRanges, List.all_eq_true, Bool.and_eq_true] at ok
  have block : ∀ {c c' : Config} {b : ChoiceBlock}, c.Agree S c' →
      (p.without K).machine.Reaches (Program.init z) c' → p.blocks[c.pc]? = some b →
      EachRun (fun r i => i.decided r) b.insts c.regs ∧
      ∀ u, Runs b.insts c.regs (some u) →
        ∃ v, Runs (stripSites K b).insts c'.regs (some v) ∧ SliceEq S u v := by
    intro c c' b a reach g
    apply track_runs (K := K) (List.all_eq_true.mpr (ok b (List.mem_of_getElem? g)).1) a.2
    exact d.2 c' reach (stripSites K b) (by simp [without, ← a.1, g])
  rintro c ⟨n, st⟩ b g
  suffices ∀ {a a' : Config}, p.machine.Steps n a c → a.Agree S a' →
      (p.without K).machine.Reaches (Program.init z) a' →
      ∃ c', c.Agree S c' ∧ (p.without K).machine.Reaches (Program.init z) c' by
    obtain ⟨_, eq, reach⟩ := this st ⟨rfl, fun _ _ _ => rfl⟩ ⟨0, .refl _⟩
    exact (block eq reach g).1
  clear st
  induction n with
  | zero =>
    intro a a' st eq reach
    cases NMachine.Steps.zero_eq st
    exact ⟨_, eq, reach⟩
  | succ n ih =>
    intro a a' st eq reach
    obtain ⟨u, step, rest⟩ := NMachine.Steps.succ_cases st
    rcases step with ⟨_, e⟩ | ⟨j, m, get, run, e⟩
    · cases e
    cases m with
    | none => cases e
    | some s =>
      obtain ⟨t, run', same⟩ := (block eq reach get).2 s run
      have term : j.term.sliceOK S = true := by
        have h := (ok j (List.mem_of_getElem? get)).2
        simp only [Jump.after] at e
        cases k : j.term <;> rw [k] at h e <;> first | exact h | cases e
      obtain ⟨v, next, rel⟩ := Block.agree_next (b := ⟨[], j.term⟩) (by exact term) same e.symm
      refine ih rest rel (NMachine.Reaches.trans reach ⟨1, .cons ?_ (.refl _)⟩)
      exact .inr ⟨stripSites K j, some t, by simp [without, ← eq.1, get], run', next.symm⟩

/-- Unlike a finite target trace, a cycle has no last row of coins. Check the
    range of every execution on both sides at the separating entry. -/
def RefutedInRangeAt (p q : ChoiceProgram) (A : Regs → Prop) (z : Regs) : Prop :=
  A z ∧ ¬ p.RefinesInSomeOn q (· = z) ∧ p.DecidedAt z ∧ q.DecidedAt z

theorem RefutedInRangeAt.not_refines {p q : ChoiceProgram} {A : Regs → Prop} {z : Regs}
    (h : p.RefutedInRangeAt q A z) : ¬ p.RefinesInSomeOn q A := by
  rintro ⟨e, r, g⟩
  exact h.2.1 ⟨e, r, fun _ eq => g _ (eq.symm ▸ h.1)⟩

/-- A cycle separates the programs in every reading at the same legal entry. -/
def TotalRefutedInRangeAt (p q : ChoiceProgram) (A : Regs → Prop) (z : Regs) : Prop :=
  p.RefutedInRangeAt q A z ∧ ∀ e r, ¬ (p.read e r).Total (q.read e r) A

theorem totalRefutedInRangeAt_of_refuted {p q : ChoiceProgram} {A : Regs → Prop} {z : Regs}
    (bad : p.RefutedInRangeAt q A z) : p.TotalRefutedInRangeAt q A z :=
  ⟨bad, fun e r h => bad.not_refines ⟨e, r, h.2⟩⟩

theorem refutedInRangeAt_without {p q : ChoiceProgram} {a b : Program} {A : Regs → Prop} {z : Regs}
    (K L : Nat) (S T : List (Nat × Nat)) (bad : a.RefutedInRangeOn b A z)
    (old : p.tracksRanges K S = true) (new : q.tracksRanges L T = true)
    (unreadSites : ∀ e r, (p.read e r).unread K = true ∧ (q.read e r).unread L = true)
    (bind : ∀ e r, (p.read e r).without K = (a.read r).withChoices ∧
      (q.read e r).without L = (b.read r).withChoices) : p.RefutedInRangeAt q A z := by
  have plain := bind false ⟨false, false⟩
  rw [read_plain, read_plain, Program.read_plain, Program.read_plain] at plain
  refine ⟨bad.1, ?_, decided_without old (plain.1.symm ▸ bad.2.2.1),
    decided_without new (plain.2.symm ▸ bad.2.2.2)⟩
  rintro ⟨e, r, h⟩
  refine not_refinesOn_without_both K L (unreadSites e r).1 (unreadSites e r).2 ?_ h
  rw [(bind e r).1, (bind e r).2, Program.withChoices_refinesOn]
  exact fun g => bad.2.1 ⟨r, g⟩

def refutesInEachWithout (K : Nat) (p q : ChoiceProgram) (z : Regs) (fuel : Nat) (coins : List (List Nat)) : Bool :=
  [false, true].all fun e => [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩].all fun r =>
    (p.read e r).unread K && ((p.read e r).without K).refutes (q.read e r) z fuel coins

/-- Keep the entry, every reading and both range obligations on the original programs. -/
theorem refutedInRangeOn_without {p q : ChoiceProgram} {A : Regs → Prop} {z : Regs} {coins : List (List Nat)}
    (K : Nat) (S : List (Nat × Nat)) (fuel : Nat) (legal : A z)
    (bad : p.refutesInEachWithout K q z fuel coins = true) (ok : p.tracksRanges K S = true)
    (old : (p.without K).decides z fuel = true) (edges : q.plainEdges = true)
    (new : q.decidedAlong coins (Program.init z) = true) : p.RefutedInRangeOn q A z coins := by
  refine ⟨legal, ?_, decided_without ok (decidedAt_of_decides old), edges, new⟩
  rintro ⟨e, r, allows⟩
  simp only [refutesInEachWithout, List.all_eq_true, Bool.and_eq_true] at bad
  have check := bad e (by cases e <;> simp) r (by obtain ⟨a, b⟩ := r; cases a <;> cases b <;> simp)
  obtain ⟨t, shown, no⟩ := shows_of_refutes check.2
  obtain ⟨s, hs, st⟩ := allows t shown
  obtain ⟨u, hu, us⟩ := ((without_refines check.1).1 z trivial).2 s hs
  exact no u hu (Outcome.Allows.trans (R := ObsRefines) (R' := ObsRefines) (Q := ObsRefines) (fun _ _ _ => ObsRefines.trans) us st)

end GMIR.ChoiceProgram
