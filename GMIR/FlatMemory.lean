import GMIR.MemoryProgram

/-!
Programs in a memory where two address spaces name the same byte.

`MemoryState` has separate bytes for local memory, private memory and the memory of flat pointers. A real AMDGPU maps
the first two into the flat address space. `MemoryProgram.Refines.aliased` shows that a claim in the model is also true
in the real memory, for each identification of cells that `spacesMayAlias` permits.

**Why the condition `coherent` on one program is sufficient.** A program that is coherent reaches each real byte under
one name only. So its run in the real memory is its run in the model, if the model starts with equal bytes in the cells
that are one real byte. That is one of the entry states of the claim. If the old program writes a byte as `(5, a)` and
the new one writes it as `(0, b)`, then the model compares both cells, and in each of them one side still has the entry
byte: `old (5, a)` refines `new (5, a) = entry = old (0, b)`, which refines `new (0, b)`.

The proof uses two properties of the contract:
* No address space is hidden, so `MemoryContract.observes` is true for each store below 16. Without this, the first step
  above is missing. For example, the old side writes `(5, a)` and then reads the same byte as `(0, b)`, and the new side
  has no store. If the contract hides private memory, the claim is true in the model and false in the real memory. So a
  proof has no hidden space. A counterexample can have one: its entry state, in which no two names are one byte, exists.
* The permissions are given for each address space, so the claim covers the entry states in which one name is
  accessible and the other name is not.
-/

namespace GMIR
open RegionCore

/-- A cell of the model: the store and the address. -/
abbrev Cell := Nat × Nat

def MemoryState.at (m : MemoryState) (c : Cell) : Value 8 := m.bytes c.1 c.2

/-- The byte with the real name `k`: the new value if a cell with this name has changed, or else `old`. -/
noncomputable def spreadByte (real : Cell → Cell) (before after : MemoryState) (k : Cell) (old : Value 8) : Value 8 :=
  open Classical in
  if h : ∃ c, real c = k ∧ after.at c ≠ before.at c then after.at h.choose else old

/-- The memory after an instruction. A changed byte has its new value under each of its names. -/
noncomputable def MemoryState.spread (real : Cell → Cell) (before after : MemoryState) : MemoryState where
  bytes st a := spreadByte real before after (real (st, a)) (before.bytes st a)
  access := before.access

/-- `MemoryRuns` in the real memory. -/
inductive RealRuns (real : Cell → Cell) : List MemoryInst → World → Option World → Prop
  | nil (x : World) : RealRuns real [] x (some x)
  | trap {i : MemoryInst} {rest : List MemoryInst} {x : World} {n : Nat} :
      i.run x n = none → RealRuns real (i :: rest) x none
  | cons {i : MemoryInst} {rest : List MemoryInst} {x y : World} {n : Nat} {r : Option World} :
      i.run x n = some y → RealRuns real rest ⟨y.regs, x.mem.spread real y.mem⟩ r → RealRuns real (i :: rest) x r

theorem RealRuns.total (real : Cell → Cell) : ∀ (A : List MemoryInst) (x : World), ∃ r, RealRuns real A x r
  | [], x => ⟨some x, .nil x⟩
  | i :: A, x => by
    cases e : i.run x 0 with
    | none => exact ⟨none, .trap e⟩
    | some y =>
      obtain ⟨r, h⟩ := RealRuns.total real A ⟨y.regs, x.mem.spread real y.mem⟩
      exact ⟨r, .cons e h⟩

/-- `MemoryProgram.StepTo` in the real memory. -/
def MemoryProgram.RealStep (p : MemoryProgram) (real : Cell → Cell) (c : MemoryConfig) (r : Step MemoryConfig MemoryObs) : Prop :=
  (p.blocks[c.pc]? = none ∧ r = .undef) ∨
    ∃ b m, p.blocks[c.pc]? = some b ∧ RealRuns real b.insts c.world m ∧ r = b.term.close m

/-- `MemoryProgram.machine` in the real memory. -/
def MemoryProgram.realMachine (p : MemoryProgram) (real : Cell → Cell) : NMachine Empty where
  State := MemoryConfig
  Obs := MemoryObs
  step := p.RealStep real
  progress c := by
    cases e : p.blocks[c.pc]? with
    | none => exact ⟨.undef, .inl ⟨e, rfl⟩⟩
    | some b =>
      obtain ⟨m, h⟩ := RealRuns.total real b.insts c.world
      exact ⟨b.term.close m, .inr ⟨b, m, e, h, rfl⟩⟩
  log _ := []
  log_mono _ := List.prefix_refl _

/-- An entry memory in which `real` gives the byte that each cell names.
    * `same`: cells with one real byte have one value.
    * `inj`: two addresses of one store are two bytes.
    * `frame`: no other cell names a byte of a frame object.
    * `space`: if two spaces with different stores can access one byte, LLVM says that they may alias. -/
structure Aliasing (real : Cell → Cell) (m : MemoryState) : Prop where
  same : ∀ c d, real c = real d → m.at c = m.at d
  inj : ∀ st a b, real (st, a) = real (st, b) → a = b
  frame : ∀ (c d : Cell), 16 ≤ c.1 → real c = real d → c = d
  space : ∀ n k a b, (Place.space n).store ≠ (Place.space k).store →
    real ((Place.space n).store, a) = real ((Place.space k).store, b) → 0 < m.access n a → 0 < m.access k b →
    spacesMayAlias n k = true

/-- A place of the list can access the cell. -/
def Reachable (L : List Place) (m : MemoryState) (c : Cell) : Prop := ∃ q ∈ L, q.store = c.1 ∧ 0 < m.access q.view c.2

/-- A coherent program has one name for each real byte that it can access. -/
theorem Reachable.unique {L : List Place} {real : Cell → Cell} {m : MemoryState} (co : coherent L = true) (al : Aliasing real m)
    {c d : Cell} (hc : Reachable L m c) (hd : Reachable L m d) (e : real c = real d) : c = d := by
  obtain ⟨q, hq, sq, aq⟩ := hc
  obtain ⟨r, hr, sr, ar⟩ := hd
  obtain ⟨st, a⟩ := c
  obtain ⟨st', b⟩ := d
  dsimp only at sq sr aq ar
  by_cases s : st = st'
  · subst s; rw [al.inj _ _ _ e]
  · cases q with
    | frame k _ => exact al.frame _ _ (by dsimp only; rw [← sq]; exact Nat.le_add_right _ _) e
    | space n =>
      cases r with
      | frame k _ => exact (al.frame _ _ (by dsimp only; rw [← sr]; exact Nat.le_add_right _ _) e.symm).symm
      | space k =>
        subst sq; subst sr
        have := coherent.separate co hq hr s
        rw [al.space n k a b s e aq ar] at this
        cases this

/-- The real memory `v` and the memory `m` of the model in two runs of one program from the entry memory `z`. -/
structure SameBytes (L : List Place) (real : Cell → Cell) (z v m : MemoryState) : Prop where
  perm : v.access = z.access
  perm' : m.access = z.access
  same : ∀ c d, real c = real d → v.at c = v.at d
  hit : ∀ c, Reachable L z c → v.at c = m.at c
  miss : ∀ c, ¬ Reachable L z c → m.at c = z.at c
  out : ∀ c, (∀ d, real d = real c → ¬ Reachable L z d) → v.at c = z.at c

theorem SameBytes.start {L : List Place} {real : Cell → Cell} {z : MemoryState} (al : Aliasing real z) : SameBytes L real z z z :=
  ⟨rfl, rfl, al.same, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem spread_self (real : Cell → Cell) (m : MemoryState) : m.spread real m = m := by
  simp [MemoryState.spread, spreadByte]

theorem SameBytes.store {L : List Place} {real : Cell → Cell} {z v m : MemoryState} (co : coherent L = true)
    (al : Aliasing real z) (t : SameBytes L real z v m) {w st at' n : Nat} (big : Bool) (x : Value w)
    (range : ∀ a, at' ≤ a → a < at' + n → Reachable L z (st, a)) :
    SameBytes L real z (v.spread real (v.store st at' n big x)) (m.store st at' n big x) := by
  have changed : ∀ c, (v.store st at' n big x).at c ≠ v.at c → Reachable L z c := by
    rintro ⟨s, a⟩ h
    by_cases g : s = st ∧ at' ≤ a ∧ a < at' + n
    · obtain ⟨rfl, lo, hi⟩ := g; exact range a lo hi
    · exact absurd (v.store_other big x g) h
  have both : ∀ c, v.at c = m.at c → (v.store st at' n big x).at c = (m.store st at' n big x).at c := by
    rintro ⟨s, a⟩ h
    simp only [MemoryState.at, MemoryState.store] at h ⊢
    split
    · rfl
    · exact h
  refine ⟨t.perm, t.perm', fun c d e => ?_, fun c r => ?_, fun c r => ?_, fun c far => ?_⟩
  · show spreadByte _ _ _ (real c) (v.at c) = spreadByte _ _ _ (real d) (v.at d)
    rw [e, t.same c d e]
  · rw [← both c (t.hit c r)]
    show spreadByte _ _ _ (real c) (v.at c) = _
    unfold spreadByte
    split
    · next h => rw [Reachable.unique co al (changed _ h.choose_spec.2) r h.choose_spec.1]
    · next h => exact (Classical.byContradiction fun no => h ⟨c, rfl, fun e => no e.symm⟩)
  · rw [← t.miss c r]
    obtain ⟨s, a⟩ := c
    exact m.store_other big x fun ⟨e, lo, hi⟩ => r (by cases e; exact range a lo hi)
  · rw [← t.out c far]
    show spreadByte _ _ _ (real c) (v.at c) = _
    unfold spreadByte
    split
    · next h => exact absurd (changed _ h.choose_spec.2) (far _ h.choose_spec.1)
    · rfl

/-- Equal registers, and memories that belong together. -/
def Together (L : List Place) (real : Cell → Cell) (z : MemoryState) : Option World → Option World → Prop
  | none, none => True
  | some x, some y => x.regs = y.regs ∧ SameBytes L real z x.mem y.mem
  | _, _ => False

theorem SameBytes.inst {L : List Place} {real : Cell → Cell} {z v m : MemoryState} (co : coherent L = true)
    (al : Aliasing real z) (t : SameBytes L real z v m) {i : MemoryInst} (ok : i.ok = true)
    (mem : ∀ q, i.place? = some q → q ∈ L) (s : Regs) (n : Nat) :
    Together L real z ((i.run ⟨s, v⟩ n).map fun y => ⟨y.regs, v.spread real y.mem⟩) (i.run ⟨s, m⟩ n) := by
  cases i with
  | pure i =>
    simp only [MemoryInst.run]
    cases i.run s n with
    | none => trivial
    | some r => exact ⟨rfl, by simpa only [spread_self] using t⟩
  | access e =>
    have same : v.access = m.access := t.perm.trans t.perm'.symm
    simp only [MemoryInst.run, MemoryEffect.run]
    cases c : e.cell s with
    | none => trivial
    | some a =>
      have al' : v.allows e.level e.place.view a e.size = m.allows e.level e.place.view a e.size := by
        unfold MemoryState.allows; rw [same]
      simp only [al']
      by_cases g : m.allows e.level e.place.view a e.size = true
      · have range : ∀ b, a ≤ b → b < a + e.size → Reachable L z (e.place.store, b) := by
          intro b lo hi
          have h := of_decide_eq_true (List.all_eq_true.1 g (b - a) (List.mem_range.2 (by omega)))
          rw [show a + (b - a) = b by omega, t.perm'] at h
          exact ⟨_, mem _ rfl, rfl, Nat.lt_of_lt_of_le (by unfold MemoryEffect.level; split <;> omega) h⟩
        simp only [g, ite_true]
        rcases MemoryEffect.supported_kind ok with k | k
        · simp only [k, Option.map_some, spread_self]
          refine ⟨?_, t⟩
          exact congrArg (s.set e.w e.reg) (MemoryState.load_congr fun i hi =>
            t.hit (e.place.store, a + i) (range _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)))
        · simp only [k, Option.map_some]
          exact ⟨rfl, t.store co al _ _ range⟩
      · simp only [g]; trivial

section Runs
variable {L : List Place} {real : Cell → Cell} {z : MemoryState} (co : coherent L = true) (al : Aliasing real z)
include co al

theorem RealRuns.model : ∀ {A : List MemoryInst} {s : Regs} {v m : MemoryState} {r : Option World},
    (∀ i ∈ A, i.ok = true ∧ ∀ q, i.place? = some q → q ∈ L) → SameBytes L real z v m → RealRuns real A ⟨s, v⟩ r →
    ∃ r', MemoryRuns A ⟨s, m⟩ r' ∧ Together L real z r r'
  | [], s, v, m, r, _, t, h => by cases h; exact ⟨_, .nil _, rfl, t⟩
  | i :: A, s, v, m, r, ok, t, h => by
    have step := t.inst co al (ok i (.head _)).1 (ok i (.head _)).2 s
    cases h with
    | @trap _ _ _ n e =>
      have g := step n
      rw [e] at g
      cases e' : i.run ⟨s, m⟩ n with
      | none => exact ⟨none, .trap e', trivial⟩
      | some y => rw [e'] at g; exact g.elim
    | @cons _ _ _ y n _ e rest =>
      have g := step n
      rw [e] at g
      cases e' : i.run ⟨s, m⟩ n with
      | none => rw [e'] at g; exact g.elim
      | some y' =>
        rw [e'] at g
        obtain ⟨r', h', q⟩ := RealRuns.model (fun j hj => ok j (.tail _ hj)) g.2 rest
        refine ⟨r', .cons e' ?_, q⟩
        have : y.regs = y'.regs := g.1
        rw [this] at h'
        exact h'

theorem RealRuns.of_model : ∀ {A : List MemoryInst} {s : Regs} {v m : MemoryState} {r' : Option World},
    (∀ i ∈ A, i.ok = true ∧ ∀ q, i.place? = some q → q ∈ L) → SameBytes L real z v m → MemoryRuns A ⟨s, m⟩ r' →
    ∃ r, RealRuns real A ⟨s, v⟩ r ∧ Together L real z r r'
  | [], s, v, m, r, _, t, h => by cases h; exact ⟨_, .nil _, rfl, t⟩
  | i :: A, s, v, m, r, ok, t, h => by
    have step := t.inst co al (ok i (.head _)).1 (ok i (.head _)).2 s
    cases h with
    | @trap _ _ _ n e =>
      have g := step n
      rw [e] at g
      cases e' : i.run ⟨s, v⟩ n with
      | none => exact ⟨none, .trap e', trivial⟩
      | some y => rw [e'] at g; exact g.elim
    | @cons _ _ _ y n _ e rest =>
      have g := step n
      rw [e] at g
      cases e' : i.run ⟨s, v⟩ n with
      | none => rw [e'] at g; exact g.elim
      | some y' =>
        rw [e'] at g
        obtain ⟨r', h', q⟩ := RealRuns.of_model (fun j hj => ok j (.tail _ hj)) g.2 rest
        refine ⟨r', .cons e' ?_, q⟩
        have : y'.regs = y.regs := g.1
        rw [← this] at h'
        exact h'

end Runs

/-- The results of one step in the real memory and in the model. -/
def StepTogether (L : List Place) (real : Cell → Cell) (z : MemoryState) :
    Step MemoryConfig MemoryObs → Step MemoryConfig MemoryObs → Prop
  | .undef, .undef => True
  | .done o, .done o' => o.seen = o'.seen ∧ SameBytes L real z o.mem o'.mem
  | .next c, .next c' => c.pc = c'.pc ∧ c.world.regs = c'.world.regs ∧ SameBytes L real z c.world.mem c'.world.mem
  | _, _ => False

theorem Together.close {L : List Place} {real : Cell → Cell} {z : MemoryState} (j : Jump) {r r' : Option World}
    (h : Together L real z r r') : StepTogether L real z (j.close r) (j.close r') := by
  cases r <;> cases r' <;> try first | trivial | exact h.elim
  obtain ⟨e, t⟩ := h
  simp only [Jump.close, e]
  split <;> simp_all [StepTogether]

/-- Two machines that make the same steps. -/
theorem lockstep {M N : NMachine Empty} {R : M.Obs → N.Obs → Prop} (V : M.State → N.State → Prop)
    (sim : ∀ s t, V s t → ∀ r, N.step t r → match r with
      | .undef => M.step s .undef
      | .done o' => ∃ o, M.step s (.done o) ∧ R o o'
      | .next t' => ∃ s', M.step s (.next s') ∧ V s' t')
    {s : M.State} {t : N.State} (v : V s t) : SetRefines R (M.behaviors s) (N.behaviors t) := by
  have none : ∀ l : List Empty, l = [] := fun l => by cases l with | nil => rfl | cons e _ => exact e.elim
  refine TargetSim.refines (Ms := M) (Mt := N) ⟨V, fun _ _ => 0, fun _ => (none _).trans (none _).symm, ?_⟩ v
  intro s t v
  by_cases u : N.step t .undef
  · exact .inl ⟨s, ⟨0, .refl _⟩, sim s t v _ u, (none _).trans (none _).symm⟩
  · refine .inr ⟨u, fun o' h => ?_, fun t' h => ?_⟩
    · obtain ⟨o, h, r⟩ := sim s t v _ h
      exact ⟨o, ⟨s, ⟨0, .refl _⟩, h, (none _).trans (none _).symm⟩, r⟩
    · obtain ⟨s', h, v'⟩ := sim s t v _ h
      exact ⟨1, s', .cons h (.refl _), v', .inl Nat.one_pos⟩

section Programs
variable (p : MemoryProgram) {real : Cell → Cell} {z : MemoryState} (al : Aliasing real z)

theorem MemoryProgram.known {b : MemoryBlock} (hb : b ∈ p.blocks) :
    ∀ i ∈ b.insts, i.ok = true ∧ ∀ q, i.place? = some q → q ∈ accessPlaces p.blocks := fun i hi =>
  ⟨List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 p.supported).1 b hb) i hi,
    fun _ e => List.mem_flatMap.2 ⟨b, hb, List.mem_filterMap.2 ⟨i, hi, e⟩⟩⟩

theorem MemoryProgram.coherent (p : MemoryProgram) : GMIR.coherent (accessPlaces p.blocks) = true :=
  (Bool.and_eq_true_iff.1 p.supported).2

include al

/-- The model has each behavior of the real memory. -/
theorem MemoryProgram.real_model (s : Regs) :
    SetRefines (fun o' o => o.seen = o'.seen ∧ SameBytes (accessPlaces p.blocks) real z o.mem o'.mem)
      (p.machine.behaviors (init (s, z))) ((p.realMachine real).behaviors (init (s, z))) := by
  refine lockstep (M := p.machine) (N := p.realMachine real)
    (fun c' c => StepTogether (accessPlaces p.blocks) real z (.next c) (.next c')) ?_ ⟨rfl, rfl, .start al⟩
  rintro ⟨pc, s, m⟩ ⟨pc', s', v⟩ ⟨e, e', t⟩ r h
  cases e; cases e'
  rcases h with ⟨e, rfl⟩ | ⟨b, w, e, h, rfl⟩
  · exact .inl ⟨e, rfl⟩
  · obtain ⟨w', h', q⟩ := h.model p.coherent al (p.known (List.mem_of_getElem? e)) t
    have q := q.close b.term
    have st : p.StepTo ⟨pc, s, m⟩ (b.term.close w') := .inr ⟨b, w', e, h', rfl⟩
    revert q st
    generalize b.term.close w = r
    generalize b.term.close w' = r'
    intro q st
    cases r <;> cases r' <;> first | exact q.elim | exact st | exact ⟨_, st, q⟩

/-- The real memory has each behavior of the model. -/
theorem MemoryProgram.model_real (s : Regs) :
    SetRefines (fun o o' => o.seen = o'.seen ∧ SameBytes (accessPlaces p.blocks) real z o.mem o'.mem)
      ((p.realMachine real).behaviors (init (s, z))) (p.machine.behaviors (init (s, z))) := by
  refine lockstep (M := p.realMachine real) (N := p.machine)
    (fun c c' => StepTogether (accessPlaces p.blocks) real z (.next c) (.next c')) ?_ ⟨rfl, rfl, .start al⟩
  rintro ⟨pc, s, v⟩ ⟨pc', s', m⟩ ⟨e, e', t⟩ r h
  cases e; cases e'
  rcases h with ⟨e, rfl⟩ | ⟨b, w, e, h, rfl⟩
  · exact .inl ⟨e, rfl⟩
  · obtain ⟨w', h', q⟩ := RealRuns.of_model p.coherent al (p.known (List.mem_of_getElem? e)) t h
    have q := q.close b.term
    have st : p.RealStep real ⟨pc, s, v⟩ (b.term.close w') := .inr ⟨b, w', e, h', rfl⟩
    revert q st
    generalize b.term.close w = r
    generalize b.term.close w' = r'
    intro q st
    cases r <;> cases r' <;> first | exact q.elim | exact st | exact ⟨_, st, q⟩

end Programs

/-- The bytes of two programs that can use different names for one real byte. -/
theorem SameBytes.permits {C : MemoryContract} {L K : List Place} {real : Cell → Cell} {z v m v' m' : MemoryState}
    (visible : C.hidden = []) (al : Aliasing real z) (t : SameBytes L real z v m) (t' : SameBytes K real z v' m')
    (h : C.policy.Permits m m') :
    C.policy.Permits v v' := by
  intro st a seen
  -- Each name of an observed byte is observed.
  have all : ∀ c, real c = real (st, a) → GMIR.Refines (m.at c) (m'.at c) := by
    intro c e
    refine h c.1 c.2 ?_
    show C.observes c.1 = true
    by_cases f : 16 ≤ c.1
    · rw [al.frame _ _ f e]; exact seen
    · simp [MemoryContract.observes, Nat.lt_of_not_le f, visible]
  show GMIR.Refines (v.at (st, a)) (v'.at (st, a))
  by_cases old : ∃ c, real c = real (st, a) ∧ Reachable L z c
  · obtain ⟨c, ec, rc⟩ := old
    have one : GMIR.Refines (v.at (st, a)) (m'.at c) := by
      rw [← t.same c _ ec, t.hit c rc]; exact all c ec
    by_cases both : Reachable K z c
    · rw [← t'.same c _ ec, t'.hit c both]; exact one
    · rw [t'.miss c both, al.same c _ ec] at one
      by_cases new : ∃ d, real d = real (st, a) ∧ Reachable K z d
      · obtain ⟨d, ed, rd⟩ := new
        rw [← t'.same d _ ed, t'.hit d rd]
        by_cases rd' : Reachable L z d
        · rw [← t.same d _ ed, t.hit d rd']; exact all d ed
        · refine one.trans ?_
          rw [← al.same d _ ed, ← t.miss d rd']; exact all d ed
      · rw [t'.out _ fun d e r => new ⟨d, e, r⟩]; exact one
  · have keep := t.out (st, a) fun d e r => old ⟨d, e, r⟩
    rw [keep]
    by_cases new : ∃ d, real d = real (st, a) ∧ Reachable K z d
    · obtain ⟨d, ed, rd⟩ := new
      rw [← t'.same d _ ed, t'.hit d rd, ← al.same d _ ed, ← t.miss d fun r => old ⟨d, ed, r⟩]
      exact all d ed
    · rw [t'.out _ fun d e r => new ⟨d, e, r⟩]; exact .refl _

/-- **A claim in the model is true in the real memory.** `real` can identify cells of flat memory with cells of local or
    private memory. The two programs can use different names for one byte. -/
theorem MemoryProgram.Refines.aliased {C : MemoryContract} {old new : MemoryProgram} (h : old.Refines C new)
    (visible : C.hidden = []) (real : Cell → Cell) (s : Regs) (z : MemoryState) (entry : C.Entry z) (al : Aliasing real z) :
    SetRefines (MemoryObsRefines C) ((old.realMachine real).behaviors (init (s, z)))
      ((new.realMachine real).behaviors (init (s, z))) := by
  refine SetRefines.trans (R' := fun (b : MemoryObs) (d : MemoryObs) => ∃ c, MemoryObsRefines C b c ∧
      d.seen = c.seen ∧ SameBytes (accessPlaces new.blocks) real z d.mem c.mem) ?_ (old.model_real al s)
    (SetRefines.trans (fun _ c _ x y => ⟨c, x, y⟩) (h (s, z) entry) (new.real_model al s))
  rintro a b d ⟨e, t⟩ ⟨c, ⟨seen, mem⟩, e', t'⟩
  exact ⟨by rw [e, e']; exact seen, t.permits visible al t' mem⟩

end GMIR
