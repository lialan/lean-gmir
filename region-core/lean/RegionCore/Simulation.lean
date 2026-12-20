/-!
Deterministic machines and the cut-point simulation theorem of Phase 2.

A machine takes one step to a next state, to a normal return with an
observation, or to `undef`. The two machines of a comparison can have
different state types. `refines_of_cuts` is the single composition theorem:
entry relation, one obligation for each pair of cut points and a rank for the
arcs on which the old side waits give `FunctionRefines`. Nothing in this file
knows about GMIR.
-/

namespace RegionCore

/-- The result of one step, or of a bounded run. -/
inductive Step (σ ο : Type) where
  | next (s : σ)
  | done (o : ο)
  | undef

structure Machine where
  State : Type
  Obs : Type
  step : State → Step State Obs

namespace Machine

variable (M : Machine)

/-- The result after at most `n` steps. `next` means the run has not finished. -/
def run : Nat → M.State → Step M.State M.Obs
  | 0, s => .next s
  | n+1, s =>
    match M.step s with
    | .next t => run n t
    | .done o => .done o
    | .undef => .undef

/-- The three results of an execution. Exactly one of them holds. -/
def Returns (s : M.State) (o : M.Obs) : Prop := ∃ n, M.run n s = .done o
def Undefined (s : M.State) : Prop := ∃ n, M.run n s = .undef
def Diverges (s : M.State) : Prop := ∀ n, ∃ t, M.run n s = .next t

/-- `t` is reached from `s` in zero or more steps. -/
def Reaches (s t : M.State) : Prop := ∃ n, M.run n s = .next t

variable {M}

@[simp] theorem run_zero (s : M.State) : M.run 0 s = .next s := rfl

theorem run_succ (n : Nat) (s : M.State) :
    M.run (n+1) s = match M.step s with
      | .next t => M.run n t
      | .done o => .done o
      | .undef => .undef := rfl

theorem run_add (m n : Nat) (s : M.State) :
    M.run (m+n) s = match M.run m s with
      | .next t => M.run n t
      | .done o => .done o
      | .undef => .undef := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, run_succ, run_succ]
    cases M.step s with
    | next t => exact ih t
    | done o => rfl
    | undef => rfl

theorem run_one (s : M.State) : M.run 1 s = M.step s := by
  rw [run_succ]; cases M.step s <;> rfl

theorem run_done_mono {m n : Nat} {s : M.State} {o : M.Obs}
    (h : M.run m s = .done o) (le : m ≤ n) : M.run n s = .done o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add, h]

theorem run_undef_mono {m n : Nat} {s : M.State}
    (h : M.run m s = .undef) (le : m ≤ n) : M.run n s = .undef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add, h]

/-- A prefix of a returning run that is still running leaves the rest of the run. -/
theorem run_rest {k n : Nat} {s t : M.State} {o : M.Obs}
    (hn : M.run n s = .done o) (hk : M.run k s = .next t) :
    k ≤ n ∧ M.run (n-k) t = .done o := by
  have le : k ≤ n := by
    apply Nat.le_of_not_lt
    intro lt
    have := run_done_mono hn (Nat.le_of_lt lt)
    rw [hk] at this
    cases this
  refine ⟨le, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add, hk] at hn
  simpa using hn

theorem Reaches.refl (s : M.State) : M.Reaches s s := ⟨0, rfl⟩

theorem Reaches.trans {s t u : M.State} (a : M.Reaches s t) (b : M.Reaches t u) :
    M.Reaches s u := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  exact ⟨m+n, by rw [run_add, hm]; exact hn⟩

theorem Reaches.step {s t : M.State} (h : M.step s = .next t) : M.Reaches s t :=
  ⟨1, by rw [run_one, h]⟩

theorem Returns.of_reaches {s t : M.State} {o : M.Obs}
    (a : M.Reaches s t) (b : M.Returns t o) : M.Returns s o := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  exact ⟨m+n, by rw [run_add, hm]; exact hn⟩

theorem Returns.of_step {s : M.State} {o : M.Obs} (h : M.step s = .done o) : M.Returns s o :=
  ⟨1, by rw [run_one, h]⟩

/-- A machine is deterministic: a run has one observation. -/
theorem Returns.unique {s : M.State} {o o' : M.Obs}
    (a : M.Returns s o) (b : M.Returns s o') : o = o' := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  have h1 := run_done_mono hm (Nat.le_max_left m n)
  have h2 := run_done_mono hn (Nat.le_max_right m n)
  rw [h1] at h2
  cases h2
  rfl

theorem not_returns_of_undefined {s : M.State} {o : M.Obs}
    (a : M.Undefined s) : ¬ M.Returns s o := by
  intro b
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  have h1 := run_undef_mono hm (Nat.le_max_left m n)
  have h2 := run_done_mono hn (Nat.le_max_right m n)
  rw [h1] at h2
  cases h2

theorem not_returns_of_diverges {s : M.State} {o : M.Obs}
    (a : M.Diverges s) : ¬ M.Returns s o := by
  intro ⟨n, hn⟩
  obtain ⟨t, ht⟩ := a n
  rw [hn] at ht
  cases ht

/-- Every execution has one of the three results. -/
theorem trichotomy (s : M.State) : (∃ o, M.Returns s o) ∨ M.Undefined s ∨ M.Diverges s := by
  by_cases d : M.Diverges s
  · exact .inr (.inr d)
  · have : ∃ n, ∀ t, M.run n s ≠ .next t := by
      apply Classical.byContradiction
      intro h
      apply d
      intro n
      apply Classical.byContradiction
      intro g
      exact h ⟨n, fun t e => g ⟨t, e⟩⟩
    obtain ⟨n, hn⟩ := this
    cases e : M.run n s with
    | next t => exact absurd e (hn t)
    | done o => exact .inl ⟨o, n, e⟩
    | undef => exact .inr (.inl ⟨n, e⟩)

end Machine

open Machine

/-- The return clause `source_returns_implies_target_returns`. `init` maps one
    external input to the two entry states. This is a proof step, not the
    contract: the contract is `BehaviorRefines` in `Behavior.lean`, and
    `behaviorRefines_iff` states what this clause does not cover. -/
def FunctionRefines {I : Type} (Mo Mn : Machine) (io : I → Mo.State) (inw : I → Mn.State)
    (Admissible : I → Prop) (ObsRel : Mo.Obs → Mn.Obs → Prop) : Prop :=
  ∀ z, Admissible z → ∀ o, Mo.Returns (io z) o → ∃ o', Mn.Returns (inw z) o' ∧ ObsRel o o'

/-- The old program returns on each admissible input, and one such input exists. -/
def OldTotal {I : Type} (Mo : Machine) (io : I → Mo.State) (Admissible : I → Prop) : Prop :=
  (∃ z, Admissible z) ∧ ∀ z, Admissible z → ∃ o, Mo.Returns (io z) o

/-- The optional conclusion `total_on_admissible_inputs`. -/
def FunctionTotal {I : Type} (Mo Mn : Machine) (io : I → Mo.State) (inw : I → Mn.State)
    (Admissible : I → Prop) (ObsRel : Mo.Obs → Mn.Obs → Prop) : Prop :=
  OldTotal Mo io Admissible ∧ FunctionRefines Mo Mn io inw Admissible ObsRel

/-- With the optional conclusion both programs return on each admissible input. -/
theorem FunctionTotal.both_return {I : Type} {Mo Mn : Machine} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} {R : Mo.Obs → Mn.Obs → Prop}
    (h : FunctionTotal Mo Mn io inw A R) (z : I) (a : A z) :
    ∃ o o', Mo.Returns (io z) o ∧ Mn.Returns (inw z) o' ∧ R o o' := by
  obtain ⟨o, ho⟩ := h.1.2 z a
  obtain ⟨o', hn, r⟩ := h.2 z a o ho
  exact ⟨o, o', ho, hn, r⟩

/-- Function results of adjacent snapshot pairs join by transitivity. -/
theorem FunctionRefines.trans {I : Type} {Ma Mb Mc : Machine}
    {ia : I → Ma.State} {ib : I → Mb.State} {ic : I → Mc.State} {A : I → Prop}
    {R : Ma.Obs → Mb.Obs → Prop} {S : Mb.Obs → Mc.Obs → Prop} {T : Ma.Obs → Mc.Obs → Prop}
    (rs : ∀ a b c, R a b → S b c → T a c)
    (h : FunctionRefines Ma Mb ia ib A R) (g : FunctionRefines Mb Mc ib ic A S) :
    FunctionRefines Ma Mc ia ic A T := by
  intro z az o ho
  obtain ⟨o', ho', r⟩ := h z az o ho
  obtain ⟨o'', ho'', s⟩ := g z az o' ho'
  exact ⟨o'', ho'', rs _ _ _ r s⟩

/-- The obligation at one pair of cut points, driven by the old side.

    `V i so sn` is `ValidAt`: both sides are at cut pair `i` and its relation
    holds. If the old run from `so` returns, one of three arcs applies.
    * exit: the new side returns a related observation;
    * the old side takes a real leg of `k > 0` steps, the new side takes zero or
      more steps, and a cut pair is valid again (`Segment` with `Cover`);
    * the old side waits while the new side moves to a pair of lower rank.
    The rank is `Progress` for the arcs on which the old side waits: such arcs
    cannot form a cycle. -/
def CutObligation (Mo Mn : Machine) {ι : Type} (V : ι → Mo.State → Mn.State → Prop)
    (rank : ι → Nat) (ObsRel : Mo.Obs → Mn.Obs → Prop) : Prop :=
  ∀ i so sn, V i so sn → ∀ n o, Mo.run n so = .done o →
    (∃ o', Mn.Returns sn o' ∧ ObsRel o o') ∨
    (∃ k to tn i', 0 < k ∧ Mo.run k so = .next to ∧ Mn.Reaches sn tn ∧ V i' to tn) ∨
    (∃ tn i', Mn.Reaches sn tn ∧ rank i' < rank i ∧ V i' so tn)

/-- The composition theorem for the default conclusion. The induction is on the
    number of old steps, then on the rank. No relation between both sides'
    step counts and no termination measure are needed. -/
theorem returns_of_cuts {Mo Mn : Machine} {ι : Type} {V : ι → Mo.State → Mn.State → Prop}
    {rank : ι → Nat} {ObsRel : Mo.Obs → Mn.Obs → Prop}
    (H : CutObligation Mo Mn V rank ObsRel) :
    ∀ i so sn, V i so sn → ∀ o, Mo.Returns so o → ∃ o', Mn.Returns sn o' ∧ ObsRel o o' := by
  suffices h : ∀ n r i so sn, rank i = r → V i so sn → ∀ o, Mo.run n so = .done o →
      ∃ o', Mn.Returns sn o' ∧ ObsRel o o' by
    intro i so sn v o ⟨n, hn⟩
    exact h n (rank i) i so sn rfl v o hn
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro r
    induction r using Nat.strongRecOn with
    | _ r ihr =>
      intro i so sn hr v o hn
      rcases H i so sn v n o hn with done | ⟨k, to, tn, i', kpos, hk, reach, v'⟩ |
          ⟨tn, i', reach, lt, v'⟩
      · exact done
      · obtain ⟨_, rest⟩ := run_rest hn hk
        have lt : n - k < n := by
          have := (run_rest hn hk).1
          omega
        obtain ⟨o', ret, rel⟩ := ihn (n-k) lt (rank i') i' to tn rfl v' o rest
        exact ⟨o', Returns.of_reaches reach ret, rel⟩
      · obtain ⟨o', ret, rel⟩ := ihr (rank i') (hr ▸ lt) i' so tn rfl v' o hn
        exact ⟨o', Returns.of_reaches reach ret, rel⟩

/-- `FunctionRefines` from the entry relation and the cut obligations. -/
theorem functionRefines_of_cuts {I : Type} {Mo Mn : Machine} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} {ι : Type} {V : ι → Mo.State → Mn.State → Prop}
    {rank : ι → Nat} {ObsRel : Mo.Obs → Mn.Obs → Prop}
    (entry : ∀ z, A z → ∃ i, V i (io z) (inw z))
    (H : CutObligation Mo Mn V rank ObsRel) : FunctionRefines Mo Mn io inw A ObsRel := by
  intro z az o ho
  obtain ⟨i, v⟩ := entry z az
  exact returns_of_cuts H i _ _ v o ho

/-- Lock step: each old step is matched by zero or more new steps. This is the
    form that block-aligned programs use. -/
theorem returns_of_lockstep {Mo Mn : Machine} {R : Mo.State → Mn.State → Prop}
    {ObsRel : Mo.Obs → Mn.Obs → Prop}
    (H : ∀ so sn, R so sn →
      match Mo.step so with
      | .undef => True
      | .done o => ∃ o', Mn.Returns sn o' ∧ ObsRel o o'
      | .next to => ∃ tn, Mn.Reaches sn tn ∧ R to tn) :
    ∀ so sn, R so sn → ∀ o, Mo.Returns so o → ∃ o', Mn.Returns sn o' ∧ ObsRel o o' := by
  have cut : CutObligation Mo Mn (fun (_ : Unit) => R) (fun _ => 0) ObsRel := by
    intro _ so sn v n o hn
    have h := H so sn v
    cases n with
    | zero => cases hn
    | succ n =>
      rw [run_succ] at hn
      cases e : Mo.step so with
      | undef => rw [e] at hn; cases hn
      | done o1 =>
        rw [e] at hn h
        cases hn
        exact .inl h
      | next to =>
        rw [e] at h
        obtain ⟨tn, reach, r⟩ := h
        exact .inr (.inl ⟨1, to, tn, (), Nat.one_pos, by rw [run_one, e], reach, r⟩)
  exact returns_of_cuts cut ()

/-- Termination of one machine from a measure that decreases on each leg.
    `total_on_admissible_inputs` uses it for the old side only. -/
theorem returns_of_measure {M : Machine} (Inv : M.State → Prop) (μ : M.State → Nat)
    (H : ∀ s, Inv s → (∃ o, M.Returns s o) ∨
      ∃ k t, 0 < k ∧ M.run k s = .next t ∧ Inv t ∧ μ t < μ s) :
    ∀ s, Inv s → ∃ o, M.Returns s o := by
  suffices h : ∀ m s, μ s = m → Inv s → ∃ o, M.Returns s o from fun s i => h (μ s) s rfl i
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro s hm inv
    rcases H s inv with done | ⟨k, t, _, hk, invt, lt⟩
    · exact done
    · obtain ⟨o, ret⟩ := ih (μ t) (hm ▸ lt) t rfl invt
      exact ⟨o, Returns.of_reaches ⟨k, hk⟩ ret⟩

/-- A measure cannot prove that a machine with a self loop returns. -/
theorem diverges_of_self_loop {M : Machine} {s : M.State} (h : M.step s = .next s) :
    M.Diverges s := by
  intro n
  refine ⟨s, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, h]; exact ih

end RegionCore
