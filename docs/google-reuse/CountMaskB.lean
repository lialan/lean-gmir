/-!
# Task 2.0, decomposition B: `count_mask` in the Google style

This file is self-contained. It imports only the Lean prelude (`Init`). It does
not import Mathlib, Std or any module of the lean-gmir repository.

Decomposition B has three layers.

1. One semantic summary for each side (`LoopSummary`). Each summary describes
   the old loop or the new loop alone: the exit test, the returned value, and
   the state after one body iteration (header to header).
2. A relational block simulation `RelBlockSim` and a well-founded loop rule
   `relBlockSim_wf_loop` (induction on a rank that falls on each iteration).
   Their shape follows `RelV4BlockSim`, `RelV4Step` and
   `relV4BlockSim_wf_loop` of google-deepmind/code-verification at commit
   d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979, file
   `arm64-semantics/Equivalence/Proofs/V4RelBridge.lean`, lines 548-723.
   This file re-writes that shape for deterministic abstract machines. It does
   not copy upstream code: there is no V4 IR, no `MemState`, no separation
   logic and no WP here.
3. `loop_of_summaries` composes the two summaries with the rule.

The machine, the observation (`Eq` on `BitVec 32`), the header invariant
(`HdrEq`), the termination measure (`toNat k` at the header) and the negative
variants (mask 14, initial value 1, counter that does not change) are the same
as test (a) of `tests/RegionLoop.lean`. The definitions of `Machine`, `run`,
`Returns`, `Reaches`, `FunctionRefines` and `FunctionTotal` are copies of
`region-core/lean/RegionCore/Simulation.lean`, so that the two main theorems
have the same statements as `countMask_refines` and `countMask_total`.
-/

namespace CountMaskB

/-! ## 1. The machine model (a copy of `RegionCore.Simulation`) -/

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

def run : Nat → M.State → Step M.State M.Obs
  | 0, s => .next s
  | n+1, s =>
    match M.step s with
    | .next t => run n t
    | .done o => .done o
    | .undef => .undef

def Returns (s : M.State) (o : M.Obs) : Prop := ∃ n, M.run n s = .done o
def Diverges (s : M.State) : Prop := ∀ n, ∃ t, M.run n s = .next t
def Reaches (s t : M.State) : Prop := ∃ n, M.run n s = .next t

variable {M}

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
  | zero => simp [run]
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

theorem Returns.unique {s : M.State} {o o' : M.Obs}
    (a : M.Returns s o) (b : M.Returns s o') : o = o' := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  have h1 := run_done_mono hm (Nat.le_max_left m n)
  have h2 := run_done_mono hn (Nat.le_max_right m n)
  rw [h1] at h2
  cases h2
  rfl

theorem not_returns_of_diverges {s : M.State} {o : M.Obs}
    (a : M.Diverges s) : ¬ M.Returns s o := by
  intro ⟨n, hn⟩
  obtain ⟨t, ht⟩ := a n
  rw [hn] at ht
  cases ht

theorem diverges_of_invariant (P : M.State → Prop)
    (H : ∀ s, P s → ∃ t, M.step s = .next t ∧ P t) : ∀ s, P s → M.Diverges s := by
  intro s ps n
  induction n generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, pt⟩ := H s ps
    rw [run_succ, ht]
    exact ih t pt

end Machine

open Machine

/-- The default conclusion (copy of `RegionCore.FunctionRefines`). -/
def FunctionRefines {I : Type} (Mo Mn : Machine) (io : I → Mo.State) (inw : I → Mn.State)
    (Admissible : I → Prop) (ObsRel : Mo.Obs → Mn.Obs → Prop) : Prop :=
  ∀ z, Admissible z → ∀ o, Mo.Returns (io z) o → ∃ o', Mn.Returns (inw z) o' ∧ ObsRel o o'

def OldTotal {I : Type} (Mo : Machine) (io : I → Mo.State) (Admissible : I → Prop) : Prop :=
  (∃ z, Admissible z) ∧ ∀ z, Admissible z → ∃ o, Mo.Returns (io z) o

/-- The optional conclusion (copy of `RegionCore.FunctionTotal`). -/
def FunctionTotal {I : Type} (Mo Mn : Machine) (io : I → Mo.State) (inw : I → Mn.State)
    (Admissible : I → Prop) (ObsRel : Mo.Obs → Mn.Obs → Prop) : Prop :=
  OldTotal Mo io Admissible ∧ FunctionRefines Mo Mn io inw Admissible ObsRel

/-! ## 2. Google-style relational simulation and well-founded loop rule -/

/-- Analogue of `RelV4BlockSim`: from each related pair the old side returns
    some `o` (upstream: `∃ retsA memA', V4BlockBigStep ...`) and the new side
    returns a related `o'` (upstream: total-correctness `wpBlockTerm` with the
    relational postcondition). -/
def RelBlockSim (Mo Mn : Machine) (Rin : Mo.State → Mn.State → Prop)
    (Rout : Mo.Obs → Mn.Obs → Prop) : Prop :=
  ∀ so sn, Rin so sn → ∃ o, Mo.Returns so o ∧ ∃ o', Mn.Returns sn o' ∧ Rout o o'

/-- Analogue of `RelV4Step`: zero or more old steps (upstream: `V4BlockReach`)
    and a new-side transition that transports the result back (upstream: WP
    entailment; for a deterministic machine `Reaches` gives it). -/
def RelStep (Mo Mn : Machine) (so so' : Mo.State) (sn sn' : Mn.State) : Prop :=
  Mo.Reaches so so' ∧ Mn.Reaches sn sn'

/-- Analogue of `relV4BlockSim_wf_loop`: well-founded induction on the rank `a`.
    Each step either finishes both sides, or makes one coupled iteration to a
    pair with a smaller rank. -/
theorem relBlockSim_wf_loop {Mo Mn : Machine} {Rout : Mo.Obs → Mn.Obs → Prop}
    {α : Type} {lt : α → α → Prop} (hwf : WellFounded lt)
    (Inv : α → Mo.State → Mn.State → Prop)
    (hStep : ∀ a so sn, Inv a so sn →
      (∃ o, Mo.Returns so o ∧ ∃ o', Mn.Returns sn o' ∧ Rout o o') ∨
      (∃ b so' sn', lt b a ∧ Inv b so' sn' ∧ RelStep Mo Mn so so' sn sn')) :
    RelBlockSim Mo Mn (fun so sn => ∃ a, Inv a so sn) Rout := by
  have key : ∀ a so sn, Inv a so sn →
      ∃ o, Mo.Returns so o ∧ ∃ o', Mn.Returns sn o' ∧ Rout o o' := by
    intro a
    induction a using hwf.induction with
    | h a ih =>
      intro so sn hInv
      rcases hStep a so sn hInv with hExit | ⟨b, so', sn', hlt, hInv', ro, rn⟩
      · exact hExit
      · obtain ⟨o, ret, o', ret', r⟩ := ih b hlt so' sn' hInv'
        exact ⟨o, Returns.of_reaches ro ret, o', Returns.of_reaches rn ret', r⟩
  intro so sn ⟨a, hInv⟩
  exact key a so sn hInv

/-! ## 3. One semantic summary for each side -/

/-- The summary of one loop on one machine, from its header. -/
structure LoopSummary (M : Machine) where
  /-- The state is at the loop header. -/
  At : M.State → Prop
  /-- The exit test at the header. -/
  exitCond : M.State → Prop
  /-- The observation on exit. -/
  out : M.State → M.Obs
  /-- The header state after one body iteration. -/
  next : M.State → M.State
  exit_ok : ∀ s, At s → exitCond s → M.Returns s (out s)
  body_ok : ∀ s, At s → ¬ exitCond s → M.Reaches s (next s) ∧ At (next s)

/-- Compose two summaries with the well-founded loop rule. The relational
    obligations only talk about the summaries, not about the machines. -/
theorem loop_of_summaries {Mo Mn : Machine} {Rout : Mo.Obs → Mn.Obs → Prop}
    (So : LoopSummary Mo) (Sn : LoopSummary Mn) (R : Mo.State → Mn.State → Prop)
    (rank : Mo.State → Nat)
    (hAt : ∀ so sn, R so sn → So.At so ∧ Sn.At sn)
    (hExit : ∀ so sn, R so sn → (So.exitCond so ↔ Sn.exitCond sn))
    (hOut : ∀ so sn, R so sn → So.exitCond so → Rout (So.out so) (Sn.out sn))
    (hNext : ∀ so sn, R so sn → ¬ So.exitCond so → R (So.next so) (Sn.next sn))
    (hRank : ∀ so sn, R so sn → ¬ So.exitCond so → rank (So.next so) < rank so) :
    RelBlockSim Mo Mn R Rout := by
  have h := relBlockSim_wf_loop (Mo := Mo) (Mn := Mn) (Rout := Rout) Nat.lt_wfRel.wf
    (fun a so sn => R so sn ∧ rank so = a) (by
      intro a so sn ⟨r, ha⟩
      obtain ⟨ao, an⟩ := hAt so sn r
      by_cases e : So.exitCond so
      · exact .inl ⟨So.out so, So.exit_ok so ao e, Sn.out sn,
          Sn.exit_ok sn an ((hExit so sn r).1 e), hOut so sn r e⟩
      · have en : ¬ Sn.exitCond sn := fun h => e ((hExit so sn r).2 h)
        refine .inr ⟨rank (So.next so), So.next so, Sn.next sn, ?_, ⟨hNext so sn r e, rfl⟩,
          (So.body_ok so ao e).1, (Sn.body_ok sn an en).1⟩
        exact ha ▸ hRank so sn r e)
  intro so sn r
  exact h so sn ⟨rank so, r, rfl⟩

/-! ## 4. `count_mask`: the same machines as test (a) of `tests/RegionLoop.lean` -/

abbrev W := BitVec 32

inductive Pc
  | pre
  | hdr
  | body
  deriving DecidableEq

structure LS where
  pc : Pc
  k : W
  a : W

abbrev countLoop (a0 : W) (upd : W → W → W) (dec : W → W) : Machine where
  State := LS
  Obs := W
  step s := match s.pc with
    | .pre => .next ⟨.hdr, s.k, a0⟩
    | .hdr => if s.k = 0#32 then .done s.a else .next ⟨.body, s.k, s.a⟩
    | .body => .next ⟨.hdr, dec s.k, upd s.k s.a⟩

abbrev oldA := countLoop 0#32 (fun k a => a + ((k &&& 255#32) &&& 15#32) + 0#32) (fun k => k - 1#32)
abbrev newA := countLoop 0#32 (fun k a => a + (k &&& 15#32)) (fun k => k + 0xffffffff#32)

def entry (n : W) : LS := ⟨.pre, n, 0#32⟩

/-- The header invariant of test (a). -/
def HdrEq (so sn : LS) : Prop := so.pc = .hdr ∧ sn.pc = .hdr ∧ so.k = sn.k ∧ so.a = sn.a

/-! ### Value lemmas (the same facts as in test (a)) -/

theorem mask_fold (k : W) : (k &&& 255#32) &&& 15#32 = k &&& 15#32 := by
  rw [BitVec.and_assoc]; rfl

theorem sub_one_eq (k : W) : k - 1#32 = k + 0xffffffff#32 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem toNat_ne_zero {k : W} (h : k ≠ 0#32) : k.toNat ≠ 0 :=
  fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))

theorem toNat_sub_one {k : W} (h : k ≠ 0#32) : (k - 1#32).toNat = k.toNat - 1 := by
  have := toNat_ne_zero h
  have := k.isLt
  rw [BitVec.toNat_sub]
  simp
  omega

/-! ### The two summaries. Each one is proved on one machine only. -/

/-- Summary of the old loop: `(k, a) ↦ (k - 1, a + ((k & 255) & 15) + 0)`. -/
def oldSum : LoopSummary oldA where
  At s := s.pc = .hdr
  exitCond s := s.k = 0#32
  out s := s.a
  next s := ⟨.hdr, s.k - 1#32, s.a + ((s.k &&& 255#32) &&& 15#32) + 0#32⟩
  exit_ok s h e := by
    obtain ⟨pc, k, a⟩ := s
    simp only at h e
    subst h e
    exact Returns.of_step (by simp)
  body_ok s h e := by
    obtain ⟨pc, k, a⟩ := s
    simp only at h e
    subst h
    exact ⟨⟨2, by simp [Machine.run, e]⟩, rfl⟩

/-- Summary of the new loop: `(k, a) ↦ (k + 0xffffffff, a + (k & 15))`. -/
def newSum : LoopSummary newA where
  At s := s.pc = .hdr
  exitCond s := s.k = 0#32
  out s := s.a
  next s := ⟨.hdr, s.k + 0xffffffff#32, s.a + (s.k &&& 15#32)⟩
  exit_ok s h e := by
    obtain ⟨pc, k, a⟩ := s
    simp only at h e
    subst h e
    exact Returns.of_step (by simp)
  body_ok s h e := by
    obtain ⟨pc, k, a⟩ := s
    simp only at h e
    subst h
    exact ⟨⟨2, by simp [Machine.run, e]⟩, rfl⟩

/-- The rank: `toNat k`, the same measure as `totalA` of test (a). -/
def rankA (s : LS) : Nat := s.k.toNat

/-- The relational core: from each pair of headers with `HdrEq`, both loops
    return equal values. -/
theorem countMask_rel : RelBlockSim oldA newA HdrEq Eq :=
  loop_of_summaries oldSum newSum HdrEq rankA
    (fun _ _ h => ⟨h.1, h.2.1⟩)
    (fun _ _ h => by
      show _ = _ ↔ _ = _
      rw [h.2.2.1])
    (fun _ _ h _ => h.2.2.2)
    (fun so sn h _ => by
      obtain ⟨_, _, hk, ha⟩ := h
      refine ⟨rfl, rfl, ?_, ?_⟩
      · show so.k - 1#32 = sn.k + 0xffffffff#32
        rw [hk, sub_one_eq]
      · show so.a + ((so.k &&& 255#32) &&& 15#32) + 0#32 = sn.a + (sn.k &&& 15#32)
        rw [hk, ha, mask_fold, BitVec.add_zero])
    (fun so _ _ e => by
      show (so.k - 1#32).toNat < so.k.toNat
      rw [toNat_sub_one e]
      have := toNat_ne_zero e
      omega)

/-- `init`: both preheaders reach the headers with `k = n`, `a = 0`. -/
theorem initA (n : W) : oldA.Reaches (entry n) ⟨.hdr, n, 0#32⟩ ∧
    newA.Reaches (entry n) ⟨.hdr, n, 0#32⟩ :=
  ⟨Reaches.step rfl, Reaches.step rfl⟩

/-- Default conclusion for `count_mask`, for every `n`. Same statement as
    `RegionLoopTest.countMask_refines`. -/
theorem countMask_refines :
    FunctionRefines oldA newA entry entry (fun _ => True) Eq := by
  intro n _ o ho
  obtain ⟨ro, rn⟩ := initA n
  obtain ⟨o1, r1, o', r', e⟩ := countMask_rel ⟨.hdr, n, 0#32⟩ ⟨.hdr, n, 0#32⟩ ⟨rfl, rfl, rfl, rfl⟩
  have : o = o1 := Returns.unique ho (Returns.of_reaches ro r1)
  exact ⟨o', Returns.of_reaches rn r', this ▸ e⟩

/-- Optional conclusion for `count_mask`. Same statement as
    `RegionLoopTest.countMask_total`. The old-side termination comes from the
    same rank `toNat k` through the loop rule. -/
theorem countMask_total :
    FunctionTotal oldA newA entry entry (fun _ => True) Eq := by
  refine ⟨⟨⟨0#32, trivial⟩, fun n _ => ?_⟩, countMask_refines⟩
  obtain ⟨ro, _⟩ := initA n
  obtain ⟨o1, r1, _⟩ := countMask_rel ⟨.hdr, n, 0#32⟩ ⟨.hdr, n, 0#32⟩ ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨o1, Returns.of_reaches ro r1⟩

/-- Reference outputs of section 6.2 for n = 0, 1, 2, 15, 16, 17. -/
example : oldA.run 60 (entry 0#32) = .done 0#32 := rfl
example : oldA.run 60 (entry 17#32) = .done 121#32 := rfl
example : newA.run 60 (entry 16#32) = .done 120#32 := rfl
example : newA.run 60 (entry 17#32) = .done 121#32 := rfl

/-! ## 5. Negative variants (the same as test (a) section d) -/

theorem not_refines_of_runs {I : Type} {Mo Mn : Machine} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} {z : I} (az : A z) {o : Mo.Obs} {o' : Mn.Obs}
    {R : Mo.Obs → Mn.Obs → Prop} (ro : Mo.Returns (io z) o) (rn : Mn.Returns (inw z) o')
    (bad : ¬ R o o') : ¬ FunctionRefines Mo Mn io inw A R := by
  intro h
  obtain ⟨o'', rn', r⟩ := h z az o ro
  rw [Returns.unique rn' rn] at r
  exact bad r

/-- Mask 14 instead of 15. -/
abbrev newMask14 := countLoop 0#32 (fun k a => a + (k &&& 14#32)) (fun k => k + 0xffffffff#32)

theorem mask14_fails : ¬ FunctionRefines oldA newMask14 entry entry (fun _ => True) Eq :=
  not_refines_of_runs (z := 1#32) trivial (o := 1#32) (o' := 0#32) ⟨10, rfl⟩ ⟨10, rfl⟩ (by decide)

/-- In decomposition B the mask-14 variant fails at the summary obligation
    `hNext`: the two summaries do not map `HdrEq` pairs to `HdrEq` pairs. -/
theorem mask14_summary_fails :
    ¬ ∀ k a : W, k ≠ 0#32 → a + ((k &&& 255#32) &&& 15#32) + 0#32 = a + (k &&& 14#32) :=
  fun h => absurd (h 1#32 0#32 (by decide)) (by decide)

/-- The new accumulator starts at 1. -/
abbrev newInit1 := countLoop 1#32 (fun k a => a + (k &&& 15#32)) (fun k => k + 0xffffffff#32)

theorem init1_fails : ¬ FunctionRefines oldA newInit1 entry entry (fun _ => True) Eq :=
  not_refines_of_runs (z := 0#32) trivial (o := 0#32) (o' := 1#32) ⟨10, rfl⟩ ⟨10, rfl⟩ (by decide)

/-- The new counter never changes. -/
abbrev newStuck := countLoop 0#32 (fun k a => a + (k &&& 15#32)) (fun k => k)

theorem stuck_diverges : newStuck.Diverges (entry 1#32) := by
  refine diverges_of_invariant (M := newStuck) (fun s => s.k = 1#32) ?_ _ rfl
  intro ⟨pc, k, a⟩ h
  simp only at h
  subst h
  cases pc
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨⟨.body, 1#32, a⟩, by simp, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem stuck_fails : ¬ FunctionRefines oldA newStuck entry entry (fun _ => True) Eq := by
  intro h
  obtain ⟨_, ret, _⟩ := h 1#32 trivial 1#32 ⟨10, rfl⟩
  exact not_returns_of_diverges stuck_diverges ret

/-- In decomposition B the stuck variant has no relational simulation from the
    header pair with `k = 1`: the rule would give a new-side return. -/
theorem stuck_no_relBlockSim : ¬ RelBlockSim oldA newStuck HdrEq Eq := by
  intro h
  obtain ⟨_, _, _, ret, _⟩ := h ⟨.hdr, 1#32, 0#32⟩ ⟨.hdr, 1#32, 0#32⟩ ⟨rfl, rfl, rfl, rfl⟩
  have d : newStuck.Diverges ⟨.hdr, 1#32, 0#32⟩ := by
    refine diverges_of_invariant (M := newStuck) (fun s => s.k = 1#32) ?_ _ rfl
    intro ⟨pc, k, a⟩ h
    simp only at h
    subst h
    cases pc
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨⟨.body, 1#32, a⟩, by simp, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  exact not_returns_of_diverges d ret

/-- The rule rejects a rank that does not fall: with `next = id` on `k`, the
    `hRank` obligation is false at `k = 1`. -/
theorem stuck_rank_fails : ¬ ∀ k : W, k ≠ 0#32 → k.toNat < k.toNat :=
  fun h => Nat.lt_irrefl _ (h 1#32 (by decide))

-- The `hNext` obligation of the mask-14 variant at `k = 1`, `a = 0` is false:
-- the kernel evaluates both sides and `decide` reports the failure.
/--
error: Tactic `decide` proved that the proposition
  1#32 &&& 255#32 &&& 15#32 = 1#32 &&& 14#32
is false
-/
#guard_msgs in
example : (1#32 &&& 255#32) &&& 15#32 = 1#32 &&& 14#32 := by decide

end CountMaskB

#print axioms CountMaskB.relBlockSim_wf_loop
#print axioms CountMaskB.loop_of_summaries
#print axioms CountMaskB.countMask_rel
#print axioms CountMaskB.countMask_refines
#print axioms CountMaskB.countMask_total
#print axioms CountMaskB.mask14_fails
#print axioms CountMaskB.mask14_summary_fails
#print axioms CountMaskB.init1_fails
#print axioms CountMaskB.stuck_fails
#print axioms CountMaskB.stuck_no_relBlockSim
#print axioms CountMaskB.stuck_rank_fails
