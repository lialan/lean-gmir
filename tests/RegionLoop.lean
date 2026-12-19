import RegionCore.Simulation
import RegionCore.Loop
import RegionCore.Alignment

/-!
Abstract-machine tests for the loop rule and the phased alignment of plan 02.

* a. `count_mask` with a 1-to-1 loop (section 6.2), by `LoopProof`.
* b. the fused 2-to-1 shape (section 6.4, S05), with the phases `sync` and
  `half`, and again with one cut and an old leg of two iterations.
* c. the Phase 1 handwritten shape of `region-core/tests/test_phases.py`
  (RD04), with the cut pairs `P`, `H`, `half`, `tail`, `X`.
* d. negative variants and the S22 regressions for the optional conclusion.

All proofs are universal over the 32-bit input `n`. The machines take one
basic block per step. Literals are written as `0#32` so that `simp` sees the
same normal form in the machines and in the hypotheses.
-/

namespace RegionLoopTest

open RegionCore RegionCore.Machine

abbrev W := BitVec 32

/-! ## Shared lemmas -/

theorem run_next {M : Machine} {n : Nat} {s t : M.State} (h : M.step s = .next t) :
    M.run (n+1) s = M.run n t := by
  rw [run_succ, h]

theorem toNat_ne_zero {k : W} (h : k ≠ 0#32) : k.toNat ≠ 0 :=
  fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))

theorem toNat_sub_one {k : W} (h : k ≠ 0#32) : (k - 1#32).toNat = k.toNat - 1 := by
  have := toNat_ne_zero h
  have := k.isLt
  rw [BitVec.toNat_sub]
  simp
  omega

/-- `body`: the two masks of `count_mask` give the same value. -/
theorem mask_fold (k : W) : (k &&& 255#32) &&& 15#32 = k &&& 15#32 := by
  rw [BitVec.and_assoc]; rfl

/-- `backedge`: `G_SUB k, 1` and `G_ADD k, -1` give the same counter. -/
theorem sub_one_eq (k : W) : k - 1#32 = k + 0xffffffff#32 := by
  rw [BitVec.sub_eq_add_neg]; rfl

/-- The same function is a refinement of itself. -/
theorem functionRefines_refl {I : Type} (M : Machine) (i : I → M.State) (A : I → Prop) :
    FunctionRefines M M i i A Eq :=
  fun _ _ o ho => ⟨o, ho, rfl⟩

/-! ## a. `count_mask`, one old iteration for one new iteration -/

inductive Pc
  | pre
  | hdr
  | body
  deriving DecidableEq

structure LS where
  pc : Pc
  k : W
  a : W

/-- A counting loop. The preheader sets `a := a0`, the header returns `a`
    when `k = 0`, the body applies `upd` to `a` and `dec` to `k`. -/
abbrev countLoop (a0 : W) (upd : W → W → W) (dec : W → W) : Machine where
  State := LS
  Obs := W
  step s := match s.pc with
    | .pre => .next ⟨.hdr, s.k, a0⟩
    | .hdr => if s.k = 0#32 then .done s.a else .next ⟨.body, s.k, s.a⟩
    | .body => .next ⟨.hdr, dec s.k, upd s.k s.a⟩

abbrev oldA := countLoop 0#32 (fun k a => a + ((k &&& 255#32) &&& 15#32) + 0#32) (fun k => k - 1#32)
abbrev newA := countLoop 0#32 (fun k a => a + (k &&& 15#32)) (fun k => k + 0xffffffff#32)

/-- The entry state for the input `n`. -/
def entry (n : W) : LS := ⟨.pre, n, 0#32⟩

/-- Both sides are at the header with equal `k` and `a`. -/
def HdrEq (so sn : LS) : Prop := so.pc = .hdr ∧ sn.pc = .hdr ∧ so.k = sn.k ∧ so.a = sn.a

theorem hdrEq_eq {so sn : LS} (h : HdrEq so sn) : ∃ k a, so = ⟨.hdr, k, a⟩ ∧ sn = ⟨.hdr, k, a⟩ := by
  obtain ⟨po, ko, ao⟩ := so
  obtain ⟨pn, kn, an⟩ := sn
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact ⟨_, _, rfl, rfl⟩

/-- The loop evidence of section 6.2. The abstract state has no values outside
    the loop, so the frame is the agreement of the control point. -/
def loopA : LoopProof oldA newA Eq where
  Inv := HdrEq
  Body so sn := so.pc = .body ∧ sn.pc = .body ∧ so.k = sn.k ∧ so.a = sn.a
  Latch so sn := so.pc = .hdr ∧ sn.pc = .hdr ∧ so.a = sn.a ∧
    ∃ k, so.k = k - 1#32 ∧ sn.k = k + 0xffffffff#32
  Post so sn := HdrEq so sn ∧ so.k = 0#32
  Frame so sn := so.pc = sn.pc
  bodyLen _ := 1
  guard so sn inv _ _ := by
    obtain ⟨k, a, rfl, rfl⟩ := hdrEq_eq inv
    by_cases hk : k = 0#32
    · exact .inl ⟨0, _, _, rfl, Reaches.refl _, ⟨rfl, rfl, rfl, rfl⟩, hk⟩
    · refine .inr ⟨1, ⟨.body, k, a⟩, ⟨.body, k, a⟩, ?_, Reaches.step ?_, rfl, rfl, rfl, rfl⟩
      · simp [Machine.run, hk]
      · simp [hk]
  body so sn b _ _ := by
    obtain ⟨po, k, a⟩ := so
    obtain ⟨pn, kn, an⟩ := sn
    obtain ⟨h1, h2, h3, h4⟩ := b
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    refine ⟨⟨.hdr, k - 1#32, a + ((k &&& 255#32) &&& 15#32) + 0#32⟩,
      ⟨.hdr, k + 0xffffffff#32, a + (k &&& 15#32)⟩, rfl, Reaches.step rfl, rfl, rfl, ?_, k, rfl, rfl⟩
    simp only [mask_fold, BitVec.add_zero]
  progress _ _ _ := Nat.one_pos
  backedge so sn l _ _ := by
    obtain ⟨po, ko, ao⟩ := so
    obtain ⟨pn, kn, an⟩ := sn
    obtain ⟨h1, h2, h3, k, h4, h5⟩ := l
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    exact ⟨0, _, _, rfl, Reaches.refl _, rfl, rfl, sub_one_eq k, rfl⟩
  frame _ _ p := p.1.1.trans p.1.2.1.symm
  exit so sn p _ o ret := by
    obtain ⟨k, a, rfl, rfl⟩ := hdrEq_eq p.1
    have hk : k = 0#32 := p.2
    subst hk
    have e : o = a := Returns.unique ret (Returns.of_step (by simp))
    exact ⟨a, Returns.of_step (by simp), e⟩

/-- `init`: both preheaders reach the headers with `k = n`, `a = 0`. -/
theorem initA (n : W) : ∃ so sn, oldA.Reaches (entry n) so ∧ newA.Reaches (entry n) sn ∧
    loopA.Inv so sn ∧ so.pc = .hdr :=
  ⟨⟨.hdr, n, 0#32⟩, ⟨.hdr, n, 0#32⟩, Reaches.step rfl, Reaches.step rfl,
    ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Default conclusion for `count_mask`, for every `n`. -/
theorem countMask_refines :
    FunctionRefines oldA newA entry entry (fun _ => True) Eq :=
  loopA.functionRefines fun n _ =>
    let ⟨so, sn, ro, rn, inv, _⟩ := initA n
    ⟨so, sn, ro, rn, inv⟩

/-- The old-side measure `toNat k` at the header. -/
def totalA : LoopTotal oldA where
  OldInv s := s.pc = .hdr
  μ s := s.k.toNat
  decrease s h := by
    obtain ⟨pc, k, a⟩ := s
    simp only at h
    subst h
    by_cases hk : k = 0#32
    · exact .inl ⟨a, Returns.of_step (by simp [hk])⟩
    · refine .inr ⟨2, ⟨.hdr, k - 1#32, a + ((k &&& 255#32) &&& 15#32) + 0#32⟩, by decide,
        by simp [Machine.run, hk], rfl, ?_⟩
      show (k - 1#32).toNat < k.toNat
      rw [toNat_sub_one hk]
      have := toNat_ne_zero hk
      omega

/-- Optional conclusion for `count_mask`. -/
theorem countMask_total :
    FunctionTotal oldA newA entry entry (fun _ => True) Eq :=
  loopA.functionTotal totalA ⟨0#32, trivial⟩ fun n _ => initA n

/-- Reference outputs of section 6.2 for n = 0, 1, 2, 15, 16, 17. -/
example : oldA.run 60 (entry 0#32) = .done 0#32 := rfl
example : oldA.run 60 (entry 1#32) = .done 1#32 := rfl
example : oldA.run 60 (entry 2#32) = .done 3#32 := rfl
example : oldA.run 60 (entry 15#32) = .done 120#32 := rfl
example : oldA.run 60 (entry 16#32) = .done 120#32 := rfl
example : oldA.run 60 (entry 17#32) = .done 121#32 := rfl
example : newA.run 60 (entry 0#32) = .done 0#32 := rfl
example : newA.run 60 (entry 1#32) = .done 1#32 := rfl
example : newA.run 60 (entry 2#32) = .done 3#32 := rfl
example : newA.run 60 (entry 15#32) = .done 120#32 := rfl
example : newA.run 60 (entry 16#32) = .done 120#32 := rfl
example : newA.run 60 (entry 17#32) = .done 121#32 := rfl

/-! ## b. The fused 2-to-1 shape of section 6.4 -/

abbrev KA := W × W

/-- One logical update `T(k,a) = (k-1, a + (k & 15))`. -/
def T (s : KA) : KA := (s.1 - 1#32, s.2 + (s.1 &&& 15#32))

/-- The old loop: one `T` per iteration. -/
abbrev oldB : Machine where
  State := KA
  Obs := W
  step s := if s.1 = 0#32 then .done s.2 else .next (T s)

/-- The fused loop: two `T` when `k ≥ 2`, one tail `T` when `k = 1`. -/
abbrev newB : Machine where
  State := KA
  Obs := W
  step s := if s.1 = 0#32 then .done s.2 else if s.1 < 2#32 then .next (T s) else .next (T (T s))

def entryB (n : W) : KA := (n, 0#32)

theorem two_le_of_not_lt {k : W} (h : ¬ k < 2#32) : 2 ≤ k.toNat := by
  rw [BitVec.lt_def] at h; simp at h; omega

theorem ne_zero_of_two_le {k : W} (h : 2 ≤ k.toNat) : k ≠ 0#32 := by
  intro e; subst e; simp at h

theorem not_lt_of_two_le {k : W} (h : 2 ≤ k.toNat) : ¬ k < 2#32 := by
  rw [BitVec.lt_def]; simp; omega

/-- At `half` the old counter `k - 1` is not zero. -/
theorem T_fst_ne_zero {s : KA} (h : 2 ≤ s.1.toNat) : (T s).1 ≠ 0#32 := by
  intro e
  have := toNat_sub_one (ne_zero_of_two_le h)
  simp only [T] at e
  rw [e] at this
  simp at this
  omega

/-- `T` lowers `toNat k` by one when `k ≠ 0`. -/
theorem T_toNat {s : KA} (h : s.1 ≠ 0#32) : (T s).1.toNat = s.1.toNat - 1 := toNat_sub_one h

inductive Phase
  | sync
  | half

/-- The cut relations. At `half` the old side has done one `T`; the new side
    has waited. -/
def VB : Phase → KA → KA → Prop
  | .sync, so, sn => so = sn
  | .half, so, sn => so = T sn ∧ 2 ≤ sn.1.toNat

theorem oldB_returns {s : KA} {o : W} (h : s.1 = 0#32) (ret : oldB.Returns s o) : o = s.2 :=
  Returns.unique ret (Returns.of_step (by simp [h]))

/-- The phased cut obligation. The old side moves on each arc, so the rank is
    constant. The guards at `sync` are `k = 0`, `k = 1` and `k ≥ 2`. -/
theorem cutB : CutObligation oldB newB VB (fun _ => 0) Eq := by
  intro i so sn v n o hn
  cases i with
  | sync =>
    have v : so = sn := v
    subst v
    by_cases hk : so.1 = 0#32
    · exact .inl ⟨so.2, Returns.of_step (by simp [hk]), oldB_returns hk ⟨n, hn⟩⟩
    · by_cases h2 : so.1 < 2#32
      · -- `k = 1`: the tail; both sides do one `T`.
        exact .inr (.inl ⟨1, T so, T so, .sync, Nat.one_pos, by simp [Machine.run, hk],
          Reaches.step (by simp [hk, h2]), rfl⟩)
      · -- `k ≥ 2`: the old side does one `T`, the new side waits.
        exact .inr (.inl ⟨1, T so, so, .half, Nat.one_pos, by simp [Machine.run, hk],
          Reaches.refl _, rfl, two_le_of_not_lt h2⟩)
  | half =>
    obtain ⟨e, h2⟩ := v
    subst e
    have h0 := T_fst_ne_zero h2
    exact .inr (.inl ⟨1, T (T sn), T (T sn), .sync, Nat.one_pos, by simp [Machine.run, h0],
      Reaches.step (by simp [ne_zero_of_two_le h2, not_lt_of_two_le h2]), rfl⟩)

/-- S05: default conclusion for the fused shape, for every `n`. -/
theorem fused_refines : FunctionRefines oldB newB entryB entryB (fun _ => True) Eq :=
  functionRefines_of_cuts (fun _ _ => ⟨.sync, rfl⟩) cutB

/-- The `stopHit=2` form: one cut; for `k ≥ 2` the old leg is two iterations. -/
theorem cutB_stopHit : CutObligation oldB newB (fun (_ : Unit) so sn => so = sn) (fun _ => 0) Eq := by
  intro _ so sn v n o hn
  subst v
  by_cases hk : so.1 = 0#32
  · exact .inl ⟨so.2, Returns.of_step (by simp [hk]), oldB_returns hk ⟨n, hn⟩⟩
  · by_cases h2 : so.1 < 2#32
    · exact .inr (.inl ⟨1, T so, T so, (), Nat.one_pos, by simp [Machine.run, hk],
        Reaches.step (by simp [hk, h2]), rfl⟩)
    · have h0 := T_fst_ne_zero (two_le_of_not_lt h2)
      exact .inr (.inl ⟨2, T (T so), T (T so), (), by decide, by simp [Machine.run, hk, h0],
        Reaches.step (by simp [hk, h2]), rfl⟩)

theorem fused_refines_stopHit : FunctionRefines oldB newB entryB entryB (fun _ => True) Eq :=
  functionRefines_of_cuts (fun _ _ => ⟨(), rfl⟩) cutB_stopHit

/-- The old side of the fused shape returns, by the measure `toNat k_old`. -/
theorem oldB_total (s : KA) : ∃ o, oldB.Returns s o := by
  refine returns_of_measure (M := oldB) (fun _ => True) (fun s => s.1.toNat) ?_ s trivial
  intro s _
  by_cases hk : s.1 = 0#32
  · exact .inl ⟨s.2, Returns.of_step (by simp [hk])⟩
  · refine .inr ⟨1, T s, Nat.one_pos, by simp [Machine.run, hk], trivial, ?_⟩
    show (T s).1.toNat < s.1.toNat
    rw [T_toNat hk]
    have := toNat_ne_zero hk
    omega

/-- S05: optional conclusion for the fused shape. -/
theorem fused_total : FunctionTotal oldB newB entryB entryB (fun _ => True) Eq :=
  ⟨⟨⟨0#32, trivial⟩, fun z _ => oldB_total (entryB z)⟩, fused_refines⟩

/-! The lexicographic measure `(toNat k_new, stage)` with `sync = 1`,
    `half = 0` decreases on each segment of `cutB`. -/

def stage : Phase → Nat
  | .sync => 1
  | .half => 0

def lexB (p : Phase) (sn : KA) : Nat × Nat := (sn.1.toNat, stage p)

abbrev LexLt : Nat × Nat → Nat × Nat → Prop := Prod.Lex (· < ·) (· < ·)

/-- `sync → half`: the new side waits, the stage drops. -/
theorem lex_sync_half (sn : KA) : LexLt (lexB .half sn) (lexB .sync sn) :=
  Prod.Lex.right _ (by decide)

/-- `half → sync`: the new counter drops by two, the stage may reset. -/
theorem lex_half_sync {sn : KA} (h : 2 ≤ sn.1.toNat) :
    LexLt (lexB .sync (T (T sn))) (lexB .half sn) := by
  apply Prod.Lex.left
  show (T (T sn)).1.toNat < sn.1.toNat
  rw [T_toNat (T_fst_ne_zero h), T_toNat (ne_zero_of_two_le h)]
  omega

/-- `sync → sync` on the tail: the new counter drops by one. -/
theorem lex_tail {sn : KA} (h : sn.1 ≠ 0#32) : LexLt (lexB .sync (T sn)) (lexB .sync sn) := by
  apply Prod.Lex.left
  show (T sn).1.toNat < sn.1.toNat
  rw [T_toNat h]
  have := toNat_ne_zero h
  omega

/-! ## c. The Phase 1 handwritten shape (`region-core/tests/test_phases.py`)

The body is `a + k` without a mask. The new side keeps the exit test between
the two copies of the body: block `B` tests `k - 1 = 0`. -/

inductive OPc
  | P
  | H
  | T
  | X
  deriving DecidableEq

inductive NPc
  | P
  | H
  | B
  | T
  | X
  deriving DecidableEq

structure OSt where
  pc : OPc
  k : W
  a : W

structure NSt where
  pc : NPc
  k : W
  a : W

abbrev oldC : Machine where
  State := OSt
  Obs := W
  step s := match s.pc with
    | .P => .next ⟨.H, s.k, 0#32⟩
    | .H => if s.k = 0#32 then .next ⟨.X, s.k, s.a⟩ else .next ⟨.T, s.k, s.a⟩
    | .T => .next ⟨.H, s.k - 1#32, s.a + s.k⟩
    | .X => .done s.a

abbrev newC : Machine where
  State := NSt
  Obs := W
  step s := match s.pc with
    | .P => .next ⟨.H, s.k, 0#32⟩
    | .H => if s.k = 0#32 then .next ⟨.X, s.k, s.a⟩ else .next ⟨.B, s.k, s.a⟩
    | .B => if s.k - 1#32 = 0#32 then .next ⟨.H, s.k - 1#32, s.a + s.k⟩
            else .next ⟨.T, s.k - 1#32, s.a + s.k⟩
    | .T => .next ⟨.H, s.k - 1#32, s.a + s.k⟩
    | .X => .done s.a

def entryOC (n : W) : OSt := ⟨.P, n, 0#32⟩
def entryNC (n : W) : NSt := ⟨.P, n, 0#32⟩

/-- Cut pair ids: `P = 0`, `H = 1`, `half = 2`, `tail = 3`, `X = 4`. -/
def VC : Nat → OSt → NSt → Prop
  | 0, so, sn => so.pc = .P ∧ sn.pc = .P ∧ so.k = sn.k
  | 1, so, sn => so.pc = .H ∧ sn.pc = .H ∧ so.k = sn.k ∧ so.a = sn.a
  | 2, so, sn => so.pc = .H ∧ sn.pc = .H ∧ so.k = sn.k - 1#32 ∧ so.a = sn.a + sn.k ∧
      sn.k ≠ 0#32 ∧ sn.k - 1#32 ≠ 0#32
  | 3, so, sn => so.pc = .H ∧ sn.pc = .B ∧ so.k = sn.k - 1#32 ∧ so.a = sn.a + sn.k ∧
      sn.k - 1#32 = 0#32
  | 4, so, sn => so.pc = .X ∧ sn.pc = .X ∧ so.a = sn.a
  | _, _, _ => False

/-- The arcs `P→H`, `H→X`, `H→half` (new waits), `half→H`, `H→tail`,
    `tail→H` (old waits). -/
def arcsC : List Arc :=
  [⟨0, 1, true, true⟩, ⟨1, 4, true, true⟩, ⟨1, 2, true, false⟩,
   ⟨2, 1, true, true⟩, ⟨1, 3, true, true⟩, ⟨3, 1, false, true⟩]

def rankOldC : Nat → Nat
  | 3 => 1
  | _ => 0

def rankNewC : Nat → Nat
  | 1 => 1
  | _ => 0

/-- `Progress` for the Phase 1 arc graph, checked by Lean. -/
theorem progressC : progressOK arcsC rankOldC rankNewC = true := by decide

/-- The enabling conditions of the three arcs that leave `H`. -/
def enHX (k : W) : Prop := k = 0#32
def enHhalf (k : W) : Prop := k ≠ 0#32 ∧ k - 1#32 ≠ 0#32
def enHtail (k : W) : Prop := k ≠ 0#32 ∧ k - 1#32 = 0#32

/-- The three conditions cover every counter. -/
theorem enH_cover (k : W) : enHX k ∨ enHhalf k ∨ enHtail k := by
  unfold enHX enHhalf enHtail
  by_cases h0 : k = 0#32
  · exact .inl h0
  · by_cases h1 : k - 1#32 = 0#32
    · exact .inr (.inr ⟨h0, h1⟩)
    · exact .inr (.inl ⟨h0, h1⟩)

/-- No two of the three conditions hold together. -/
theorem enH_disjoint (k : W) :
    ¬ (enHX k ∧ enHhalf k) ∧ ¬ (enHX k ∧ enHtail k) ∧ ¬ (enHhalf k ∧ enHtail k) := by
  unfold enHX enHhalf enHtail
  refine ⟨fun ⟨a, b, _⟩ => b a, fun ⟨a, b, _⟩ => b a, fun ⟨⟨_, b⟩, _, c⟩ => b c⟩

theorem oldLeg {so to : OSt} (k : Nat) (kpos : 0 < k) (h : oldC.run k so = .next to) :
    OldLeg oldC true so to := ⟨k, kpos, h⟩

/-- The cut obligation at each of the five cut pairs, arc by arc. -/
theorem arcsC_cover : ∀ i so sn, VC i so sn → ∀ n o, oldC.run n so = .done o →
    (∃ o', newC.Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcsC, a.src = i ∧ ArcLeg oldC newC VC a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, ko, ao⟩ := so
  obtain ⟨pn, kn, an⟩ := sn
  match i, v with
  | 0, ⟨h1, h2, h3⟩ =>
    simp only at h1 h2 h3
    subst h1 h2 ko
    -- `P→H`
    exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨.H, kn, 0#32⟩, ⟨.H, kn, 0#32⟩,
      oldLeg 1 Nat.one_pos rfl, Reaches.step rfl, rfl, rfl, rfl, rfl⟩
  | 1, ⟨h1, h2, h3, h4⟩ =>
    simp only at h1 h2 h3 h4
    subst h1 h2 ko ao
    rcases enH_cover kn with hx | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · -- `H→X`, enabled by `k = 0`
      have hx : kn = 0#32 := hx
      exact .inr ⟨⟨1, 4, true, true⟩, by decide, rfl, ⟨.X, kn, an⟩, ⟨.X, kn, an⟩,
        oldLeg 1 Nat.one_pos (by simp [Machine.run, hx]), Reaches.step (by simp [hx]),
        rfl, rfl, rfl⟩
    · -- `H→half`, enabled by `k ≠ 0 ∧ k - 1 ≠ 0`; the new side waits
      exact .inr ⟨⟨1, 2, true, false⟩, by decide, rfl, ⟨.H, kn - 1#32, an + kn⟩, ⟨.H, kn, an⟩,
        oldLeg 2 (by decide) (by simp [Machine.run, h0]), rfl,
        rfl, rfl, rfl, rfl, h0, h1⟩
    · -- `H→tail`, enabled by `k ≠ 0 ∧ k - 1 = 0`
      exact .inr ⟨⟨1, 3, true, true⟩, by decide, rfl, ⟨.H, kn - 1#32, an + kn⟩, ⟨.B, kn, an⟩,
        oldLeg 2 (by decide) (by simp [Machine.run, h0]), Reaches.step (by simp [h0]),
        rfl, rfl, rfl, rfl, h1⟩
  | 2, ⟨h1, h2, h3, h4, h5, h6⟩ =>
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4
    -- `half→H`: old `H,T`; new `H,B,T`
    exact .inr ⟨⟨2, 1, true, true⟩, by decide, rfl,
      ⟨.H, kn - 1#32 - 1#32, an + kn + (kn - 1#32)⟩, ⟨.H, kn - 1#32 - 1#32, an + kn + (kn - 1#32)⟩,
      oldLeg 2 (by decide) (by simp [Machine.run, h6]),
      ⟨3, by simp [Machine.run, h5, h6]⟩, rfl, rfl, rfl, rfl⟩
  | 3, ⟨h1, h2, h3, h4, h5⟩ =>
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4
    -- `tail→H`: the old side waits, the new side runs `B`
    exact .inr ⟨⟨3, 1, false, true⟩, by decide, rfl, ⟨.H, kn - 1#32, an + kn⟩,
      ⟨.H, kn - 1#32, an + kn⟩, rfl, Reaches.step (by simp [h5]), rfl, rfl, rfl, rfl⟩
  | 4, ⟨h1, h2, h3⟩ =>
    simp only at h1 h2 h3
    subst h1 h2 ao
    -- the exit `X`
    have e : o = an := Returns.unique ⟨n, hn⟩ (Returns.of_step rfl)
    exact .inl ⟨an, Returns.of_step rfl, e⟩

/-- RD04: default conclusion for the Phase 1 shape, for every `n`. -/
theorem phase1_refines : FunctionRefines oldC newC entryOC entryNC (fun _ => True) Eq :=
  functionRefines_of_cuts (fun _ _ => ⟨0, rfl, rfl, rfl⟩)
    (cutObligation_of_arcs progressC arcsC_cover)

example : oldC.run 80 (entryOC 17#32) = .done 153#32 := rfl
example : newC.run 80 (entryNC 17#32) = .done 153#32 := rfl

/-! ## d. Negative variants -/

/-- Mask 14 instead of 15: at `n = 1` the old side returns 1, the new side 0. -/
abbrev newMask14 := countLoop 0#32 (fun k a => a + (k &&& 14#32)) (fun k => k + 0xffffffff#32)

/-- A counter example: the old run returns `o`, the new run returns `o' ≠ o`. -/
theorem not_refines_of_runs {I : Type} {Mo Mn : Machine} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} {z : I} (az : A z) {o : Mo.Obs} {o' : Mn.Obs}
    {R : Mo.Obs → Mn.Obs → Prop} (ro : Mo.Returns (io z) o) (rn : Mn.Returns (inw z) o')
    (bad : ¬ R o o') : ¬ FunctionRefines Mo Mn io inw A R := by
  intro h
  obtain ⟨o'', rn', r⟩ := h z az o ro
  rw [Returns.unique rn' rn] at r
  exact bad r

theorem mask14_fails : ¬ FunctionRefines oldA newMask14 entry entry (fun _ => True) Eq :=
  not_refines_of_runs (z := 1#32) trivial (o := 1#32) (o' := 0#32) ⟨10, rfl⟩ ⟨10, rfl⟩ (by decide)

/-- The new accumulator starts at 1: at `n = 0` the outputs are 0 and 1. -/
abbrev newInit1 := countLoop 1#32 (fun k a => a + (k &&& 15#32)) (fun k => k + 0xffffffff#32)

theorem init1_fails : ¬ FunctionRefines oldA newInit1 entry entry (fun _ => True) Eq :=
  not_refines_of_runs (z := 0#32) trivial (o := 0#32) (o' := 1#32) ⟨10, rfl⟩ ⟨10, rfl⟩ (by decide)

/-- The fused loop without the tail: two `T` for each `k ≠ 0`. -/
abbrev newNoTail : Machine where
  State := KA
  Obs := W
  step s := if s.1 = 0#32 then .done s.2 else .next (T (T s))

/-- Two `T` keep an odd counter odd, so the loop without tail never exits from
    an odd counter. -/
theorem noTail_diverges_odd : ∀ s : KA, s.1.toNat % 2 = 1 → newNoTail.Diverges s := by
  apply diverges_of_invariant (M := newNoTail) (fun s => s.1.toNat % 2 = 1)
  intro s h
  have h0 : s.1 ≠ 0#32 := fun e => by rw [e] at h; simp at h
  refine ⟨T (T s), by simp [h0], ?_⟩
  show ((s.1 - 1#32) - 1#32).toNat % 2 = 1
  have := s.1.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  simp
  omega

/-- S05: dropping the tail makes `n = 1` fail. -/
theorem noTail_fails : ¬ FunctionRefines oldB newNoTail entryB entryB (fun _ => True) Eq := by
  intro h
  obtain ⟨_, ret, _⟩ := h 1#32 trivial 1#32 ⟨5, rfl⟩
  exact not_returns_of_diverges (noTail_diverges_odd (entryB 1#32) (by decide)) ret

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

/-- No measure proves that the stuck loop returns: `returns_of_measure`
    cannot be applied. -/
theorem stuck_no_measure : ¬ ∃ (Inv : LS → Prop) (μ : LS → Nat), Inv (entry 1#32) ∧
    ∀ s, Inv s → (∃ o, newStuck.Returns s o) ∨
      ∃ k t, 0 < k ∧ newStuck.run k s = .next t ∧ Inv t ∧ μ t < μ s := by
  intro ⟨Inv, μ, h0, H⟩
  obtain ⟨o, ret⟩ := returns_of_measure (M := newStuck) Inv μ H _ h0
  exact not_returns_of_diverges stuck_diverges ret

theorem stuck_fails : ¬ FunctionRefines oldA newStuck entry entry (fun _ => True) Eq := by
  intro h
  obtain ⟨_, ret, _⟩ := h 1#32 trivial 1#32 ⟨10, rfl⟩
  exact not_returns_of_diverges stuck_diverges ret

/-- S22: a pair whose two sides never return. -/
abbrev oldSpin : Machine where
  State := Unit
  Obs := W
  step _ := .next ()

abbrev newSpin : Machine where
  State := W
  Obs := W
  step k := .next (k + 1#32)

/-- The default conclusion holds, but only because the old side never returns. -/
theorem spin_refines_vacuous :
    FunctionRefines oldSpin newSpin (fun _ : W => ()) (fun n => n) (fun _ => True) Eq := by
  intro _ _ o ho
  exact absurd ho (not_returns_of_diverges (diverges_of_self_loop rfl))

/-- S22: the optional conclusion fails for the pair that never returns. -/
theorem spin_not_total :
    ¬ FunctionTotal oldSpin newSpin (fun _ : W => ()) (fun n => n) (fun _ => True) Eq := by
  intro ⟨⟨_, tot⟩, _⟩
  obtain ⟨o, ret⟩ := tot 0#32 trivial
  exact not_returns_of_diverges (diverges_of_self_loop rfl) ret

/-- S22: identical code gives the default conclusion without any proof work. -/
theorem stuck_refines_self :
    FunctionRefines newStuck newStuck entry entry (fun _ => True) Eq :=
  functionRefines_refl newStuck entry _

/-- S22: identical code still needs the old-side termination proof. -/
theorem stuck_self_not_total :
    ¬ FunctionTotal newStuck newStuck entry entry (fun _ => True) Eq := by
  intro ⟨⟨_, tot⟩, _⟩
  obtain ⟨o, ret⟩ := tot 1#32 trivial
  exact not_returns_of_diverges stuck_diverges ret

/-- An arc on which both sides wait is rejected, for any ranks. -/
theorem double_stay_rejected (r r' : Nat → Nat) :
    progressOK [⟨1, 2, false, false⟩] r r' = false := by
  simp [progressOK]

example : progressOK (arcsC ++ [⟨1, 1, false, false⟩]) rankOldC rankNewC = false := by decide

/-- Without a rank decrease, a cycle of old-wait arcs is rejected. -/
example : progressOK [⟨1, 3, true, true⟩, ⟨3, 1, false, true⟩] (fun _ => 0) rankNewC = false := by
  decide

end RegionLoopTest

#print axioms RegionLoopTest.countMask_refines
#print axioms RegionLoopTest.countMask_total
#print axioms RegionLoopTest.fused_refines
#print axioms RegionLoopTest.fused_refines_stopHit
#print axioms RegionLoopTest.fused_total
#print axioms RegionLoopTest.lex_half_sync
#print axioms RegionLoopTest.phase1_refines
#print axioms RegionLoopTest.progressC
#print axioms RegionLoopTest.mask14_fails
#print axioms RegionLoopTest.init1_fails
#print axioms RegionLoopTest.noTail_fails
#print axioms RegionLoopTest.stuck_no_measure
#print axioms RegionLoopTest.spin_refines_vacuous
#print axioms RegionLoopTest.spin_not_total
#print axioms RegionLoopTest.stuck_self_not_total
#print axioms RegionLoopTest.double_stay_rejected
#print axioms RegionCore.LoopProof.refines
#print axioms RegionCore.LoopProof.functionTotal
#print axioms RegionCore.no_old_wait_cycle
#print axioms RegionCore.no_new_wait_cycle
#print axioms RegionCore.cutObligation_of_arcs
