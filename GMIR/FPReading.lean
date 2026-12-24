import GMIR.FPRefute
import GMIR.InRange

/-!
Functions with a floating-point site and an operation that has a range (Phase 2.7, B2, B3 and B4).

`FPProgram.at` gives one `ChoiceProgram` for each `FPEnv`. The questions of GMIR/Reading.lean and
GMIR/ChoiceReading.lean are about integer instructions only, so an answer to them and the choice of the environment
do not depend on each other (`FPProgram.read_at`).

* `FPProgram.RefinesInRange` is the claim of a proof: for each environment and each answer the contract holds, and no
  execution of either side leaves the range.
* `FPProgram.RefutedInRange` is the claim of a refutation: for each environment of `FPProgram.Refuted`, in which a rewrite
  flag of one instruction alone permits nothing (`FPEnv.Idle`), the contract holds for no answer, and no execution of
  either side leaves the range. So only a poison operand can have more than one answer, and no answer helps.
-/

namespace GMIR
open RegionCore

/-! ## Programs -/

/-- One instruction with the answers `e` and `r`. A floating-point site has a result for all operands. -/
def FPInst.read (e : Bool) (r : Reading) : FPInst → FPInst
  | .base i => .base ((i.atEdge e).read r)
  | i => i

theorem FPInst.read_compile (env : FPEnv) (e : Bool) (r : Reading) (i : FPInst) :
    (i.read e r).compile env = ((i.compile env).atEdge e).read r := by cases i <;> rfl

theorem compileAll_read (env : FPEnv) (e : Bool) (r : Reading) (A : List FPInst) :
    compileAll env (A.map (FPInst.read e r)) =
      ((compileAll env A).map (ChoiceInst.atEdge e)).map (ChoiceInst.read r) := by
  simp only [compileAll, List.map_map]
  exact List.map_congr_left fun i _ => i.read_compile env e r

def FPBlock.read (e : Bool) (r : Reading) (b : FPBlock) : FPBlock := ⟨b.insts.map (FPInst.read e r), b.term⟩

theorem FPProgram.read_closed (p : FPProgram) (e : Bool) (r : Reading) :
    closedTerms ((p.blocks.map (FPBlock.read e r)).map FPBlock.term) = true := by
  rw [List.map_map]
  exact p.closed

theorem FPInst.direct_read (e : Bool) (r : Reading) (i : FPInst) : (i.read e r).direct = i.direct := by cases i <;> rfl

theorem FPProgram.read_direct (p : FPProgram) (e : Bool) (r : Reading) :
    (p.blocks.map (FPBlock.read e r)).all FPBlock.direct = true := by
  have same : FPBlock.direct ∘ FPBlock.read e r = FPBlock.direct := funext fun b => by
    simp only [Function.comp, FPBlock.direct, FPBlock.read, List.all_map]
    exact congrArg (b.insts.all ·) (funext fun i => i.direct_read e r)
  rw [List.all_map, same]
  exact p.direct

def FPProgram.read (p : FPProgram) (e : Bool) (r : Reading) : FPProgram :=
  ⟨p.blocks.map (FPBlock.read e r), p.read_closed e r, p.read_direct e r⟩

theorem FPProgram.read_at (p : FPProgram) (e : Bool) (r : Reading) (env : FPEnv) :
    (p.read e r).at env = (p.at env).read e r := by
  apply ChoiceProgram.ext
  simp only [FPProgram.at, FPProgram.read, ChoiceProgram.read, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, FPBlock.at, FPBlock.read, ChoiceBlock.read, compileAll_read]

/-! ## The claims -/

def FPProgram.RefinesInEach (old new : FPProgram) : Prop := ∀ env, (old.at env).RefinesInEach (new.at env)

/-- No execution leaves the range, for each environment. -/
def FPProgram.InRange (p : FPProgram) : Prop := ∀ env, (p.at env).InRange

/-- The claim of a proof. -/
def FPProgram.RefinesInRange (old new : FPProgram) : Prop := old.RefinesInEach new ∧ old.InRange ∧ new.InRange

/-- The claim of a refutation. -/
def FPProgram.RefutedInRange (old new : FPProgram) : Prop :=
  (∀ env : FPEnv, env.Idle → ¬ (old.at env).RefinesInSome (new.at env)) ∧ old.InRange ∧ new.InRange

theorem FPProgram.RefinesInRange.refines {old new : FPProgram} (h : old.RefinesInRange new) : old.Refines new :=
  fun env => ChoiceProgram.RefinesInEach.refines (h.1 env)

theorem FPProgram.RefutedInRange.not_refinesInRange {old new : FPProgram} (h : old.RefutedInRange new) :
    ¬ old.RefinesInRange new := fun g => h.1 .none FPEnv.none_idle ⟨false, ⟨false, false⟩, g.1 .none false ⟨false, false⟩⟩

theorem FPProgram.RefinesInEach.relabel {old new : FPProgram} {order inv : List Nat}
    (h : old.RefinesInEach new) (ok : new.relabelOK order inv = true) :
    old.RefinesInEach (new.relabel order inv ok) := by
  intro env
  have e : (new.relabel order inv ok).at env = (new.at env).relabel order inv (FPProgram.relabelOK_at ok env) :=
    ChoiceProgram.ext (relabelFP_at env new.blocks order inv)
  rw [e]
  exact ChoiceProgram.RefinesInEach.relabel (h env) _

theorem FPProgram.RefinesInEach.rename {old new : FPProgram} {N : Nat} {T : Shifts} {W : List (Nat × Nat)}
    {G : List Nat} (h : old.RefinesInEach new) (ok : renamingOK N T = true)
    (reads : old.readsOK ⟨N, W⟩ G = true) : old.RefinesInEach (new.rename (tableMap N T)) := by
  intro env
  have e : (new.rename (tableMap N T)).at env = (new.at env).rename (tableMap N T) := by
    refine ChoiceProgram.ext ?_
    simp only [FPProgram.at, FPProgram.rename, ChoiceProgram.rename, List.map_map]
    exact List.map_congr_left fun b _ => b.rename_at env _
  rw [e]
  exact ChoiceProgram.RefinesInEach.rename (h env) ok ((old.readsOK_at _ _ env).trans reads)

/-! ## Steps -/

/-- `FPSim` for each answer. -/
def FPEach (D : Rel) (F : List OldFact) (A B : List FPInst) (D' : Rel) (F' : List OldFact) : Prop :=
  ∀ e r, FPSim D F (A.map (FPInst.read e r)) (B.map (FPInst.read e r)) D' F'

theorem FPEach.nil (D : Rel) (F : List OldFact) : FPEach D F [] [] D F := fun _ _ => .nil D F

theorem FPEach.append {D D₁ D₂ : Rel} {F F₁ F₂ : List OldFact} {A B A' B' : List FPInst}
    (h : FPEach D F A B D₁ F₁) (g : FPEach D₁ F₁ A' B' D₂ F₂) : FPEach D F (A ++ A') (B ++ B') D₂ F₂ := fun e r => by
  rw [List.map_append, List.map_append]
  exact (h e r).append (g e r)

theorem FPEach.forget {D D' : Rel} {F F' : List OldFact} {A B : List FPInst} (h : FPEach D F A B D' F') :
    FPEach D F A B D' [] := fun e r => (h e r).forget

theorem ChoiceInst.read_def (e : Bool) (r : Reading) (i : ChoiceInst) : ((i.atEdge e).read r).def = i.def := by
  cases i <;> rfl

theorem FPInst.read_def (e : Bool) (r : Reading) (i : FPInst) : (i.read e r).def = i.def := by
  cases i with
  | base i => exact i.read_def e r
  | _ => rfl

theorem keepFacts_read (e : Bool) (r : Reading) (A : List FPInst) (F : List OldFact) :
    keepFacts (A.map (FPInst.read e r)) F = keepFacts A F := by
  have d : (A.map (FPInst.read e r)).map FPInst.def = A.map FPInst.def := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => i.read_def e r
  simp only [keepFacts, d]

/-- Each rule of `EachChoices` holds for instructions without a floating-point site. -/
theorem FPEach.base {D D' : Rel} {F : List OldFact} {A B : List ChoiceInst} (h : EachChoices D A B D') :
    FPEach D F (A.map .base) (B.map .base) D' (keepFacts (A.map .base) F) := fun e r => by
  have k : ∀ L : List ChoiceInst, (L.map FPInst.base).map (FPInst.read e r) =
      ((L.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r)).map FPInst.base := fun L => by
    simp only [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rw [← keepFacts_read e r, k A, k B]
  exact FPSim.base (h e r)

def FPInst.isSite : FPInst → Bool
  | .base _ => false
  | _ => true

/-- Floating-point sites only. No answer changes them. -/
theorem FPEach.sites {D D' : Rel} {F F' : List OldFact} {A B : List FPInst} (h : FPSim D F A B D' F')
    (ok : (A.all FPInst.isSite && B.all FPInst.isSite) = true) : FPEach D F A B D' F' := fun e r => by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  have same : ∀ {L : List FPInst}, (∀ i ∈ L, i.isSite = true) → L.map (FPInst.read e r) = L := fun all =>
    map_id_of fun i hi => by
      have s := all i hi
      cases i <;> first | rfl | cases s
  rw [same ok.1, same ok.2]
  exact h

/-! ## Functions -/

def FPEachBlock (Γ : Nat → Rel) (D : Rel) (o n : FPBlock) : Prop :=
  ∀ e r, FPBlockSim Γ D (o.read e r) (n.read e r)

theorem FPEachBlock.mk {Γ : Nat → Rel} {D D' : Rel} {F : List OldFact} {io inw : List FPInst} {xo xn : Jump}
    (sim : FPEach D [] io inw D' F) (term : termOK Γ D' xo xn = true) : FPEachBlock Γ D ⟨io, xo⟩ ⟨inw, xn⟩ :=
  fun e r => FPBlockSim.mk (sim e r) term

inductive FPEachBlocks (Γ : Nat → Rel) : Nat → List FPBlock → List FPBlock → Prop where
  | nil (i : Nat) : FPEachBlocks Γ i [] []
  | cons {i : Nat} {o n : FPBlock} {os ns : List FPBlock} :
    FPEachBlock Γ (Γ i) o n → FPEachBlocks Γ (i+1) os ns → FPEachBlocks Γ i (o :: os) (n :: ns)

theorem FPEachBlocks.read {Γ : Nat → Rel} {i : Nat} {os ns : List FPBlock} (h : FPEachBlocks Γ i os ns)
    (e : Bool) (r : Reading) : FPBlocksSim Γ i (os.map (FPBlock.read e r)) (ns.map (FPBlock.read e r)) := by
  induction h with
  | nil => exact .nil _
  | cons b _ ih => exact .cons (b e r) ih

/-- The function-level theorem for each environment and each answer. -/
theorem FPProgram.refinesInEach_of_blocks {old new : FPProgram} (Γ : Nat → Rel) (entry : (Γ 0).entryOK = true)
    (blocks : FPEachBlocks Γ 0 old.blocks new.blocks) : old.RefinesInEach new := fun env e r => by
  rw [← FPProgram.read_at, ← FPProgram.read_at]
  exact FPProgram.refines_of_blocks (old := old.read e r) (new := new.read e r) Γ entry (blocks.read e r) env

/-! ## The range -/

theorem rangeInsts_at (T : List (Nat × Nat)) (env : FPEnv) : ∀ (A : List FPInst) (F : List RangeFact),
    rangeInsts T (compileAll env A) F = rangeInsts T (compileAll .none A) F
  | [], _ => rfl
  | i :: A, F => by
    have ok : (i.compile env).rangeOK F = (i.compile .none).rangeOK F := by cases i <;> rfl
    have after : (i.compile env).after T F = (i.compile .none).after T F := by cases i <;> rfl
    show rangeInsts T (i.compile env :: compileAll env A) F = rangeInsts T (i.compile .none :: compileAll .none A) F
    simp only [rangeInsts, ok, after, rangeInsts_at T env A]

theorem blocksRange_at (T : List (Nat × Nat)) (Γ : List (List RangeFact)) (env : FPEnv) : ∀ (bs : List FPBlock) (i : Nat),
    blocksRange T Γ i (bs.map (FPBlock.at env)) = blocksRange T Γ i (bs.map (FPBlock.at .none))
  | [], _ => rfl
  | b :: bs, i => by
    simp only [List.map_cons, blocksRange, blocksRange_at T Γ env bs, blockRange, FPBlock.at, rangeInsts_at T env]

/-- The kernel test of the range. The test does not read the environment. -/
theorem FPProgram.inRange_of_rangesOK {p : FPProgram} {T : List (Nat × Nat)} {Γ : List (List RangeFact)}
    (ok : (p.at .none).rangesOK T Γ = true) : p.InRange := fun env => by
  refine ChoiceProgram.inRange_of_rangesOK (T := T) (Γ := Γ) ?_
  simp only [ChoiceProgram.rangesOK, FPProgram.at] at ok ⊢
  rw [blocksRange_at]
  exact ok

/-! ## Refutation -/

/-- One entry state and one target execution refute the claim for each answer. -/
def FPProgram.refutesInEach (old new : FPProgram) (z : List (Nat × Nat × Nat)) (fuel : Nat) (coins : List (List Nat)) : Bool :=
  [false, true].all fun e => [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩].all fun r =>
    (old.read e r).refutes (new.read e r) z fuel coins

theorem FPProgram.refutedInRange {old new : FPProgram} {z : List (Nat × Nat × Nat)} {fuel : Nat}
    {coins : List (List Nat)} (h : old.refutesInEach new z fuel coins = true) (ho : old.InRange) (hn : new.InRange) :
    old.RefutedInRange new := by
  refine ⟨?_, ho, hn⟩
  rintro env idle ⟨e, r, g⟩
  rw [← FPProgram.read_at, ← FPProgram.read_at] at g
  refine FPProgram.refuted_of_refutes (z := z) (fuel := fuel) (coins := coins) ?_ env idle g
  simp only [FPProgram.refutesInEach, List.all_eq_true] at h
  refine h e (by cases e <;> simp) r ?_
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp

end GMIR
