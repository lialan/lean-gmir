import GMIR.MemoryFlow
import GMIR.MemoryLoad
import GMIR.MemoryRefute
import GMIR.MemoryBulk
import GMIR.MemoryOverlap
import GMIR.MemoryUnread
import GMIR.InRange

/-!
Functions with sequential memory and an operation that has a range (Phase 2.7, B2, B3 and B4).

An access has one meaning. The questions of GMIR/Reading.lean and GMIR/ChoiceReading.lean are about the other
instructions only.

* `MemoryProgram.RefinesInRange` is the claim of a proof: the contract holds for each answer, and no execution of
  either side leaves the range.
* `MemoryProgram.RefutedInRange` is the claim of a refutation: the contract holds for no answer, and no execution of
  either side leaves the range.

A claim is about one execution context, as `MemoryProgram.Refines` (GMIR/MemoryProgram.lean).

A step of a composition uses one of these rules:

* `EachMemory.plain`: each operation of the new side has a result for all operands.
* `EachMemory.pair`: both sides run one operation on related operands. If the old one has a result, the new one has.
-/

namespace GMIR
open RegionCore

/-! ## Programs -/

/-- One instruction with the answers `e` and `r`. -/
def MemoryInst.read (e : Bool) (r : Reading) : MemoryInst → MemoryInst
  | .pure i => .pure ((i.atEdge e).read r)
  | .access a => .access a

def MemoryBlock.read (e : Bool) (r : Reading) (b : MemoryBlock) : MemoryBlock :=
  ⟨b.insts.map (MemoryInst.read e r), b.term⟩

theorem MemoryProgram.read_closed (p : MemoryProgram) (e : Bool) (r : Reading) :
    closedTerms ((p.blocks.map (MemoryBlock.read e r)).map MemoryBlock.term) = true := by
  rw [List.map_map]
  exact p.closed

theorem MemoryProgram.read_supported (p : MemoryProgram) (e : Bool) (r : Reading) :
    ((p.blocks.map (MemoryBlock.read e r)).all fun b => b.insts.all MemoryInst.ok) = true := by
  have ok := p.supported
  simp only [List.all_eq_true, List.mem_map] at ok ⊢
  rintro _ ⟨b, hb, rfl⟩ i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  have g := ok b hb j hj
  cases j with
  | pure => rfl
  | access => exact g

def MemoryProgram.read (p : MemoryProgram) (e : Bool) (r : Reading) : MemoryProgram :=
  ⟨p.blocks.map (MemoryBlock.read e r), p.read_closed e r, p.read_supported e r⟩

theorem MemoryInst.read_plain (i : MemoryInst) : i.read false ⟨false, false⟩ = i := by
  cases i with
  | access => rfl
  | pure i =>
    cases i with
    | det i => simp only [MemoryInst.read, ChoiceInst.atEdge, ChoiceInst.read, ChoiceInst.onDet, Inst.atEdge, Inst.read,
        Expr.atEdge_false, Expr.read_plain]
    | _ => rfl

theorem MemoryProgram.read_plain (p : MemoryProgram) : p.read false ⟨false, false⟩ = p := by
  have h : p.blocks.map (MemoryBlock.read false ⟨false, false⟩) = p.blocks := map_id_of fun b _ => by
    have same : b.insts.map (MemoryInst.read false ⟨false, false⟩) = b.insts := map_id_of fun i _ => i.read_plain
    simp only [MemoryBlock.read, same]
  cases p
  simp only [MemoryProgram.read] at h ⊢
  simp only [h]

/-! ## The claims -/

/-- The contract holds for each answer. -/
def MemoryProgram.RefinesInEach (C : MemoryContract) (old new : MemoryProgram) : Prop :=
  ∀ e r, (old.read e r).Refines C (new.read e r)

/-- The contract holds for one answer. A refutation denies this. -/
def MemoryProgram.RefinesInSome (C : MemoryContract) (old new : MemoryProgram) : Prop :=
  ∃ e r, (old.read e r).Refines C (new.read e r)

theorem MemoryProgram.RefinesInEach.refines {C : MemoryContract} {old new : MemoryProgram}
    (h : old.RefinesInEach C new) : old.Refines C new := by
  have g := h false ⟨false, false⟩
  rwa [MemoryProgram.read_plain, MemoryProgram.read_plain] at g

def MemoryInst.inRange (s : Regs) : MemoryInst → Bool
  | .pure i => i.inRange s
  | .access _ => true

/-- Each instruction is in its range in the state in which it runs, for all choices. -/
def EachMemoryRun : List MemoryInst → World → Prop
  | [], _ => True
  | i :: rest, x => i.inRange x.regs = true ∧ ∀ n y, i.run x n = some y → EachMemoryRun rest y

def MemoryProgram.plainEdges (p : MemoryProgram) : Bool :=
  p.blocks.all fun b => b.term.phis.all fun i => !i.e.ranged

/-- The program executes no operation outside its range, from any registers and any memory. -/
def MemoryProgram.InRange (p : MemoryProgram) : Prop :=
  p.plainEdges = true ∧ ∀ z c, p.machine.Reaches (init z) c → ∀ b, p.blocks[c.pc]? = some b → EachMemoryRun b.insts c.world

/-- The claim of a proof. -/
def MemoryProgram.RefinesInRange (C : MemoryContract) (old new : MemoryProgram) : Prop :=
  old.RefinesInEach C new ∧ old.InRange ∧ new.InRange

/-- The claim of a refutation. -/
def MemoryProgram.RefutedInRange (C : MemoryContract) (old new : MemoryProgram) : Prop :=
  ¬ old.RefinesInSome C new ∧ old.InRange ∧ new.InRange

theorem MemoryProgram.RefinesInRange.refines {C : MemoryContract} {old new : MemoryProgram}
    (h : old.RefinesInRange C new) : old.Refines C new := MemoryProgram.RefinesInEach.refines h.1

/-! ## Steps -/

/-- `MemorySim` for each answer. -/
def EachMemory (D : Rel) (J : MemRel) (A B : List MemoryInst) (D' : Rel) (J' : MemRel) : Prop :=
  ∀ e r, MemorySim D J (A.map (MemoryInst.read e r)) (B.map (MemoryInst.read e r)) D' J'

theorem EachMemory.nil (D : Rel) (J : MemRel) : EachMemory D J [] [] D J := fun _ _ => .nil D J

theorem EachMemory.append {D D₁ D₂ : Rel} {J J₁ J₂ : MemRel} {A B A' B' : List MemoryInst}
    (h : EachMemory D J A B D₁ J₁) (g : EachMemory D₁ J₁ A' B' D₂ J₂) :
    EachMemory D J (A ++ A') (B ++ B') D₂ J₂ := fun e r => by
  rw [List.map_append, List.map_append]
  exact (h e r).append (g e r)

/-- An instruction in the reading `r` ends the run, or it has the result of the poison reading. -/
theorem ChoiceInst.read_run (r : Reading) (i : ChoiceInst) (s : Regs) (n : Nat) :
    (i.read r).run s n = none ∨ (i.read r).run s n = i.run s n := by
  cases i with
  | det i =>
    simp only [ChoiceInst.read, ChoiceInst.onDet, ChoiceInst.run, Inst.exec, Inst.read, Expr.read_eval]
    by_cases t : (i.e.read r).traps s.env = true
    · exact .inl (by simp [t])
    · have t : (i.e.read r).traps s.env = false := by simpa using t
      have u := ((Expr.read_traps r s.env i.e).1 t).1
      exact .inr (by simp [t, u])
  | _ => exact .inr rfl

theorem MemoryInst.read_run (r : Reading) (i : MemoryInst) (x : World) (n : Nat) :
    (i.read false r).run x n = none ∨ (i.read false r).run x n = i.run x n := by
  cases i with
  | access => exact .inr rfl
  | pure i =>
    simp only [MemoryInst.read, ChoiceInst.atEdge_false, MemoryInst.run]
    rcases i.read_run r x.regs n with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (by rw [h])

theorem MemoryRuns.read (r : Reading) : ∀ {A : List MemoryInst} {x : World} {m : Option World}, MemoryRuns A x m →
    MemoryRuns (A.map (MemoryInst.read false r)) x none ∨ MemoryRuns (A.map (MemoryInst.read false r)) x m
  | [], _, _, h => by cases h; exact .inr (.nil _)
  | i :: A, x, m, h => by
    rw [List.map_cons]
    cases h with
    | @trap _ _ _ n e =>
      rcases i.read_run r x n with t | t
      · exact .inl (.trap t)
      · exact .inr (.trap (t.trans e))
    | @cons _ _ _ y n _ e rest =>
      rcases i.read_run r x n with t | t
      · exact .inl (.trap t)
      · have go := t.trans e
        rcases MemoryRuns.read r rest with a | a
        · exact .inl (.cons go a)
        · exact .inr (.cons go a)

def MemoryInst.edgeFree : MemoryInst → Bool
  | .pure i => i.edgeFree
  | .access _ => true

/-- The instruction is the same for each answer. -/
def MemoryInst.settled : MemoryInst → Bool
  | .pure i => i.edgeFree && i.total
  | .access _ => true

theorem MemoryInst.read_settled {e : Bool} {r : Reading} {i : MemoryInst} (h : i.settled = true) : i.read e r = i := by
  cases i with
  | access => rfl
  | pure i =>
    simp only [MemoryInst.settled, Bool.and_eq_true] at h
    simp only [MemoryInst.read, ChoiceInst.atEdge_free h.1, ChoiceInst.read_total h.2]

theorem MemoryInst.read_edgeFree {e : Bool} {r : Reading} {i : MemoryInst} (h : i.edgeFree = true) :
    i.read e r = i.read false r := by
  cases i with
  | access => rfl
  | pure i => simp only [MemoryInst.read, ChoiceInst.atEdge_free (i := i) h]

/-- **A step whose new side has a result for all operands.** An old operation without a result only gives the old side
    more behavior. -/
theorem EachMemory.plain {D D' : Rel} {J J' : MemRel} {A B : List MemoryInst} (h : MemorySim D J A B D' J')
    (ok : (A.all MemoryInst.edgeFree && B.all MemoryInst.settled) = true) : EachMemory D J A B D' J' := fun e r => by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  have hb : B.map (MemoryInst.read e r) = B := map_id_of fun i hi => MemoryInst.read_settled (ok.2 i hi)
  have ha : A.map (MemoryInst.read e r) = A.map (MemoryInst.read false r) :=
    List.map_congr_left fun i hi => MemoryInst.read_edgeFree (ok.1 i hi)
  rw [ha, hb]
  intro so sn mo mn hd hj m run
  rcases h so sn mo mn hd hj m run with u | ⟨x, y, a, eq, d, j⟩
  · rcases u.read r with u | u <;> exact .inl u
  · rcases a.read r with u | a
    · exact .inl u
    · exact .inr ⟨x, y, a, eq, d, j⟩

theorem Inst.fill_read (r : Reading) (t : Inst) (l : List Nat) (d : Nat) : (t.fill l d).read r = (t.read r).fill l d := by
  simp only [Inst.fill, Inst.read]
  rw [Expr.read_subst r fun i => l.getD i 0]

/-- The test of `InstsSim.congr`. -/
def congrOK (D D' : Rel) (t a b : Inst) (l m : List Nat) : Bool :=
  decide (a = t.fill l a.dst) && decide (b = t.fill m b.dst) &&
    t.e.monoOn (fun w i => D.related w (l.getD i 0) (m.getD i 0)) &&
    frameOK D [a.def] [b.def] [(t.w, a.dst, b.dst)] [] [] D'

theorem congrOK_read {D D' : Rel} {t a b : Inst} {l m : List Nat} (r : Reading) (ok : congrOK D D' t a b l m = true) :
    congrOK D D' (t.read r) (a.read r) (b.read r) l m = true := by
  simp only [congrOK, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨ea, eb⟩, mono⟩, fo⟩ := ok
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fo⟩
  · exact (congrArg (Inst.read r) ea).trans (Inst.fill_read r t l _)
  · exact (congrArg (Inst.read r) eb).trans (Inst.fill_read r t m _)
  · simp only [Inst.read, Expr.read_mono]
    exact mono

/-- The test of `EachMemory.pair` for one answer to the question of the edge. -/
def pairOK (D D' : Rel) (J J' : MemRel) (t a b : Inst) (l m : List Nat) : Bool :=
  congrOK D D' t a b l m && J.free a.def && (J.after (.det a)).implies J'

/-- **Both sides run one operation on related operands.** If the old operand has a result, the new one is the same
    value, so the new operation has a result too. The facts about the old memory follow the poison reading, and an
    instruction that has a result has it in each reading. -/
theorem EachMemory.pair {D D' : Rel} {J J' : MemRel} {a b : Inst} (t : Inst) (l m : List Nat)
    (ok : ([false, true].all fun e => pairOK D D' J J' (t.atEdge e) (a.atEdge e) (b.atEdge e) l m) = true) :
    EachMemory D J [.pure (.det a)] [.pure (.det b)] D' J' := fun e r => by
  simp only [List.all_eq_true] at ok
  have ok := ok e (by cases e <;> simp)
  simp only [pairOK, Bool.and_eq_true] at ok
  obtain ⟨⟨same, free⟩, im⟩ := ok
  have sim : InstsSim D [(a.atEdge e).read r] [(b.atEdge e).read r] D' :=
    InstsSim.congr ((t.atEdge e).read r) l m (congrOK_read r same)
  have sim := ChoicesSim.det sim
  show MemorySim D J [.pure (.det ((a.atEdge e).read r))] [.pure (.det ((b.atEdge e).read r))] D' J'
  intro so sn mo mn hd hj x run
  obtain ⟨p, rb, rfl⟩ := memoryRuns_pure (A := [.det ((b.atEdge e).read r)]).1 run
  rcases sim so sn hd p rb with u | ⟨to, tn, ra, eq, ht⟩
  · exact .inl (memoryRuns_pure (A := [.det ((a.atEdge e).read r)]).2 ⟨none, u, rfl⟩)
  · subst eq
    obtain ⟨n, one⟩ := ra.single
    have base : (ChoiceInst.det (a.atEdge e)).run so n = some to := by
      rcases ChoiceInst.read_run r (.det (a.atEdge e)) so n with h | h
      · exact absurd (h.symm.trans one) (by simp)
      · exact h.symm.trans one
    exact .inr ⟨⟨to, mo⟩, ⟨tn, mn⟩, memoryRuns_pure (A := [.det ((a.atEdge e).read r)]).2 ⟨some to, ra, rfl⟩, rfl, ht,
      (hj.after base free).weaken im⟩

/-! ## Functions -/

def EachMemoryBlock (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → MemRel) (D : Rel) (J : MemRel)
    (bo bn : MemoryBlock) : Prop := ∀ e r, MemoryBlockSim C Γ Λ D J (bo.read e r) (bn.read e r)

theorem EachMemoryBlock.mk {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D D' : Rel} {J₀ J : MemRel}
    {io inw : List MemoryInst} {xo xn : Jump} (insts : EachMemory D J₀ io inw D' J)
    (term : memoryTermOK C Γ Λ D' J xo xn = true) : EachMemoryBlock C Γ Λ D J₀ ⟨io, xo⟩ ⟨inw, xn⟩ :=
  fun e r => MemoryBlockSim.mk (insts e r) term

/-- `MemoryBlockSim.cases` (GMIR/MemoryBulk.lean) for each answer. The test reads the relation only. -/
theorem EachMemoryBlock.cases {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D : Rel} {J J₁ J₂ : MemRel}
    {bo bn : MemoryBlock} (x : CopyTest) (ok : (x.stands J && (x.equal J).implies J₁ && (x.apart J).implies J₂) = true)
    (same : EachMemoryBlock C Γ Λ D J₁ bo bn) (far : EachMemoryBlock C Γ Λ D J₂ bo bn) : EachMemoryBlock C Γ Λ D J bo bn :=
  fun e r => MemoryBlockSim.cases x ok (same e r) (far e r)

/-- `MemoryBlockSim.after` for each answer. -/
theorem EachMemoryBlock.after {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D D' : Rel} {J J' : MemRel}
    {A A' B B' : List MemoryInst} {xo xn : Jump} (head : EachMemory D J A B D' J')
    (rest : EachMemoryBlock C Γ Λ D' J' ⟨A', xo⟩ ⟨B', xn⟩) : EachMemoryBlock C Γ Λ D J ⟨A ++ A', xo⟩ ⟨B ++ B', xn⟩ := fun e r => by
  show MemoryBlockSim C Γ Λ D J ⟨(A ++ A').map (MemoryInst.read e r), xo⟩ ⟨(B ++ B').map (MemoryInst.read e r), xn⟩
  rw [List.map_append, List.map_append]
  exact MemoryBlockSim.after (head e r) (rest e r)

/-- `MemoryBlockSim.overlap` for each answer. The division of the test is the same in each reading. -/
theorem EachMemoryBlock.overlap {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D : Rel} {J : MemRel}
    {A : List MemoryInst} {xo : Jump} {bn : MemoryBlock} (x : CopyTest) (z o : Nat) (ok : x.near J = true) :
    EachMemoryBlock C Γ Λ D J ⟨.pure (.det (testDivision z o x.k)) :: A, xo⟩ bn := fun e r => by
  have same : MemoryInst.read e r (.pure (.det (testDivision z o x.k))) = .pure (.det (testDivision z o x.k)) :=
    MemoryInst.read_settled rfl
  simp only [MemoryBlock.read, List.map_cons, same]
  exact MemoryBlockSim.overlap x z o ok

inductive EachMemoryBlocks (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → MemRel) :
    Nat → List MemoryBlock → List MemoryBlock → Prop where
  | nil (i : Nat) : EachMemoryBlocks C Γ Λ i [] []
  | cons {i : Nat} {bo bn : MemoryBlock} {os ns : List MemoryBlock} :
    EachMemoryBlock C Γ Λ (Γ i) (Λ i) bo bn → EachMemoryBlocks C Γ Λ (i+1) os ns →
      EachMemoryBlocks C Γ Λ i (bo :: os) (bn :: ns)

theorem EachMemoryBlocks.read {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {i : Nat}
    {os ns : List MemoryBlock} (h : EachMemoryBlocks C Γ Λ i os ns) (e : Bool) (r : Reading) :
    MemoryBlocksSim C Γ Λ i (os.map (MemoryBlock.read e r)) (ns.map (MemoryBlock.read e r)) := by
  induction h with
  | nil => exact .nil _
  | cons b _ ih => exact .cons (b e r) ih

/-- The composition theorem for each answer. -/
theorem MemoryProgram.refinesInEach_of_blocks {C : MemoryContract} {old new : MemoryProgram} (Γ : Nat → Rel)
    (Λ : Nat → MemRel) (entry : ((Γ 0).entryOK && (Λ 0).start) = true) (blocks : EachMemoryBlocks C Γ Λ 0 old.blocks new.blocks) :
    old.RefinesInEach C new := fun e r =>
  MemoryProgram.refines_of_blocks (old := old.read e r) (new := new.read e r) Γ Λ entry (blocks.read e r)

/-! ## The range -/

/-- The register that an access writes. A store writes none, and it does no harm to forget facts there. -/
def MemoryInst.after (T : List (Nat × Nat)) (F : List RangeFact) : MemoryInst → List RangeFact
  | .pure i => i.after T F
  | .access e => F.filter (·.free [(e.w, e.reg)])

def MemoryInst.rangeOK (F : List RangeFact) : MemoryInst → Bool
  | .pure i => i.rangeOK F
  | .access _ => true

theorem MemoryInst.after_sound {T : List (Nat × Nat)} {F : List RangeFact} {i : MemoryInst} {x y : World} {n : Nat}
    (h : HoldRanges F x.regs) (run : i.run x n = some y) : HoldRanges (i.after T F) y.regs := by
  cases i with
  | pure i =>
    have run : (i.run x.regs n).map (fun s => (⟨s, x.mem⟩ : World)) = some y := run
    obtain ⟨s, es, ey⟩ := Option.map_eq_some_iff.1 run
    subst ey
    exact ChoiceInst.after_sound h es
  | access e =>
    obtain ⟨_, _, _, _, _, _, keep, _⟩ := MemoryEffect.run_frame (e := e) (x := x) (y := y) run
    intro f m
    obtain ⟨m, ok⟩ := List.mem_filter.1 m
    exact RangeFact.free_holds (fun w r no => keep w r fun c => no (by simp [c.2.1, c.2.2])) ok (h f m)

def rangeMemory (T : List (Nat × Nat)) : List MemoryInst → List RangeFact → Option (List RangeFact)
  | [], F => some F
  | i :: rest, F => if i.rangeOK F then rangeMemory T rest (i.after T F) else none

theorem rangeMemory_sound {T : List (Nat × Nat)} : ∀ {A : List MemoryInst} {F G : List RangeFact} {x : World},
    HoldRanges F x.regs → rangeMemory T A F = some G →
      EachMemoryRun A x ∧ ∀ y, MemoryRuns A x (some y) → HoldRanges G y.regs
  | [], F, G, x, h, e => by
    cases e
    exact ⟨True.intro, fun y r => by cases r; exact h⟩
  | i :: A, F, G, x, h, e => by
    simp only [rangeMemory] at e
    split at e
    · rename_i ok
      have here : i.inRange x.regs = true := by
        cases i with
        | pure i => exact ChoiceInst.rangeOK_sound h ok
        | access => rfl
      refine ⟨⟨here, fun n y run => (rangeMemory_sound (MemoryInst.after_sound h run) e).1⟩, ?_⟩
      intro y r
      cases r with
      | cons run rest => exact (rangeMemory_sound (MemoryInst.after_sound h run) e).2 y rest
    · cases e

def memoryBlockRange (T : List (Nat × Nat)) (Γ : List (List RangeFact)) (F : List RangeFact) (b : MemoryBlock) : Bool :=
  match rangeMemory T b.insts F with
  | some G => termRange Γ G b.term
  | none => false

/-- The kernel test of `MemoryProgram.InRange`. -/
def MemoryProgram.rangesOK (p : MemoryProgram) (T : List (Nat × Nat)) (Γ : List (List RangeFact)) : Bool :=
  (Γ.getD 0 []).isEmpty && p.blocks.zipIdx.all fun b => memoryBlockRange T Γ (Γ.getD b.2 []) b.1

theorem termRange_plain {Γ : List (List RangeFact)} {F : List RangeFact} {j : Jump} (h : termRange Γ F j = true) :
    (j.phis.all fun i => !i.e.ranged) = true := by
  simp only [List.all_eq_true]
  intro i mi
  cases j with
  | ret => cases mi
  | br _ xs =>
    simp only [termRange, edgeRange, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1.2 i mi
  | brcond _ _ xs _ ys =>
    simp only [termRange, edgeRange, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_append.1 mi with m | m
    · exact h.1.1.2 i m
    · exact h.2.1.2 i m

theorem MemoryProgram.inRange_of_rangesOK {p : MemoryProgram} {T : List (Nat × Nat)} {Γ : List (List RangeFact)}
    (ok : p.rangesOK T Γ = true) : p.InRange := by
  simp only [MemoryProgram.rangesOK, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at ok
  obtain ⟨start, ok⟩ := ok
  have at_block : ∀ {k : Nat} {b : MemoryBlock}, p.blocks[k]? = some b → memoryBlockRange T Γ (Γ.getD k []) b = true :=
    fun {k b} g => ok (b, k) (List.mem_zipIdx_iff_getElem?.2 g)
  refine ⟨?_, fun z c reach b g => ?_⟩
  · simp only [MemoryProgram.plainEdges, List.all_eq_true]
    intro b mb
    obtain ⟨k, g⟩ := List.getElem?_of_mem mb
    have h := at_block g
    simp only [memoryBlockRange] at h
    split at h
    · exact List.all_eq_true.1 (termRange_plain h)
    · cases h
  · have inv : ∀ {n : Nat} {a c : MemoryConfig}, p.machine.Steps n a c → HoldRanges (Γ.getD a.pc []) a.world.regs →
        HoldRanges (Γ.getD c.pc []) c.world.regs := by
      intro n
      induction n with
      | zero => intro a c st h; cases NMachine.Steps.zero_eq st; exact h
      | succ n ih =>
        intro a c st h
        obtain ⟨u, step, rest⟩ := NMachine.Steps.succ_cases st
        refine ih rest ?_
        rcases step with ⟨_, e⟩ | ⟨b, m, g, run, e⟩
        · cases e
        · have ok := at_block g
          simp only [memoryBlockRange] at ok
          split at ok
          · rename_i G eG
            cases m with
            | none => cases e
            | some y =>
              have hold := (rangeMemory_sound h eG).2 y run
              simp only [Jump.close] at e
              split at e
              · cases e
              · cases e
              · rename_i d ed
                cases e
                exact termRange_sound hold ok ed
          · cases ok
    obtain ⟨n, st⟩ := reach
    have h := inv st (by show HoldRanges (Γ.getD 0 []) z.1; rw [start]; intro f m; cases m)
    have ok := at_block g
    simp only [memoryBlockRange] at ok
    split at ok
    · rename_i G eG
      exact (rangeMemory_sound h eG).1
    · cases ok

/-! ## Refutation -/

/-- One entry state refutes the claim for each answer. -/
def MemoryProgram.refutesInEach (C : MemoryContract) (old new : MemoryProgram) (w : MemoryWitness) : Bool :=
  [false, true].all fun e => [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩].all fun r =>
    MemoryProgram.refutes C (old.read e r) (new.read e r) w

theorem MemoryProgram.not_refinesInSome_of_refutes {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness}
    (h : MemoryProgram.refutesInEach C old new w = true) : ¬ old.RefinesInSome C new := by
  rintro ⟨e, r, g⟩
  refine MemoryProgram.not_refines_of_refutes (w := w) ?_ g
  simp only [MemoryProgram.refutesInEach, List.all_eq_true] at h
  refine h e (by cases e <;> simp) r ?_
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp

theorem MemoryProgram.refutedInRange {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness}
    (h : MemoryProgram.refutesInEach C old new w = true) (ho : old.InRange) (hn : new.InRange) :
    old.RefutedInRange C new := ⟨MemoryProgram.not_refinesInSome_of_refutes h, ho, hn⟩

/-- `MemoryProgram.refutesInEach` without the choices of the old side that nobody reads (GMIR/MemoryUnread.lean). -/
def MemoryProgram.refutesInEachWithout (C : MemoryContract) (K : Nat) (old new : MemoryProgram) (w : MemoryWitness) : Bool :=
  [false, true].all fun e => [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩].all fun r =>
    (old.read e r).unread C K && MemoryProgram.refutes C ((old.read e r).without K) (new.read e r) w

theorem MemoryProgram.not_refinesInSome_without {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness} (K : Nat)
    (h : MemoryProgram.refutesInEachWithout C K old new w = true) : ¬ old.RefinesInSome C new := by
  rintro ⟨e, r, g⟩
  refine MemoryProgram.not_refines_without (w := w) K ?_ g
  simp only [MemoryProgram.refutesInEachWithout, List.all_eq_true] at h
  refine h e (by cases e <;> simp) r ?_
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp

theorem MemoryProgram.refutedInRange_without {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness} (K : Nat)
    (h : MemoryProgram.refutesInEachWithout C K old new w = true) (ho : old.InRange) (hn : new.InRange) :
    old.RefutedInRange C new := ⟨MemoryProgram.not_refinesInSome_without K h, ho, hn⟩

/-- `MemoryProgram.not_refines_through` for each answer (GMIR/MemoryUnread.lean). -/
theorem MemoryProgram.refutedInRange_through {C : MemoryContract} {mid old new : MemoryProgram} (allows : mid.RefinesInEach C old)
    (differs : ¬ mid.RefinesInSome C new) (ho : old.InRange) (hn : new.InRange) : old.RefutedInRange C new :=
  ⟨fun ⟨e, r, g⟩ => differs ⟨e, r, (allows e r).trans g⟩, ho, hn⟩

end GMIR
