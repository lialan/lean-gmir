import GMIR.ChoiceMove
import GMIR.ChoiceRegion
import GMIR.Reading

/-!
The readings of a program that also has choices (Phase 2.7, B3).

A fixed-point operation with an inexact result chooses its rounding direction, so its program is a
`ChoiceProgram`. The pin leaves two more questions open:

* `Reading` (GMIR/Reading.lean): is an operation without a result poison or undefined behavior?
* The edge: if only one of the floor and the ceiling fits, does the result fit? With the edge, the
  operation gives the neighbour that fits (`FixOp.fits`).

`ChoiceProgram.read e r` is the program for one answer to both questions. The rendered program has the
answer `false` everywhere. `ChoiceProgram.RefinesInEach` is the claim of a proof.
`ChoiceProgram.RefinesInSome` is the contract for one answer, and a refutation of a function with floating-point
operations or memory denies it. `ChoiceProgram.AllowsInSomeAt` is about one entry state and one target execution, and
the other refutations deny it.

A step of a composition uses one of these rules:

* `EachChoices.step`, `.same`: both sides execute the same instructions.
* `EachChoices.sites`: choice sites only. They do not depend on the reading.
* `EachChoices.det`, `.detEdges`: no choice. The step holds in each reading (`EachSim`).
* `EachChoices.plain`, `.edges`: a region with choices whose new side always has a result.

The rules with `Edges` take one proof for each answer to the question of the edge, because the value of
the operation is different.
-/

namespace GMIR
open RegionCore

/-! ## One expression -/

/-- The answer to the question of the edge does not change the operation: it saturates, or it is exact. -/
def FixOp.edgeFree (op : FixOp) (scale : Nat) : Bool := op.sat || (!op.div && scale == 0)

/-- One instruction with the answer `e`. Only the operation of the instruction itself changes. -/
def Expr.atEdge (e : Bool) : {w : Nat} → Expr w → Expr w
  | _, .fix op scale edge ub a b up => .fix op scale (edge || (e && !op.edgeFree scale)) ub a b up
  | _, .requireBit c a => .requireBit c (a.atEdge e)
  | _, x => x

def Expr.edgeFree : {w : Nat} → Expr w → Bool
  | _, .fix op scale _ _ _ _ _ => op.edgeFree scale
  | _, .requireBit _ a => a.edgeFree
  | _, _ => true

theorem Expr.atEdge_free (e : Bool) {w : Nat} (x : Expr w) : x.edgeFree = true → x.atEdge e = x := by
  induction x using Expr.flagInduction with
  | flag c a ih =>
    intro h
    simp only [Expr.edgeFree] at h
    simp only [Expr.atEdge, ih h]
  | other x no =>
    intro h
    cases x
    case requireBit c a => exact absurd rfl (no _ _)
    case fix op scale edge ub up a b =>
      simp only [Expr.edgeFree] at h
      simp only [Expr.atEdge, h, Bool.not_true, Bool.and_false, Bool.or_false]
    all_goals rfl

theorem Expr.atEdge_false {w : Nat} (x : Expr w) : x.atEdge false = x := by
  induction x using Expr.flagInduction with
  | flag c a ih => simp only [Expr.atEdge, ih]
  | other x no => cases x <;> first | exact absurd rfl (no _ _) | simp [Expr.atEdge]

theorem Expr.atEdge_mono (e : Bool) (ok : Nat → Nat → Bool) {w : Nat} (x : Expr w) :
    (x.atEdge e).monoOn ok = x.monoOn ok := by
  induction x using Expr.flagInduction with
  | flag c a ih => simp only [Expr.atEdge, Expr.monoOn, ih]
  | other x no => cases x <;> first | rfl | exact absurd rfl (no _ _)

theorem Expr.atEdge_subst (e : Bool) (f : Nat → Nat) {w : Nat} (x : Expr w) :
    (x.subst fun _ i => .input (f i)).atEdge e = (x.atEdge e).subst fun _ i => .input (f i) := by
  induction x using Expr.flagInduction with
  | flag c a ih => simp only [Expr.atEdge, Expr.subst, ih]
  | other x no => cases x <;> first | rfl | exact absurd rfl (no _ _)

/-! ## Instructions and programs -/

def Inst.atEdge (e : Bool) (i : Inst) : Inst := ⟨i.w, i.dst, i.e.atEdge e⟩

/-- A choice site is the same in each reading. -/
def ChoiceInst.onDet (f : Inst → Inst) : ChoiceInst → ChoiceInst
  | .det i => .det (f i)
  | i => i

def ChoiceInst.isSite : ChoiceInst → Bool
  | .det _ => false
  | _ => true

def ChoiceInst.edgeFree : ChoiceInst → Bool
  | .det i => i.e.edgeFree
  | _ => true

/-- The instruction has a result for all operands. -/
def ChoiceInst.total : ChoiceInst → Bool
  | .det i => i.e.needs.isNone
  | _ => true

def ChoiceInst.atEdge (e : Bool) : ChoiceInst → ChoiceInst := .onDet (Inst.atEdge e)
def ChoiceInst.read (r : Reading) : ChoiceInst → ChoiceInst := .onDet (Inst.read r)

def ChoiceBlock.read (e : Bool) (r : Reading) (b : ChoiceBlock) : ChoiceBlock :=
  ⟨(b.insts.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r), b.term⟩

theorem ChoiceProgram.read_closed (p : ChoiceProgram) (e : Bool) (r : Reading) :
    closedTerms ((p.blocks.map (ChoiceBlock.read e r)).map ChoiceBlock.term) = true := by
  rw [List.map_map]
  exact p.closed

/-- The program with one answer to each question. -/
def ChoiceProgram.read (p : ChoiceProgram) (e : Bool) (r : Reading) : ChoiceProgram :=
  ⟨p.blocks.map (ChoiceBlock.read e r), p.read_closed e r⟩

/-- No answer changes the program. -/
def ChoiceProgram.plain (p : ChoiceProgram) : Bool :=
  p.blocks.all fun b => b.insts.all fun i => i.edgeFree && i.total

theorem ChoiceProgram.ext_blocks {p q : ChoiceProgram} (h : p.blocks = q.blocks) : p = q := by
  cases p; cases q; simp only at h; subst h; rfl

theorem map_id_of {α : Type} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id _)

theorem ChoiceInst.atEdge_free {e : Bool} {i : ChoiceInst} (h : i.edgeFree = true) : i.atEdge e = i := by
  cases i with
  | det i => simp only [ChoiceInst.atEdge, ChoiceInst.onDet, Inst.atEdge, Expr.atEdge_free e i.e h]
  | _ => rfl

theorem ChoiceInst.atEdge_false (i : ChoiceInst) : i.atEdge false = i := by
  cases i with
  | det i => simp only [ChoiceInst.atEdge, ChoiceInst.onDet, Inst.atEdge, Expr.atEdge_false]
  | _ => rfl

theorem ChoiceInst.read_total {r : Reading} {i : ChoiceInst} (h : i.total = true) : i.read r = i := by
  cases i with
  | det i =>
    simp only [ChoiceInst.total, Option.isNone_iff_eq_none] at h
    simp only [ChoiceInst.read, ChoiceInst.onDet, Inst.read, Expr.read_of_needs r i.e h]
  | _ => rfl

theorem ChoiceProgram.read_of_plain {p : ChoiceProgram} (h : p.plain = true) (e : Bool) (r : Reading) :
    p.read e r = p := by
  apply ChoiceProgram.ext_blocks
  simp only [ChoiceProgram.plain, List.all_eq_true, Bool.and_eq_true] at h
  refine map_id_of fun b hb => ?_
  have edge : b.insts.map (ChoiceInst.atEdge e) = b.insts := map_id_of fun i hi => ChoiceInst.atEdge_free (h b hb i hi).1
  have read : b.insts.map (ChoiceInst.read r) = b.insts := map_id_of fun i hi => ChoiceInst.read_total (h b hb i hi).2
  simp only [ChoiceBlock.read, edge, read]

/-- The rendered program is the reading with the answer `false` everywhere. -/
theorem ChoiceProgram.read_plain (p : ChoiceProgram) : p.read false ⟨false, false⟩ = p := by
  apply ChoiceProgram.ext_blocks
  refine map_id_of fun b _ => ?_
  have edge : b.insts.map (ChoiceInst.atEdge false) = b.insts := map_id_of fun i _ => ChoiceInst.atEdge_false i
  have read : b.insts.map (ChoiceInst.read ⟨false, false⟩) = b.insts := map_id_of fun i _ => by
    cases i with
    | det i => simp only [ChoiceInst.read, ChoiceInst.onDet, Inst.read, Expr.read_plain]
    | _ => rfl
  simp only [ChoiceBlock.read, edge, read]

/-- The contract holds for each answer to both questions. -/
def ChoiceProgram.RefinesInEach (old new : ChoiceProgram) : Prop :=
  ∀ e r, (old.read e r).Refines (new.read e r)

/-- The contract holds for one answer. A refutation denies this. -/
def ChoiceProgram.RefinesInSome (old new : ChoiceProgram) : Prop :=
  ∃ e r, (old.read e r).Refines (new.read e r)

/-- For one answer, a source execution from `z` allows the behavior that the target execution with the choices `coins`
    from `z` shows. A refutation denies this. -/
def ChoiceProgram.AllowsInSomeAt (old new : ChoiceProgram) (z : Regs) (coins : List (List Nat)) : Prop :=
  ∃ e r, ∀ t, (new.read e r).Shows z coins t →
    ∃ s, (old.read e r).machine.behaviors (Program.init z) s ∧ s.Allows ObsRefines t

/-- The contract for one answer gives this for each entry state and each execution, so its denial denies the contract. -/
theorem ChoiceProgram.RefinesInSome.allows {old new : ChoiceProgram} (h : old.RefinesInSome new) (z : Regs)
    (coins : List (List Nat)) : old.AllowsInSomeAt new z coins := by
  obtain ⟨e, r, g⟩ := h
  exact ⟨e, r, fun t shown => (g z trivial).2 t shown.behavior⟩

theorem ChoiceProgram.RefinesInEach.refines {old new : ChoiceProgram} (h : old.RefinesInEach new) :
    old.Refines new := by
  have g := h false ⟨false, false⟩
  rwa [ChoiceProgram.read_plain, ChoiceProgram.read_plain] at g

/-- Without an operation that depends on an answer there is one claim. -/
theorem ChoiceProgram.refinesInEach_iff {old new : ChoiceProgram} (ho : old.plain = true) (hn : new.plain = true) :
    old.RefinesInEach new ↔ old.Refines new :=
  ⟨fun h => ChoiceProgram.RefinesInEach.refines h, fun h e r => by rwa [ChoiceProgram.read_of_plain ho, ChoiceProgram.read_of_plain hn]⟩

/-! ## Order and numbers -/

theorem ChoiceProgram.read_relabel {p : ChoiceProgram} {order inv : List Nat} (ok : p.relabelOK order inv = true)
    (e : Bool) (r : Reading) : ∃ ok' : (p.read e r).relabelOK order inv = true,
      (p.relabel order inv ok).read e r = (p.read e r).relabel order inv ok' := by
  have ok' : (p.read e r).relabelOK order inv = true := by
    simpa only [ChoiceProgram.relabelOK, ChoiceProgram.read, List.length_map] using ok
  refine ⟨ok', ChoiceProgram.ext_blocks ?_⟩
  simp only [ChoiceProgram.read, ChoiceProgram.relabel, relabelChoices, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.getElem?_map]
  cases p.blocks[i]? <;> rfl

theorem ChoiceProgram.RefinesInEach.relabel {old new : ChoiceProgram} {order inv : List Nat}
    (h : old.RefinesInEach new) (ok : new.relabelOK order inv = true) :
    old.RefinesInEach (new.relabel order inv ok) := fun e r => by
  obtain ⟨ok', eq⟩ := ChoiceProgram.read_relabel ok e r
  rw [eq]
  exact (h e r).relabel ok'

theorem ChoiceInst.read_rename (f : Nat → Nat) (e : Bool) (r : Reading) (i : ChoiceInst) :
    ((i.rename f).atEdge e).read r = ((i.atEdge e).read r).rename f := by
  cases i with
  | det i =>
    simp only [ChoiceInst.rename, ChoiceInst.atEdge, ChoiceInst.read, ChoiceInst.onDet, Inst.rename, Inst.atEdge,
      Inst.read, Expr.atEdge_subst, Expr.read_subst]
  | _ => rfl

theorem ChoiceProgram.read_rename (p : ChoiceProgram) (f : Nat → Nat) (e : Bool) (r : Reading) :
    (p.rename f).read e r = (p.read e r).rename f := by
  apply ChoiceProgram.ext_blocks
  simp only [ChoiceProgram.read, ChoiceProgram.rename, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, ChoiceBlock.read, ChoiceBlock.rename, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => ChoiceInst.read_rename f e r i

theorem Expr.atEdge_reads (e : Bool) (ok : Nat → Nat → Bool) {w : Nat} (x : Expr w) :
    (x.atEdge e).reads ok = x.reads ok := by
  rw [← Expr.monoOn_eq_reads, ← Expr.monoOn_eq_reads, Expr.atEdge_mono]

theorem readsSites_read (x : Layout) (B f : Nat) (k : Nat → Nat → Bool) (e : Bool) (r : Reading) :
    ∀ (xs : List ChoiceInst) (n M : Nat),
      readsSites x B f k ((xs.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r)) n M = readsSites x B f k xs n M
  | [], _, _ => rfl
  | i :: xs, n, M => by
    simp only [List.map_cons, readsSites, force_eq, readsSites_read x B f k e r xs]
    cases i with
    | det i =>
      simp only [ChoiceInst.atEdge, ChoiceInst.read, ChoiceInst.onDet, ChoiceInst.readsOK, ChoiceInst.def,
        Inst.atEdge, Inst.read, Expr.read_reads, Expr.atEdge_reads]
    | _ => rfl

theorem readsChoiceBlocks_read (x : Layout) (e : Bool) (r : Reading) : ∀ (bs : List ChoiceBlock) (n : Nat),
    readsChoiceBlocks x n (bs.map (ChoiceBlock.read e r)) = readsChoiceBlocks x n bs
  | [], _ => rfl
  | b :: bs, n => by
    simp only [List.map_cons, readsChoiceBlocks, readsChoiceBlocks_read x e r bs, ChoiceBlock.read, readsSites_read]

theorem ChoiceProgram.RefinesInEach.rename {old new : ChoiceProgram} {N : Nat} {T : Shifts} {x : Layout}
    (h : old.RefinesInEach new) (ok : renamingOK N T = true) (reads : old.readsOK x = true)
    (all : x.lim = N) : old.RefinesInEach (new.rename (tableMap N T)) := fun e r => by
  rw [ChoiceProgram.read_rename]
  refine (h e r).rename (x := x) ok ?_ all
  simpa only [ChoiceProgram.readsOK, ChoiceProgram.read, readsChoiceBlocks_read] using reads

/-! ## Steps -/

/-- `ChoicesSim` for each answer to both questions. -/
def EachChoices (D : Rel) (A B : List ChoiceInst) (D' : Rel) : Prop :=
  ∀ e r, ChoicesSim D ((A.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r))
    ((B.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r)) D'

theorem EachChoices.nil (D : Rel) : EachChoices D [] [] D := fun _ _ => .nil D

theorem EachChoices.append {D D₁ D₂ : Rel} {A B A' B' : List ChoiceInst} (h : EachChoices D A B D₁)
    (g : EachChoices D₁ A' B' D₂) : EachChoices D (A ++ A') (B ++ B') D₂ := fun e r => by
  simp only [List.map_append]
  exact (h e r).append (g e r)

theorem map_det (e : Bool) (r : Reading) (A : List Inst) :
    ((A.map ChoiceInst.det).map (ChoiceInst.atEdge e)).map (ChoiceInst.read r) =
      ((A.map (Inst.atEdge e)).map (Inst.read r)).map ChoiceInst.det := by
  simp only [List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem sameOK_atEdge (e : Bool) (D D' : Rel) (i : Inst) : sameOK D (i.atEdge e) D' = sameOK D i D' := by
  have lit : (i.atEdge e).lit = i.lit := by
    obtain ⟨w, d, x⟩ := i
    cases x <;> rfl
  simp only [sameOK, lit]
  simp only [Inst.atEdge, Expr.atEdge_mono, Inst.def]

theorem EachChoices.step {D D' : Rel} {i : Inst} (ok : sameOK D i D' = true) :
    EachChoices D ([i].map ChoiceInst.det) ([i].map ChoiceInst.det) D' := fun e r => by
  rw [map_det]
  exact ChoicesSim.det (EachSim.step (i := i.atEdge e) (by rw [sameOK_atEdge]; exact ok) r)

theorem EachChoices.same {D : Rel} {c : List Inst} (ok : chunkOK D c = true) :
    EachChoices D (c.map ChoiceInst.det) (c.map ChoiceInst.det) D := fun e r => by
  rw [map_det]
  refine ChoicesSim.det (EachSim.same (c := c.map (Inst.atEdge e)) ?_ r)
  simpa only [chunkOK, List.all_map, Function.comp_def, sameOK_atEdge] using ok

/-- Choice sites only. -/
theorem EachChoices.sites {D D' : Rel} {A B : List ChoiceInst} (h : ChoicesSim D A B D')
    (ok : (A.all ChoiceInst.isSite && B.all ChoiceInst.isSite) = true) : EachChoices D A B D' := fun e r => by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  have same : ∀ {L : List ChoiceInst}, (∀ i ∈ L, i.isSite = true) →
      (L.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r) = L := by
    intro L all
    rw [List.map_map]
    refine map_id_of fun i hi => ?_
    have s := all i hi
    cases i <;> first | rfl | cases s
  rw [same ok.1, same ok.2]
  exact h

/-- A step without a choice. The proofs are for the two answers to the question of the edge. -/
theorem EachChoices.detEdges {D D' : Rel} {A B A' B' : List Inst} (h : EachSim D A B D') (g : EachSim D A' B' D')
    (ea : A.map (Inst.atEdge true) = A') (eb : B.map (Inst.atEdge true) = B') :
    EachChoices D (A.map ChoiceInst.det) (B.map ChoiceInst.det) D' := fun e r => by
  rw [map_det, map_det]
  refine ChoicesSim.det ?_
  cases e with
  | true => rw [ea, eb]; exact g r
  | false =>
    have same : ∀ L : List Inst, L.map (Inst.atEdge false) = L := fun L =>
      map_id_of fun i _ => by simp only [Inst.atEdge, Expr.atEdge_false]
    rw [same A, same B]
    exact h r

/-- A step without a choice, whose operations do not depend on the question of the edge. -/
theorem EachChoices.det {D D' : Rel} {A B : List Inst} (h : EachSim D A B D')
    (ok : (A.all (fun i => i.e.edgeFree) && B.all (fun i => i.e.edgeFree)) = true) :
    EachChoices D (A.map ChoiceInst.det) (B.map ChoiceInst.det) D' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  have same : ∀ {L : List Inst}, (∀ i ∈ L, i.e.edgeFree = true) → L.map (Inst.atEdge true) = L := fun all =>
    map_id_of fun i hi => by simp only [Inst.atEdge, Expr.atEdge_free true i.e (all i hi)]
  exact .detEdges h h (same ok.1) (same ok.2)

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

/-- A run in the poison reading is a run in each reading, or the operation without a result ends that run. -/
theorem Runs.read (r : Reading) : ∀ {A : List ChoiceInst} {s : Regs} {m : Option Regs}, Runs A s m →
    Runs (A.map (ChoiceInst.read r)) s none ∨ Runs (A.map (ChoiceInst.read r)) s m
  | [], _, _, h => by cases h; exact .inr (.nil _)
  | i :: A, s, m, h => by
    rw [List.map_cons]
    cases h with
    | @trap _ _ _ n e =>
      rcases i.read_run r s n with t | t
      · exact .inl (.trap t)
      · exact .inr (.trap (t.trans e))
    | @cons _ _ _ u n _ e rest =>
      rcases i.read_run r s n with t | t
      · exact .inl (.trap t)
      · have go := t.trans e
        rcases Runs.read r rest with a | a
        · exact .inl (.cons go a)
        · exact .inr (.cons go a)

/-- A region with choices. Each operation of the new side has a result for all operands. -/
theorem EachChoices.edges {D D' : Rel} {A B A' B' : List ChoiceInst} (h : ChoicesSim D A B D')
    (g : ChoicesSim D A' B' D') (ea : A.map (ChoiceInst.atEdge true) = A')
    (eb : B.map (ChoiceInst.atEdge true) = B')
    (ok : (B.all ChoiceInst.total && B'.all ChoiceInst.total) = true) : EachChoices D A B D' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  have lift : ∀ {A B : List ChoiceInst} (r : Reading), ChoicesSim D A B D' → (∀ i ∈ B, i.total = true) →
      ChoicesSim D (A.map (ChoiceInst.read r)) (B.map (ChoiceInst.read r)) D' := by
    intro A B r h all
    rw [map_id_of fun i hi => ChoiceInst.read_total (all i hi)]
    intro so sn hd rn run
    rcases h so sn hd rn run with u | ⟨to, tn, a, e, ht⟩
    · rcases u.read r with u | u <;> exact .inl u
    · rcases a.read r with u | a
      · exact .inl u
      · exact .inr ⟨to, tn, a, e, ht⟩
  intro e r
  cases e with
  | true => rw [ea, eb]; exact lift r g ok.2
  | false =>
    have same : ∀ L : List ChoiceInst, L.map (ChoiceInst.atEdge false) = L := fun L =>
      map_id_of fun i _ => ChoiceInst.atEdge_false i
    rw [same A, same B]
    exact lift r h ok.1

/-- The same for a region whose operations do not depend on the question of the edge. -/
theorem EachChoices.plain {D D' : Rel} {A B : List ChoiceInst} (h : ChoicesSim D A B D')
    (ok : (A.all ChoiceInst.edgeFree && B.all fun i => i.edgeFree && i.total) = true) : EachChoices D A B D' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  refine .edges h h (map_id_of fun i hi => ChoiceInst.atEdge_free (ok.1 i hi))
    (map_id_of fun i hi => ChoiceInst.atEdge_free (ok.2 i hi).1) ?_
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun i hi => (ok.2 i hi).2, fun i hi => (ok.2 i hi).2⟩

/-! ## Blocks -/

def EachChoiceBlock (Γ : Nat → Rel) (D : Rel) (bo bn : ChoiceBlock) : Prop :=
  ∀ e r, ChoiceBlockSim Γ D (bo.read e r) (bn.read e r)

theorem EachChoiceBlock.mk {Γ : Nat → Rel} {D D' : Rel} {io inw : List ChoiceInst} {xo xn : Jump}
    (insts : EachChoices D io inw D') (term : termOK Γ D' xo xn = true) :
    EachChoiceBlock Γ D ⟨io, xo⟩ ⟨inw, xn⟩ := fun e r => ChoiceBlockSim.mk (insts e r) term

inductive EachChoiceBlocks (Γ : Nat → Rel) : Nat → List ChoiceBlock → List ChoiceBlock → Prop where
  | nil (i : Nat) : EachChoiceBlocks Γ i [] []
  | cons {i : Nat} {bo bn : ChoiceBlock} {os ns : List ChoiceBlock} :
    EachChoiceBlock Γ (Γ i) bo bn → EachChoiceBlocks Γ (i+1) os ns → EachChoiceBlocks Γ i (bo :: os) (bn :: ns)

theorem EachChoiceBlocks.read {Γ : Nat → Rel} {i : Nat} {os ns : List ChoiceBlock} (h : EachChoiceBlocks Γ i os ns)
    (e : Bool) (r : Reading) :
    ChoiceBlocksSim Γ i (os.map (ChoiceBlock.read e r)) (ns.map (ChoiceBlock.read e r)) := by
  induction h with
  | nil => exact .nil _
  | cons b _ ih => exact .cons (b e r) ih

/-- The function-level theorem for each answer to both questions. -/
theorem ChoiceProgram.refinesInEach_of_blocks {old new : ChoiceProgram} (Γ : Nat → Rel)
    (entry : (Γ 0).entryOK = true) (blocks : EachChoiceBlocks Γ 0 old.blocks new.blocks) : old.RefinesInEach new :=
  fun e r => ChoiceProgram.refines_of_blocks (old := old.read e r) (new := new.read e r) Γ entry (blocks.read e r)

/-! ## Refutation -/

/-- One entry state and the target execution with the choices `coins` refute the claim for each answer. `fuel` bounds the
    source executions. -/
def ChoiceProgram.refutesInEach (old new : ChoiceProgram) (z : Regs) (fuel : Nat) (coins : List (List Nat)) : Bool :=
  [false, true].all fun e => [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩].all fun r =>
    (old.read e r).refutes (new.read e r) z fuel coins

theorem ChoiceProgram.not_allowsInSomeAt {old new : ChoiceProgram} {z : Regs} {fuel : Nat} {coins : List (List Nat)}
    (h : old.refutesInEach new z fuel coins = true) : ¬ old.AllowsInSomeAt new z coins := by
  rintro ⟨e, r, g⟩
  have one : (old.read e r).refutes (new.read e r) z fuel coins = true := by
    simp only [ChoiceProgram.refutesInEach, List.all_eq_true] at h
    refine h e (by cases e <;> simp) r ?_
    obtain ⟨a, b⟩ := r
    cases a <;> cases b <;> simp
  obtain ⟨t, shown, bad⟩ := ChoiceProgram.shows_of_refutes one
  obtain ⟨s, hs, al⟩ := g t shown
  exact bad s hs al

end GMIR
