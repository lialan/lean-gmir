import GMIR.ChoiceReading
import GMIR.ChoiceFacts
import GMIR.ChoiceReorder

/-!
Contextual facts, another order of the instructions, and operations with a range in programs with choices (Phase 2.7, B2
and B3). `Reading.lean` has the same for programs without a choice.

A reading only removes executions of the old side, and it keeps each value. So a fact of the rendered old program
(ChoiceFacts.lean) holds in each reading. The other answer to the question of the edge gives an operation another value, so
the step takes a second proof about its facts for this answer.
-/

namespace GMIR
open RegionCore

/-! ## Order -/

theorem pullChoices_map {f : ChoiceInst → ChoiceInst} : ∀ (ks : List Nat) (a : List ChoiceInst),
    pullChoices (a.map f) ks = (pullChoices a ks).map f
  | [], _ => rfl
  | k :: ks, a => by
    unfold pullChoices
    rw [← List.map_drop]
    cases a.drop k with
    | nil => rfl
    | cons x after => simp only [List.map_cons, ← List.map_take, ← List.map_append, pullChoices_map ks]

theorem pullChoicesOK_map {f : ChoiceInst → ChoiceInst} (h : ∀ i j, (f i).independent (f j) = i.independent j) :
    ∀ (ks : List Nat) (a : List ChoiceInst), pullChoicesOK (a.map f) ks = pullChoicesOK a ks
  | [], _ => rfl
  | k :: ks, a => by
    unfold pullChoicesOK
    rw [← List.map_drop]
    cases a.drop k with
    | nil => rfl
    | cons x after =>
      simp only [List.map_cons, ← List.map_take, ← List.map_append, pullChoicesOK_map h ks, List.all_map,
        Function.comp_def, h]

theorem ChoiceInst.independent_read (e : Bool) (r : Reading) (i j : ChoiceInst) :
    ((i.atEdge e).read r).independent ((j.atEdge e).read r) = i.independent j := by
  have same : ∀ (i : ChoiceInst), ((i.atEdge e).read r).def = i.def := fun i => by cases i <;> rfl
  have free : ∀ (i : ChoiceInst) d, ((i.atEdge e).read r).ignores d = i.ignores d := fun i d => by
    cases i with
    | det i =>
      simp only [ChoiceInst.atEdge, ChoiceInst.read, ChoiceInst.onDet, ChoiceInst.ignores, Inst.read, Inst.atEdge,
        Expr.read_mono, Expr.atEdge_mono]
    | _ => rfl
  simp only [ChoiceInst.independent, free, same]

theorem pullChoiceBlocks_read (e : Bool) (r : Reading) : ∀ (bs : List ChoiceBlock) (kss : List (List Nat)),
    pullChoiceBlocks (bs.map (ChoiceBlock.read e r)) kss = (pullChoiceBlocks bs kss).map (ChoiceBlock.read e r)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, ks :: rest => by
    simp only [List.map_cons, pullChoiceBlocks, pullChoiceBlocks_read e r bs rest, ChoiceBlock.pull, ChoiceBlock.read,
      pullChoices_map]

theorem pullChoiceBlocksOK_read (e : Bool) (r : Reading) : ∀ (bs : List ChoiceBlock) (kss : List (List Nat)),
    pullChoiceBlocksOK (bs.map (ChoiceBlock.read e r)) kss = pullChoiceBlocksOK bs kss
  | [], kss => by cases kss <;> rfl
  | _ :: _, [] => rfl
  | b :: bs, ks :: rest => by
    have one := pullChoicesOK_map (f := fun i => (i.atEdge e).read r) (ChoiceInst.independent_read e r) ks b.insts
    simp only [List.map_cons, pullChoiceBlocksOK, pullChoiceBlocksOK_read e r bs rest, ChoiceBlock.read, List.map_map,
      Function.comp_def, one]

theorem ChoiceProgram.RefinesInEach.reorder {old new : ChoiceProgram} {ko kn : List (List Nat)} (h : old.RefinesInEach new)
    (okOld : pullChoiceBlocksOK old.blocks ko = true) (okNew : pullChoiceBlocksOK new.blocks kn = true) :
    (old.reorder ko).RefinesInEach (new.reorder kn) := fun e r => by
  have move : ∀ (p : ChoiceProgram) (kss : List (List Nat)), (p.reorder kss).read e r = (p.read e r).reorder kss :=
    fun p kss => ChoiceProgram.ext_blocks (pullChoiceBlocks_read e r p.blocks kss).symm
  rw [move, move]
  exact (h e r).reorder ((pullChoiceBlocksOK_read e r _ _).trans okOld) ((pullChoiceBlocksOK_read e r _ _).trans okNew)

/-! ## Facts -/

/-- `ChoicesSimOn` for each answer to both questions. -/
def EachChoicesOn (fs : List Inst) (D : Rel) (A B : List ChoiceInst) (D' : Rel) (gs : List Inst) : Prop :=
  ∀ e r, ChoicesSimOn fs D ((A.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r))
    ((B.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r)) D' gs

theorem EachChoicesOn.nil (fs : List Inst) (D : Rel) : EachChoicesOn fs D [] [] D fs := fun _ _ => .nil fs D

theorem EachChoicesOn.append {fs gs hs : List Inst} {D D₁ D₂ : Rel} {A B A' B' : List ChoiceInst}
    (h : EachChoicesOn fs D A B D₁ gs) (k : EachChoicesOn gs D₁ A' B' D₂ hs) :
    EachChoicesOn fs D (A ++ A') (B ++ B') D₂ hs := fun e r => by
  simp only [List.map_append]
  exact (h e r).append (k e r)

theorem map_atEdge_false (L : List Inst) : L.map (Inst.atEdge false) = L :=
  map_id_of fun i _ => by simp only [Inst.atEdge, Expr.atEdge_false]

/-- A step without a choice. It uses no fact. `flow` and `edge` say which facts hold after it, for each answer to the
    question of the edge. -/
theorem EachChoicesOn.step {fs gs : List Inst} {D D' : Rel} {A : List Inst} {B : List ChoiceInst}
    (sim : EachChoices D (A.map ChoiceInst.det) B D') (flow : FactFlow fs A none [] gs)
    (edge : FactFlow fs (A.map (Inst.atEdge true)) none [] gs) :
    EachChoicesOn fs D (A.map ChoiceInst.det) B D' gs := fun e r => by
  refine .step (sim e r) ?_
  rw [map_det]
  refine FactFlow.det (FactFlow.read ?_ r)
  cases e with
  | true => exact edge
  | false => rw [map_atEdge_false]; exact flow

/-- A step with a choice site. -/
theorem EachChoicesOn.site {fs gs : List Inst} {D D' : Rel} {A B : List ChoiceInst} (sim : EachChoices D A B D')
    (flow : ChoiceFlow fs A gs) (ok : A.all ChoiceInst.isSite = true) : EachChoicesOn fs D A B D' gs := fun e r => by
  refine .step (sim e r) ?_
  have same : (A.map (ChoiceInst.atEdge e)).map (ChoiceInst.read r) = A := by
    rw [List.map_map]
    refine map_id_of fun i hi => ?_
    have s := List.all_eq_true.1 ok i hi
    cases i <;> first | rfl | cases s
  rw [same]
  exact flow

/-- A changed region that uses facts. No operation of it depends on the question of the edge. -/
theorem EachChoicesOn.det {fs gs : List Inst} {D D' : Rel} {A B : List Inst} (h : EachSimUnder fs D A B D')
    (flow : FactFlow fs A none [] gs)
    (ok : (A.all (fun i => i.e.edgeFree) && B.all (fun i => i.e.edgeFree)) = true) :
    EachChoicesOn fs D (A.map ChoiceInst.det) (B.map ChoiceInst.det) D' gs := fun e r => by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  have same : ∀ {L : List Inst}, (∀ i ∈ L, i.e.edgeFree = true) → L.map (Inst.atEdge e) = L := fun all =>
    map_id_of fun i hi => by simp only [Inst.atEdge, Expr.atEdge_free e i.e (all i hi)]
  rw [map_det, map_det, same ok.1, same ok.2]
  exact .det (.step (h r) (flow.read r))

/-- `ChoiceBlockSimOn` for each answer to both questions. -/
def EachChoiceBlockOn (Φ : Nat → List Inst) (Γ : Nat → Rel) (fs : List Inst) (D : Rel) (bo bn : ChoiceBlock) : Prop :=
  ∀ e r, ChoiceBlockSimOn Φ Γ fs D (bo.read e r) (bn.read e r)

theorem EachChoiceBlockOn.mk {Φ : Nat → List Inst} {Γ : Nat → Rel} {fs gs : List Inst} {D D' : Rel}
    {io inw : List ChoiceInst} {xo xn : Jump} (insts : EachChoicesOn fs D io inw D' gs) (jump : xo.Carries Φ gs)
    (term : termOK Γ D' xo xn = true) : EachChoiceBlockOn Φ Γ fs D ⟨io, xo⟩ ⟨inw, xn⟩ :=
  fun e r => ChoiceBlockSimOn.mk (insts e r) jump term

inductive EachChoiceFactBlocks (Φ : Nat → List Inst) (Γ : Nat → Rel) :
    Nat → List ChoiceBlock → List ChoiceBlock → Prop where
  | nil (i : Nat) : EachChoiceFactBlocks Φ Γ i [] []
  | cons {i : Nat} {bo bn : ChoiceBlock} {os ns : List ChoiceBlock} :
    EachChoiceBlockOn Φ Γ (Φ i) (Γ i) bo bn → EachChoiceFactBlocks Φ Γ (i+1) os ns →
      EachChoiceFactBlocks Φ Γ i (bo :: os) (bn :: ns)

theorem EachChoiceFactBlocks.read {Φ : Nat → List Inst} {Γ : Nat → Rel} {i : Nat} {os ns : List ChoiceBlock}
    (h : EachChoiceFactBlocks Φ Γ i os ns) (e : Bool) (r : Reading) :
    ChoiceFactBlocks Φ Γ i (os.map (ChoiceBlock.read e r)) (ns.map (ChoiceBlock.read e r)) := by
  induction h with
  | nil => exact .nil _
  | cons b _ ih => exact .cons (b e r) ih

/-- `ChoiceProgram.refines_of_factBlocks` for each answer to both questions. -/
theorem ChoiceProgram.refinesInEach_of_factBlocks {old new : ChoiceProgram} (Φ : Nat → List Inst) (Γ : Nat → Rel)
    (start : Φ 0 = []) (entry : (Γ 0).entryOK = true)
    (blocks : EachChoiceFactBlocks Φ Γ 0 old.blocks new.blocks) : old.RefinesInEach new :=
  fun e r => ChoiceProgram.refines_of_factBlocks (old := old.read e r) (new := new.read e r) Φ Γ start entry
    (blocks.read e r)

end GMIR
