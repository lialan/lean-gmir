import GMIR.Facts
import GMIR.MemoryMerge
import GMIR.Total

/-!
Composition of blocks for programs with sequential memory (Phase 2.8, A4, B3 and C2: control flow, and memory facts of
several blocks).

`Γ` gives the relation of the registers at the entry of each block, and `Λ` the relation of the memories. So a fact
about memory can hold in a later block and in each execution of a loop: a stored value, the known bits of a loaded value,
an access that ran, a range that can differ, a known address, a range without a common byte. An edge must give each fact
of its target:

* A conditional branch gives the value of its condition on each of its two edges (`MemRel.taken`). The value is a known
  bit, and it is an equation (`Inst.edge`), which a local statement can take as a premise (`MemoryContext.lean`).
* An edge assigns its PHIs at the same time. Each fact about a register of a PHI is removed (`MemRel.leave`).
* A PHI has the known bits, the address and the held value that its incoming value has on this edge. `MemRel.crosses`
  adds these statements, and the kernel decides each of them. The other facts (accesses that ran, definitions, parts of
  stored values, ranges without a common byte) do not go through a PHI.
* A block with several incoming edges, for example the head of a loop, has only the facts that each edge gives. A
  store on one path or in the loop thus removes the fact.

A fact about a register that a load has written says nothing about the memory. A later store does not change it.

An access runs only if its block runs. Nothing here moves an access to another path: a new access needs an old access
that ran before on the same path (`MemRel.done`).
-/

namespace GMIR
open RegionCore

/-! ## Edges: the registers -/

/-- The PHIs of one edge whose operands are related, by their two registers. -/
def crossPhis (D : Rel) (po pn : List Inst) : List (Nat × Nat × Nat) :=
  po.flatMap fun a => (pn.filter fun b => a.w == b.w && phiValue D a b).map fun b => (a.w, a.dst, b.dst)

def crossEdgeOK (D : Rel) (po pn : List Inst) (D' : Rel) : Bool :=
  decide (po.map Inst.def).Nodup && decide (pn.map Inst.def).Nodup &&
  frameOK D (po.map Inst.def) (pn.map Inst.def) (crossPhis D po pn) [] [] D'

theorem crossEdgeOK_once {D D' : Rel} {po pn : List Inst} (ok : crossEdgeOK D po pn D' = true) :
    (po.map Inst.def).Nodup := by
  simp only [crossEdgeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1

theorem crossEdge_sound {D D' : Rel} {po pn : List Inst} {so sn : Regs} (h : D.Holds so sn)
    (ok : crossEdgeOK D po pn D' = true) : D'.Holds (transfer po so) (transfer pn sn) := by
  simp only [crossEdgeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine h.frame ok.2 (transfer_keep po so) (transfer_keep pn sn) ?_ (by simp) (by simp)
  intro w a b m
  simp only [crossPhis, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at m
  obtain ⟨⟨iw, id, ie⟩, mi, ⟨jw, jd, je⟩, ⟨mj, ew, v⟩, rfl, rfl, rfl⟩ := m
  dsimp only at ew
  subst ew
  have x := transfer_get so ok.1.1 mi
  have y := transfer_get sn ok.1.2 mj
  dsimp only at x y ⊢
  rw [x, y]
  exact phiValue_spec h v

/-! ## Edges: the memories -/

/-- Ranges with a register of `xs` as root become complete stores. Then the facts that name a register of `xs` go. -/
def MemRel.leave (J : MemRel) (xs : List (Nat × Nat)) : MemRel :=
  xs.foldl MemRel.forget { J with
    dirty := J.dirty.filter fun d => !xs.any d.uses
    lost := (J.dirty.filter fun d => xs.any d.uses).map Span.store ++ J.lost }

/-- The facts on the edge where the condition `c` has the value `b`. -/
def MemRel.taken (J : MemRel) (c : Nat) (b : Bool) : MemRel :=
  { J with bits := ⟨1, c, ⟨none, [if b then .one else .zero]⟩⟩ :: J.bits, defs := .edge c b :: J.defs }

/-- Nothing is known at the entry of the function, and the memories are equal. -/
def MemRel.start (J : MemRel) : Bool :=
  J.facts.isEmpty && J.held.isEmpty && J.done.isEmpty && J.defs.isEmpty && J.bits.isEmpty && J.parts.isEmpty &&
    J.aparts.isEmpty

theorem MemRel.forget_dirty (J : MemRel) (x : Nat × Nat) : (J.forget x).dirty = J.dirty := rfl

/-- Several registers change at the same time. -/
theorem MemRel.Holds.forgetAll {mo mn : MemoryState} {t : Regs} : ∀ (xs : List (Nat × Nat)) {J : MemRel} {s : Regs},
    J.Holds s mo mn → (∀ x ∈ xs, J.free x = true) → (∀ w r, (w, r) ∉ xs → t w r = s w r) →
      (xs.foldl MemRel.forget J).Holds t mo mn
  | [], J, s, h, _, keep => by
    have e : t = s := by funext w r; exact keep w r (by simp)
    rw [e]; exact h
  | (v, q) :: xs, J, s, h, free, keep => by
    refine MemRel.Holds.forgetAll xs (s := s.set v q (t v q)) ?_ ?_ ?_
    · exact h.forget (fun w r no => Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => no (by rw [a, b])) (free _ (.head _))
    · intro x m
      have f := free x (.tail _ m)
      unfold MemRel.free at f ⊢
      rw [MemRel.forget_dirty]
      exact f
    · intro w r no
      by_cases c : w = v ∧ r = q
      · obtain ⟨rfl, rfl⟩ := c
        rw [Regs.set_same]
      · rw [Regs.set_other _ _ _ _ _ _ c]
        refine keep w r fun m => ?_
        rcases List.mem_cons.1 m with m | m
        · exact c ⟨(Prod.mk.inj m).1, (Prod.mk.inj m).2⟩
        · exact no m

theorem MemRel.Holds.leave {J : MemRel} {s t : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) (xs : List (Nat × Nat))
    (keep : ∀ w r, (w, r) ∉ xs → t w r = s w r) : (J.leave xs).Holds t mo mn := by
  refine MemRel.Holds.forgetAll xs ⟨h.access, h.facts, h.held, fun st a no clean => ?_, h.done, h.defs, h.bits, h.parts, h.aparts⟩
    ?_ keep
  · dsimp only at no clean
    simp only [List.mem_append, List.mem_map, List.mem_filter, not_or, not_exists, not_and] at no
    refine h.bytes st a no.2 fun d m has => ?_
    by_cases c : xs.any d.uses = true
    · exact no.1 d ⟨m, c⟩ has.1.symm
    · exact clean d (List.mem_filter.2 ⟨m, by simpa using c⟩) has
  · intro x m
    simp only [MemRel.free, List.all_eq_true, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
    intro d ⟨_, u⟩
    simpa using u x m

theorem MemRel.Holds.taken {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {c : Nat} {v : BitVec 1}
    {b : Bool} (e : s 1 c = .val v) (vb : (v = 1) ↔ b = true) : (J.taken c b).Holds s mo mn := by
  refine ⟨h.access, h.facts, h.held, h.bytes, h.done, fun i m => ?_, fun r m => ?_, h.parts, h.aparts⟩
  · rcases List.mem_cons.1 m with rfl | m
    · refine Inst.edge_on.2 (e.trans (congrArg Value.val ?_))
      cases b with
      | true => exact vb.2 rfl
      | false => exact (bit_cases v).resolve_left fun g => by have := vb.1 g; cases this
    · exact h.defs i m
  rcases List.mem_cons.1 m with rfl | m
  · show Fact.Of _ s (s 1 c)
    refine ⟨v, e, fun i hi => ?_⟩
    have z : i = 0 := by omega
    subst z
    cases b with
    | true =>
      have : v = 1 := vb.2 rfl
      subst this
      show (Bit.one).Is _ _
      rfl
    | false =>
      have n : v ≠ 1 := fun g => by have := vb.1 g; cases this
      have o : v = 0 := by
        have := v.isLt
        apply BitVec.eq_of_toNat_eq
        have k : v.toNat ≠ 1 := fun g => n (BitVec.eq_of_toNat_eq (by simpa using g))
        show v.toNat = 0
        omega
      subst o
      show (Bit.zero).Is _ _
      rfl
  · exact h.bits r m

theorem Fact.Of.other {f : Fact} {s t : Regs} {w : Nat} {y : Value w} (same : ∀ v x, f.root = some (v, x) → t v x = s v x)
    (h : f.Of s y) : f.Of t y := by
  have e : f.source t = f.source s := by
    unfold Fact.source
    cases r : f.root with
    | none => rfl
    | some p => obtain ⟨v, x⟩ := p; simp only [same v x r]
  unfold Fact.Of at h ⊢
  rw [e]; exact h

/-- No PHI of the edge writes the register. -/
def spared (po : List Inst) (r : Option (Nat × Nat)) : Bool := po.all fun j => r != some j.def

theorem spared_spec {po : List Inst} {w r : Nat} (h : spared po (some (w, r)) = true) : (w, r) ∉ po.map Inst.def := by
  intro m
  obtain ⟨j, mj, e⟩ := List.mem_map.1 m
  have := List.all_eq_true.1 h j mj
  simp [e] at this

/-- The known bits of the incoming value, with its root or with the PHI as its own root. -/
def phiRow (J : MemRel) (po : List Inst) (r : Row) : Bool :=
  po.any fun i => i.w == r.w && i.dst == r.q && match i.e.fact fun w q => some (rowFact J.bits w q) with
    | some f => f.own r.f (i.w, i.dst) || (f == r.f && spared po f.root)
    | none => false

/-- The incoming value is a constant, or a register that stays plus a constant. -/
def phiFact (J : MemRel) (po : List Inst) (f : RegFact) : Bool :=
  po.any fun i => i.w == f.w && i.dst == f.q && i.root J.facts == some (f.p, f.k) && spared po (f.p.map fun p => (f.w, p))

/-- The old memory holds the incoming value. -/
def phiHeld (J : MemRel) (po : List Inst) (h : Held) : Bool :=
  po.any fun i => i.w == h.w && i.dst == h.v && spared po h.span.root && match i.e.asInput with
    | some v => decide ({ h with v := v } ∈ J.held)
    | none => false

/-- After the edge with the PHIs `po`, the relation `J'` holds. Each fact of `J'` is one of `J.leave`, or it is a statement
    about a PHI that follows from the incoming value. -/
def MemRel.crosses (J : MemRel) (po : List Inst) (J' : MemRel) : Bool :=
  let K := J.leave (po.map Inst.def)
  J'.bits.all (fun r => decide (r ∈ K.bits) || phiRow J po r) && J'.facts.all (fun f => decide (f ∈ K.facts) || phiFact J po f) &&
    J'.held.all (fun h => decide (h ∈ K.held) || phiHeld J po h) &&
    ({ K with bits := J'.bits, facts := J'.facts, held := J'.held } : MemRel).implies J'

/-- **An edge keeps the relation of the memories.** -/
theorem MemRel.Holds.crosses {J J' : MemRel} {so : Regs} {mo mn : MemoryState} {po : List Inst} (h : J.Holds so mo mn)
    (once : (po.map Inst.def).Nodup) (ok : J.crosses po J' = true) : J'.Holds (transfer po so) mo mn := by
  simp only [MemRel.crosses, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bits, facts⟩, held⟩, im⟩ := ok
  have base := h.leave (t := transfer po so) (po.map Inst.def) (transfer_keep po so)
  have rows : ∀ w q f, (fun w q => some (rowFact J.bits w q)) w q = some f → f.Of so (so w q) :=
    fun w q f e => by cases e; exact rowFact_spec h.bits w q
  refine MemRel.Holds.weaken (J := { J.leave (po.map Inst.def) with bits := J'.bits, facts := J'.facts, held := J'.held })
    ⟨base.access, fun f m => ?_, fun l m => ?_, base.bytes, base.done, base.defs, fun r m => ?_, base.parts, base.aparts⟩ im
  · rcases facts f m with old | new
    · exact base.facts f old
    · obtain ⟨i, mi, e⟩ := List.any_eq_true.1 new
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨⟨ew, eq⟩, er⟩, sp⟩ := e
      obtain ⟨w, q, p, k⟩ := f
      dsimp only at ew eq er sp
      subst ew eq
      unfold RegFact.Holds
      dsimp only
      rw [transfer_get so once mi, Inst.root_spec er h.facts]
      cases p with
      | none => rfl
      | some p =>
        simp only [rootValue]
        rw [transfer_keep po so _ _ (spared_spec sp)]
  · rcases held l m with old | new
    · exact base.held l old
    · obtain ⟨i, mi, e⟩ := List.any_eq_true.1 new
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨⟨ew, eq⟩, sp⟩, ei⟩ := e
      obtain ⟨sp', b, w, v, x⟩ := l
      obtain ⟨iw, id, ie⟩ := i
      dsimp only at ew eq sp ei
      subst ew eq
      split at ei
      · rename_i u eu
        rw [Expr.asInput_eq eu] at mi
        have old := h.held _ (of_decide_eq_true ei)
        have val := transfer_get so once mi
        have at' : sp'.at (transfer po so) = sp'.at so := by
          unfold Span.at
          cases r : sp'.root with
          | none => rfl
          | some p =>
            obtain ⟨pw, pr⟩ := p
            rw [r] at sp
            simp only [transfer_keep po so _ _ (spared_spec sp)]
        unfold Held.Holds at old ⊢
        dsimp only at old val ⊢
        rw [at', val]
        exact old
      · cases ei
  · rcases bits r m with old | new
    · exact base.bits r old
    · obtain ⟨i, mi, e⟩ := List.any_eq_true.1 new
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨ew, eq⟩, e⟩ := e
      obtain ⟨w, q, g⟩ := r
      dsimp only at ew eq e
      subst ew eq
      split at e
      · rename_i f ef
        have hf := Expr.fact_sound rows i.e f ef
        rw [← transfer_get so once mi] at hf
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
        rcases e with own | ⟨rfl, sp⟩
        · exact Fact.own_spec own hf
        · exact hf.other fun v x r => transfer_keep po so _ _ (spared_spec (by rw [r] at sp; exact sp))
      · cases e

/-! ## Returns and blocks -/

/-- At a return, no observed byte can differ. -/
def MemRel.closed (J : MemRel) (C : MemoryContract) : Bool :=
  J.lost.all (fun l => !C.observes l) && J.dirty.all fun d => !C.observes d.store

/-- `Γ` and `Λ` give the relations at the entry of each block. -/
def memoryTermOK (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → MemRel) (D : Rel) (J : MemRel) : Jump → Jump → Bool
  | .br t po, .br t' pn => t == t' && crossEdgeOK D po pn (Γ t) && J.crosses po (Λ t)
  | .brcond c t tp f fp, .brcond c' t' tp' f' fp' =>
    ((D.related 1 c c' && t == t' && f == f' && crossEdgeOK D tp tp' (Γ t) && crossEdgeOK D fp fp' (Γ f)) ||
     (decide ((c, c') ∈ D.flips) && t == f' && f == t' && crossEdgeOK D tp fp' (Γ t) && crossEdgeOK D fp tp' (Γ f))) &&
    (J.taken c true).crosses tp (Λ t) && (J.taken c false).crosses fp (Λ f)
  | .ret tag obs, .ret tag' obs' => tag == tag' && seenOK D obs obs' && J.closed C
  | _, _ => false

def StepRelated (Γ : Nat → Rel) (Λ : Nat → MemRel) (c c' : MemoryConfig) : Prop :=
  c'.pc = c.pc ∧ (Γ c.pc).Holds c.world.regs c'.world.regs ∧
    (Λ c.pc).Holds c.world.regs c.world.mem c'.world.mem

def MemoryAnswer (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → MemRel) :
    Step MemoryConfig MemoryObs → Step MemoryConfig MemoryObs → Prop
  | .undef, _ => True
  | .done o, r => ∃ o', r = .done o' ∧ MemoryObsRefines C o o'
  | .next c, r => ∃ c', r = .next c' ∧ StepRelated Γ Λ c c'

theorem memoryTerm_sound {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D : Rel} {J : MemRel} {xo xn : Jump}
    {x y : World} (h : D.Holds x.regs y.regs) (j : J.Holds x.regs x.mem y.mem)
    (ok : memoryTermOK C Γ Λ D J xo xn = true) : MemoryAnswer C Γ Λ (xo.close (some x)) (xn.close (some y)) := by
  cases xo <;> cases xn <;> simp only [memoryTermOK, Bool.false_eq_true] at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, e⟩, l⟩ := ok
    exact ⟨_, rfl, rfl, crossEdge_sound h e, j.crosses (crossEdgeOK_once e) l⟩
  · rename_i c t tp f fp c' t' tp' f' fp'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨guards, lt⟩, lf⟩ := ok
    simp only [Jump.close, Jump.exec]
    cases v : x.regs 1 c with
    | poison => trivial
    | val b =>
      rcases guards with ⟨⟨⟨⟨rc, rfl⟩, rfl⟩, et⟩, ef⟩ | ⟨⟨⟨⟨rc, rfl⟩, rfl⟩, et⟩, ef⟩
      all_goals
        first
        | have r := h.related rc
          rw [v] at r
          rw [r.eq_of_val]
        | have r := h.flips c c' rc
          rw [v] at r
          have r : Refines (.val (b ^^^ 1)) (y.regs 1 c') := r
          rw [r.eq_of_val]
      all_goals
        rcases bit_cases b with rfl | rfl
        · exact ⟨_, rfl, rfl, crossEdge_sound h et, (j.taken (b := true) v (by decide)).crosses (crossEdgeOK_once et) lt⟩
        · exact ⟨_, rfl, rfl, crossEdge_sound h ef, (j.taken (b := false) v (by decide)).crosses (crossEdgeOK_once ef) lf⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, s⟩, cl⟩ := ok
    simp only [MemRel.closed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at cl
    refine ⟨_, rfl, ⟨rfl, seenAll_of h _ _ s⟩, fun st i o => ?_⟩
    have o : C.observes st = true := o
    refine j.bytes st i (fun m => ?_) fun d m has => ?_
    · rw [cl.1 st m] at o; cases o
    · have := cl.2 d m
      rw [← has.1, o] at this
      cases this

def MemoryBlockSim (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → MemRel) (D : Rel) (J : MemRel)
    (bo bn : MemoryBlock) : Prop :=
  ∀ so sn mo mn, D.Holds so sn → J.Holds so mo mn → ∀ m, MemoryRuns bn.insts ⟨sn, mn⟩ m →
    MemoryRuns bo.insts ⟨so, mo⟩ none ∨ ∃ x y, MemoryRuns bo.insts ⟨so, mo⟩ (some x) ∧ m = some y ∧
      MemoryAnswer C Γ Λ (bo.term.close (some x)) (bn.term.close (some y))

theorem MemoryBlockSim.mk {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D D' : Rel}
    {J₀ J : MemRel} {io inw : List MemoryInst} {xo xn : Jump} (insts : MemorySim D J₀ io inw D' J)
    (term : memoryTermOK C Γ Λ D' J xo xn = true) : MemoryBlockSim C Γ Λ D J₀ ⟨io, xo⟩ ⟨inw, xn⟩ := by
  intro so sn mo mn h j m run
  rcases insts so sn mo mn h j m run with u | ⟨x, y, a, e, ht, jt⟩
  · exact .inl u
  · exact .inr ⟨x, y, a, e, memoryTerm_sound ht jt term⟩

inductive MemoryBlocksSim (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → MemRel) :
    Nat → List MemoryBlock → List MemoryBlock → Prop where
  | nil (i : Nat) : MemoryBlocksSim C Γ Λ i [] []
  | cons {i : Nat} {bo bn : MemoryBlock} {os ns : List MemoryBlock} :
    MemoryBlockSim C Γ Λ (Γ i) (Λ i) bo bn → MemoryBlocksSim C Γ Λ (i+1) os ns →
      MemoryBlocksSim C Γ Λ i (bo :: os) (bn :: ns)

theorem MemoryBlocksSim.get {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {i : Nat} {os ns : List MemoryBlock}
    (h : MemoryBlocksSim C Γ Λ i os ns) :
    ∀ k bo, os[k]? = some bo → ∃ bn, ns[k]? = some bn ∧ MemoryBlockSim C Γ Λ (Γ (i+k)) (Λ (i+k)) bo bn := by
  induction h with
  | nil => intro k bo e; simp at e
  | @cons j _ _ _ _ b _ ih =>
    intro k bo e
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      exact ⟨_, rfl, b⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at e
      obtain ⟨bn, g, s⟩ := ih k bo e
      refine ⟨bn, by simpa using g, ?_⟩
      rw [show j + 1 + k = j + (k + 1) by omega] at s
      exact s

/-- **The composition theorem.** The registers and the memory of one execution are related at each block, so the
    observation at the return is joint. A loop needs no more: each execution of a block runs its accesses again. A fact
    of `Λ` at the head of a loop is one that the entry and each repetition give. At the entry of the function, the two
    sides have the same registers and bytes, and nothing else is known. -/
theorem MemoryProgram.refines_of_blocks {C : MemoryContract} {old new : MemoryProgram} (Γ : Nat → Rel)
    (Λ : Nat → MemRel) (entry : ((Γ 0).entryOK && (Λ 0).start) = true) (blocks : MemoryBlocksSim C Γ Λ 0 old.blocks new.blocks) :
    old.Refines C new := by
  simp only [Bool.and_eq_true] at entry
  obtain ⟨entry, start⟩ := entry
  simp only [MemRel.start, Bool.and_eq_true, List.isEmpty_iff] at start
  obtain ⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩ := start
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := MemoryObsRefines C)
    (is := init) (it := init) (A := fun z => C.Entry z.2)
    { V := StepRelated Γ Λ, rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ } fun z hz =>
      ⟨rfl, Rel.holds_entry entry z.1, ⟨rfl, hz.constant⟩, fun _ m => (nomatch s1 ▸ m), fun _ m => (nomatch s2 ▸ m),
        fun _ _ _ _ => .refl _, fun _ m => (nomatch s3 ▸ m), fun _ m => (nomatch s4 ▸ m), fun _ m => (nomatch s5 ▸ m),
        fun _ m => (nomatch s6 ▸ m), fun _ m => (nomatch s7 ▸ m)⟩
  intro c c' v
  obtain ⟨pc, hr, hm⟩ := v
  by_cases u : old.StepTo c .undef
  · exact .inl ⟨c, ⟨0, .refl _⟩, u, rfl⟩
  have key : ∀ r', new.StepTo c' r' → ∃ r, old.StepTo c r ∧ MemoryAnswer C Γ Λ r r' := by
    intro r' st
    cases eo : old.blocks[c.pc]? with
    | none => exact absurd (show old.StepTo c .undef from Or.inl ⟨eo, rfl⟩) u
    | some bo =>
      obtain ⟨bn, en, sim⟩ := blocks.get c.pc bo eo
      rw [Nat.zero_add] at sim
      rw [← pc] at en
      rcases st with ⟨g, _⟩ | ⟨b', m, g, run, z⟩
      · rw [en] at g; cases g
      · have same : bn = b' := Option.some.inj (en.symm.trans g)
        rw [← same] at run z
        rcases sim c.world.regs c'.world.regs c.world.mem c'.world.mem hr hm m run with u' | ⟨x, y, ro, e, a⟩
        · exact absurd (show old.StepTo c .undef from Or.inr ⟨bo, none, eo, u', rfl⟩) u
        · refine ⟨bo.term.close (some x), Or.inr ⟨bo, some x, eo, ro, rfl⟩, ?_⟩
          rw [z, e]
          exact a
  refine .inr ⟨fun st => ?_, fun o' st => ?_, fun t' st => ?_⟩
  · obtain ⟨r, hr, a⟩ := key .undef st
    cases r with
    | undef => exact u hr
    | done o => obtain ⟨_, e, _⟩ := a; cases e
    | next d => obtain ⟨_, e, _⟩ := a; cases e
  · obtain ⟨r, hr, a⟩ := key (.done o') st
    cases r with
    | undef => exact absurd hr u
    | done o =>
      obtain ⟨o1, e, rel⟩ := a
      cases e
      exact ⟨o, ⟨c, ⟨0, .refl _⟩, hr, rfl⟩, rel⟩
    | next d => obtain ⟨_, e, _⟩ := a; cases e
  · obtain ⟨r, hr, a⟩ := key (.next t') st
    cases r with
    | undef => exact absurd hr u
    | done o => obtain ⟨_, e, _⟩ := a; cases e
    | next d =>
      obtain ⟨d1, e, rel⟩ := a
      cases e
      exact ⟨1, d, .cons hr (.refl _), rel, .inl Nat.zero_lt_one⟩

end GMIR
