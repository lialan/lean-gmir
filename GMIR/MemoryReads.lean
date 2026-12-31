import GMIR.MemoryLoad

namespace GMIR
open RegionCore

/-- Check a common prefix of plain loads and deterministic address calculations.
    Both programs must execute the entire prefix, including unused range checks. -/
def sameReadsOK : List MemoryInst → Bool
  | [] => true
  | .pure (.det i) :: xs =>
    sameOK {} i {} &&
    (({} : MemRel).freeAll [.det i] && (MemRel.afterAll [.det i] {}).implies {}) &&
    sameReadsOK xs
  | .access e :: xs =>
    (e.kind == .load && twin {} e e && ({} : MemRel).clean e &&
     ({} : MemRel).free (e.w, e.reg) &&
     frameOK {} [(e.w, e.reg)] [(e.w, e.reg)] [(e.w, e.reg, e.reg)] [] [] {} &&
     (({} : MemRel).loaded e).implies {}) && sameReadsOK xs
  | _ => false

theorem MemorySim.sameReads {xs : List MemoryInst} (ok : sameReadsOK xs = true) :
    MemorySim {} {} xs xs {} {} := by
  induction xs with
  | nil => exact .nil _ _
  | cons x xs ih =>
    cases x with
    | access e =>
      obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp ok
      exact (MemorySim.load (eo := e) (en := e) (D' := {}) (J' := {}) (by simpa only [Bool.and_self] using h)).append (ih t)
    | pure i =>
      cases i with
      | det i =>
        simp only [sameReadsOK, Bool.and_eq_true] at ok
        have step : InstsSim {} [i] [i] {} := .step ok.1.1
        exact (MemorySim.pure (J := {}) (J' := {}) (.det step) (Bool.and_eq_true_iff.mpr ok.1.2)).append (ih ok.2)
      | _ => contradiction

/-- Run the source computation to record its bit facts before matching
    a shorter target read. The frame must hide every written location. -/
theorem InstsSim.oldBody {D : Rel} {A : List Inst} (ok : frameOK D (A.map Inst.def) [] [] [] [] D = true) :
    InstsSim D A [] D := by
  intro so sn hd t e
  rw [execInsts_pure e]
  exact ⟨sn, rfl, hd.frame ok (pureExec_keep A so) (fun _ _ _ => rfl) (by simp) (by simp) (by simp)⟩

/-- A source-only load changes a register that the target cannot read.
    Run the region on equal input files, then use monotonicity of the target
    with that register hidden. Neither step discards the source access. -/
theorem InstsSim.hideInputs {A B : List Inst} {k m : Nat}
    (sim : InstsSim {} A B {kill := k})
    (ok : chunkOK {kill := m} B = true) :
    InstsSim {kill := m} A B {kill := k ||| m} := by
  intro so sn hd t run
  obtain ⟨u, eu, hu⟩ := sim so so (Rel.holds_entry rfl so) t run
  obtain ⟨v, ev, hv⟩ := InstsSim.same ok so sn hd u eu
  refine ⟨v, ev, ?_⟩
  refine ⟨?_, by simp, by simp, by simp, by simp⟩
  intro w i h
  simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h
  exact (hu.free w i h.1).trans (hv.free w i h.2)

/-- Match each choice with the same target choice after lowering both
    continuations. The check includes deterministic instructions and traps. -/
def sameChoicesOK : List ChoiceInst → Bool
  | [] => true
  | .det i :: xs => sameOK {} i {} && sameChoicesOK xs
  | i :: xs => siteOK {} i i {} && sameChoicesOK xs

theorem ChoicesSim.sameCode {xs : List ChoiceInst} (ok : sameChoicesOK xs = true) :
    ChoicesSim {} xs xs {} := by
  induction xs with
  | nil => exact .nil _
  | cons x xs ih =>
    cases x with
    | det i =>
      obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp ok
      have step : InstsSim {} [i] [i] {} := .step h
      exact (ChoicesSim.det step).append (ih t)
    | _ =>
      obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp ok
      exact (ChoicesSim.same h).append (ih t)

/-- Compare only determined output bits. On the target, read the same root
    as the source result so that source poison needs no target assumption. -/
def sameReadResult (A B : List ChoiceInst) (o : Nat × Nat × Nat) : Bool :=
  match factsAfter A (fun w q => some (Fact.self w q)) o.1 o.2.1 with
  | none => false
  | some f =>
    let look := fun w q => if f.root = some (w, q) then some (Fact.self w q) else none
    match factsAfter B look o.1 o.2.2 with
    | none => false
    | some g => f.same g o.1

/-- Arbitrary target choices are harmless when every observed bit follows
    from the common inputs. One source run serves the entire output tuple. -/
theorem ChoicesSim.readResults {D' : Rel} {A B : List ChoiceInst} (outs : List (Nat × Nat × Nat))
    (ok : (totalList B && outs.all (sameReadResult A B) &&
      frameOK {} (A.map ChoiceInst.def) (B.map ChoiceInst.def) outs [] [] D') = true) :
    ChoicesSim {} A B D' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  intro so sn hd rn run
  obtain ⟨tn, rfl⟩ := totalList_runs ok.1.1 run
  have src := runs_runWith A [] so
  cases h : runWith A [] so with
  | none => rw [h] at src; exact .inl src
  | some t =>
    rw [h] at src
    refine .inr ⟨t, tn, src, rfl, hd.frame ok.2 (fun _ _ k => src.keep k)
      (fun _ _ k => run.keep k) (fun w a b m => ?_) (by simp) (by simp)⟩
    have bits := ok.1.2 (w, a, b) m
    simp only [sameReadResult] at bits
    split at bits
    · contradiction
    rename_i f ef
    have old := factsAfter_sound (s := so) (fun w q _ e => by cases e; exact Fact.self_of so w q) src w a f ef
    by_cases dead : (Fact.mk f.root []).source so = none
    · rw [old.dead dead]; exact True.intro
    split at bits
    · contradiction
    rename_i g eg
    refine Fact.same_refines bits old (factsAfter_sound (fun v r k e => ?_) run w b g eg)
    split at e
    · rename_i root
      cases e
      rcases refines_iff.mp (hd.free v r (by simp)) with p | p
      · exact absurd (by simp [Fact.source, root, p]) dead
      · rw [← p]; exact Fact.self_of so v r
    · contradiction

/-- Removing an outer poison condition can only refine the source. The
    target keeps all its conditions, including checks of undefined bits. -/
def Expr.withoutGuard : {w : Nat} → Expr w → Expr w
  | _, .requireBit _ x => x
  | _, e => e

private theorem guardEval {w : Nat} (x : Expr w) (e : Env) :
    Refines (x.eval e) (x.withoutGuard.eval e) ∧ x.traps e = x.withoutGuard.traps e := by
  cases x <;> try exact ⟨.refl _, rfl⟩
  rename_i c a
  refine ⟨?_, rfl⟩
  simp only [Expr.withoutGuard, Expr.eval, requireBit, refines_iff]
  cases c.eval e <;> simp [choose]
  grind

def Inst.withoutGuard (i : Inst) : Inst := {i with e := i.e.withoutGuard}

private theorem relaxStep (i : Inst) (ok : sameOK {} i.withoutGuard {} = true) :
    InstsSim {} [i] [i.withoutGuard] {} := by
  simp only [sameOK, Inst.withoutGuard, Bool.and_eq_true] at ok
  intro so sn hd to run
  obtain ⟨he, ht⟩ := guardEval i.e so.env
  simp only [Inst.withoutGuard, execInsts, Inst.exec, ht] at run ⊢
  by_cases t : i.e.withoutGuard.traps so.env = true
  · simp [t] at run
  simp only [t] at run
  have t' := Expr.traps_mono hd.env i.e.withoutGuard ok.1 (by simpa using t)
  simp only [t', Bool.false_eq_true, ite_false]
  cases run
  refine ⟨_, rfl, ?_, by simp, by simp, by simp, by simp⟩
  intro v r _
  by_cases m : v = i.w ∧ r = i.dst
  · obtain ⟨rfl, rfl⟩ := m
    simp only [Regs.set_same]
    exact he.trans (Expr.eval_mono hd.env i.e.withoutGuard ok.1)
  · rw [Regs.set_other _ _ _ _ _ _ m, Regs.set_other _ _ _ _ _ _ m]
    exact hd.free v r (by simp)

private theorem relaxBody {A : List Inst} (ok : chunkOK {} (A.map Inst.withoutGuard) = true) :
    InstsSim {} A (A.map Inst.withoutGuard) {} := by
  induction A with
  | nil => exact .nil _
  | cons i A ih =>
    simp only [chunkOK, List.map, List.all_cons, Bool.and_eq_true] at ok
    exact (relaxStep i ok.1).append (ih ok.2)

theorem ChoicesSim.guardedReads {A : List Inst} {B : List ChoiceInst} {k : Nat}
    (ok : chunkOK {} (A.map Inst.withoutGuard) = true)
    (sim : ChoicesSim {} ((A.map Inst.withoutGuard).map ChoiceInst.det) B {kill := k}) :
    ChoicesSim {} (A.map ChoiceInst.det) B {kill := k} := by
  intro so sn hd rn run
  have front := ChoicesSim.det (relaxBody ok) so so (Rel.holds_entry rfl so)
  rcases sim so sn hd rn run with fail | ⟨u, v, src, rfl, post⟩
  · rcases front _ fail with h | ⟨_, _, _, h, _⟩
    · exact .inl h
    · cases h
  · rcases front _ src with h | ⟨t, u', h, e, hu⟩
    · exact .inl h
    cases e
    refine .inr ⟨t, v, h, rfl, ?_, by simp, by simp, by simp, by simp⟩
    exact fun w r p => (hu.free w r (by simp)).trans (post.free w r p)

/-- A single volatile read in global address space 1 followed by a pure
    continuation. The address is an incoming 64-bit register. A vector
    requests one transaction and receives one value per lane. -/
structure VolatileRead where
  addr : Nat
  align : Nat
  width : Nat
  lanes : Nat
  dst : Nat

/-- The externally visible request. Poison, misalignment and address wrap
    have no defined continuation. -/
def VolatileRead.request (r : VolatileRead) (z : Regs) : Option (Nat × Nat × Nat × Nat) :=
  match z 64 r.addr with
  | .poison => none
  | .val a =>
    if a.toNat % r.align = 0 ∧ a.toNat + r.width / 8 * r.lanes ≤ 2^64 then
      some (a.toNat, r.align, r.width, r.lanes)
    else none

def VolatileRead.resume (r : VolatileRead) (z : Regs) (reply : Nat → Value r.width) : Regs :=
  (List.range r.lanes).foldl (fun s k => s.set r.width (r.dst + k) (reply k)) z

/-- Both programs must issue the same request. The environment can fault
    or stop at that point on either side. For every successful response,
    compare the continuations with that very response, including poison.
    There are no further memory accesses. -/
def VolatileRead.RefinesWith (a b : VolatileRead) (continuation : (Regs → Prop) → Prop) : Prop :=
  a.dst = b.dst ∧ ∀ z, a.request z = b.request z ∧
    ∀ reply : Nat → Value a.width, (a.request z).isSome = true →
      continuation (fun s => s = a.resume z reply)

def VolatileRead.Refines (a b : VolatileRead) (p q : Program) : Prop :=
  a.RefinesWith b (p.RefinesOn q)

/-- The same statement for the entry states in `A`. The reply is not a part of the entry state. -/
def VolatileRead.RefinesWithOn (a b : VolatileRead) (A : Regs → Prop) (continuation : (Regs → Prop) → Prop) : Prop :=
  a.dst = b.dst ∧ ∀ z, A z → a.request z = b.request z ∧
    ∀ reply : Nat → Value a.width, (a.request z).isSome = true →
      continuation (fun s => s = a.resume z reply)

theorem VolatileRead.RefinesWith.restrict {a b : VolatileRead} {A : Regs → Prop}
    {continuation : (Regs → Prop) → Prop} (h : a.RefinesWith b continuation) : a.RefinesWithOn b A continuation :=
  ⟨h.1, fun z _ => h.2 z⟩

/-- A counterexample in the entry states of `A` is also a counterexample to the statement for each entry state. -/
theorem VolatileRead.not_refinesWith_of_on {a b : VolatileRead} {A : Regs → Prop}
    {continuation : (Regs → Prop) → Prop} (h : ¬ a.RefinesWithOn b A continuation) : ¬ a.RefinesWith b continuation :=
  fun g => h g.restrict

theorem VolatileRead.sameChoices {r : VolatileRead} {p q : ChoiceProgram} (h : p.Refines q) :
    r.RefinesWith r (p.RefinesOn q) :=
  ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ => h _ trivial⟩⟩

theorem VolatileRead.same {r : VolatileRead} {p q : Program} (h : p.Refines q) :
    r.Refines r p q :=
  ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ => h _ trivial⟩⟩

end GMIR
