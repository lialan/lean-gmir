import GMIR.Match
import GMIR.FPMemory

/-!
Equal expressions in a function with more than one block, with loads and with stores.

`GMIR/Match.lean` compares two functions with one block, which start from one register file. Here the two functions are
lists of steps. A step is a list of instructions without an access, or one access on each side. A relation `Rel` between
the registers holds before and after each step, and at the start of each block. The check of a step starts from this
relation. So a rewrite of `GMIR/Licence.lean` can be a part of each step, and its operands can come from another step.

`flowOK` is the complete check. It has one certificate for each variant of the new side of each step. A certificate
selects a form of the OLD instructions of the same step. So a flag of one instruction permits nothing for another one.
-/

namespace GMIR
open RegionCore

/-! ## One list of instructions -/

/-- The registers of the two sides can differ at the start. -/
def Table.step (A B : List FPInst) : Table := { Table.of A B with shared := false }

/-- The pair holds for the final value of the new register: from the start, or because both values are one constant. -/
def startPairOK (D : Rel) (B : List FPInst) (p : Nat × Nat × Nat) : Bool :=
  (D.related p.1 p.2.1 p.2.2 && !(B.map FPInst.def).contains (p.1, p.2.2)) ||
  D.oldConst.any fun c => c.1 == p.1 && c.2.1 == p.2.1 && (literals B).contains (p.1, p.2.2, c.2.2)

/-- `ins` are the pairs that the links use, and `outs` are the new pairs after the step. -/
def linkedStepOK (D : Rel) (A B : List FPInst) (ls : List Link) (ins outs : List (Nat × Nat × Nat)) (D' : Rel) : Bool :=
  singleDefs B && ins.all (startPairOK D B) &&
  match matchRun (.step A B) A ls ⟨ins, D.oldConst⟩ with
  | some S => outs.all (fun o => S.related (.step A B) o.1 o.2.1 o.2.2) &&
      frameOK D (A.map FPInst.def) (B.map FPInst.def) outs S.consts [] D'
  | none => false

theorem startPairOK_spec {env : FPEnv} {D : Rel} {B : List FPInst} {p : Nat × Nat × Nat} (ok : startPairOK D B p = true)
    {so sn t : Regs} (hd : D.Holds so sn) (hr : Ran env B sn t) : Refines (so p.1 p.2.1) (t p.1 p.2.2) := by
  obtain ⟨w, a, b⟩ := p
  simp only [startPairOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at ok
  rcases ok with ⟨r, keep⟩ | ⟨⟨w', a', c⟩, m, ⟨rfl, rfl⟩, lit⟩
  · show Refines (so w a) (t w b)
    rw [hr.1 _ _ keep]
    exact hd.related r
  · show Refines (so w' a') (t w' b)
    rw [hd.oldConst _ _ _ m, literals_hold hr _ _ _ lit]
    exact .refl _

theorem FPSim.of_match {D D' : Rel} {A B : List FPInst} {ls : List Link} {ins outs : List (Nat × Nat × Nat)}
    (ok : linkedStepOK D A B ls ins outs D' = true) (same : matchedOld A ls = matchedNew B A ls) : FPSim D [] A B D' [] := by
  simp only [linkedStepOK, Bool.and_eq_true] at ok
  obtain ⟨⟨single, start⟩, ok⟩ := ok
  split at ok
  · next S run =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨out, frame⟩ := ok
    intro env so sn hd _ rn new
    obtain ⟨t, rfl, hr⟩ := ran single new
    have hroot : RootsAt (Table.step A B).root t := roots_hold hr fun _ _ _ m => by cases m
    have first : Linked.Holds ⟨ins, D.oldConst⟩ (Table.step A B) sn so t :=
      ⟨fun w a b m => startPairOK_spec (List.all_eq_true.1 start (w, a, b) m) hd hr, hd.oldConst, fun h => by cases h⟩
    rcases matchRun_sound (T := .step A B) hr hroot (fun i m => List.mem_map.2 ⟨i, m, rfl⟩) first run same with
      u | ⟨s, r, done⟩
    · exact .inl u
    · refine .inr ⟨s, t, r, rfl, hd.frame frame (fun w i no => r.keep ?_) hr.1
        (fun w a b m => done.related hr hroot (List.all_eq_true.1 out (w, a, b) m)) done.consts (by simp),
        fun _ m => by cases m⟩
      rw [compileAll_defs]
      exact no
  · cases ok

/-- **A step under a licence.** For each variant of the new instructions one selection of the old ones permits it. -/
theorem FPSim.of_variants {D D' : Rel} {A B : List FPInst} (bs : List Bool)
    (h : ∀ B' ∈ variants B bs, ∃ cs, FPSim D [] (fixInsts A cs) B' D' []) : FPSim D [] A B D' [] := by
  intro env so sn hd hf rn run
  obtain ⟨B', m, run⟩ := (variants_runs (bs := bs)).1 run
  obtain ⟨cs, sim⟩ := h B' m
  rcases sim env so sn hd hf rn run with u | ⟨to, tn, a, rest⟩
  · exact .inl (fixInsts_runs u)
  · exact .inr ⟨to, tn, fixInsts_runs a, rest⟩

/-! ## Steps and blocks -/

/-- The proof for one variant of the new side. -/
structure StepMatch where
  fix : List FPFix
  links : List Link
  ins : List (Nat × Nat × Nat)
  outs : List (Nat × Nat × Nat)

inductive FlowStep where
  | sites (A B : List FPInst) (bs : List Bool) (C : List StepMatch)
  | access (eo en : MemoryEffect)

def FlowStep.old : FlowStep → List FPMemoryInst
  | .sites A _ _ _ => A.map .fp
  | .access e _ => [.access e]

def FlowStep.new : FlowStep → List FPMemoryInst
  | .sites _ B _ _ => B.map .fp
  | .access _ e => [.access e]

def flowVariantsOK (D : Rel) (A : List FPInst) (D' : Rel) : List (List FPInst) → List StepMatch → Bool
  | [], [] => true
  | B :: Bs, c :: C => linkedStepOK D (fixInsts A c.fix) B c.links c.ins c.outs D' && flowVariantsOK D A D' Bs C
  | _, _ => false

def linkedOld (A : List FPInst) (C : List StepMatch) : List (List (Option FPInst)) :=
  C.map fun c => matchedOld (fixInsts A c.fix) c.links

def linkedNew (A : List FPInst) : List (List FPInst) → List StepMatch → List (List (Option FPInst))
  | B :: Bs, c :: C => matchedNew B (fixInsts A c.fix) c.links :: linkedNew A Bs C
  | _, _ => []

theorem flowVariantsOK_sound {D D' : Rel} {A : List FPInst} : ∀ {Bs : List (List FPInst)} {C : List StepMatch},
    flowVariantsOK D A D' Bs C = true → linkedOld A C = linkedNew A Bs C →
      ∀ B' ∈ Bs, ∃ cs, FPSim D [] (fixInsts A cs) B' D' []
  | [], _, _, _, _, m => by cases m
  | _ :: _, [], h, _, _, _ => by cases h
  | B :: Bs, c :: C, h, same, B', m => by
    simp only [flowVariantsOK, Bool.and_eq_true] at h
    simp only [linkedOld, List.map_cons, linkedNew, List.cons.injEq] at same
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨c.fix, .of_match h.1 same.1⟩
    · exact flowVariantsOK_sound h.2 same.2 B' m

/-- One access on each side, with equal widths and addresses. -/
def twinAccessOK (D : Rel) (eo en : MemoryEffect) (D' : Rel) : Bool :=
  (eo.kind == .load && en.kind == .load && twin D eo en && ({} : MemRel).clean eo &&
    ({} : MemRel).free (eo.w, eo.reg) && frameOK D [(eo.w, eo.reg)] [(en.w, en.reg)] [(eo.w, eo.reg, en.reg)] [] [] D' &&
    (({} : MemRel).loaded eo).implies {}) ||
  ((eo.kind == .store && en.kind == .store && eo.supported && twin D eo en && D.related eo.w eo.reg en.reg &&
    (({} : MemRel).stored eo (({} : MemRel).dirty.filter fun d => match eo.locate ({} : MemRel).facts with
        | some l => !l.covers d
        | none => true) ({} : MemRel).lost).implies {}) && D.implies D')

theorem twinAccessOK_sound {D D' : Rel} {eo en : MemoryEffect} (ok : twinAccessOK D eo en D' = true) :
    MemorySim D {} [.access eo] [.access en] D' {} := by
  rw [twinAccessOK, Bool.or_eq_true, Bool.and_eq_true (b := D.implies D')] at ok
  rcases ok with load | ⟨store, weak⟩
  · exact .load load
  · intro so sn mo mn hd hj r run
    rcases MemorySim.store store so sn mo mn hd hj r run with u | ⟨x, y, a, e, d, j⟩
    · exact .inl u
    · exact .inr ⟨x, y, a, e, d.weaken weak, j⟩

def FlowStep.ok (D : Rel) (D' : Rel) : FlowStep → Bool
  | .sites A B bs C => flowVariantsOK D A D' (variants B bs) C && ({} : MemRel).freeFP A && (({} : MemRel).forgetFP A).implies {}
  | .access eo en => twinAccessOK D eo en D'

def FlowStep.linksOld : FlowStep → List (List (Option FPInst))
  | .sites A _ _ C => linkedOld A C
  | .access _ _ => []

def FlowStep.linksNew : FlowStep → List (List (Option FPInst))
  | .sites A B bs C => linkedNew A (variants B bs) C
  | .access _ _ => []

theorem FlowStep.sound {D D' : Rel} {x : FlowStep} (ok : x.ok D D' = true) (same : x.linksOld = x.linksNew) :
    FPMemorySim D {} x.old x.new D' {} := by
  intro env
  cases x with
  | sites A B bs C =>
    simp only [FlowStep.ok, Bool.and_eq_true] at ok
    have sim := FPSim.of_variants bs (flowVariantsOK_sound ok.1.1 same)
    show MemorySim D {} (compileMemory env (A.map .fp)) (compileMemory env (B.map .fp)) D' {}
    rw [compileMemory_fp, compileMemory_fp]
    exact (FPMemoryStep.sites (env := env) sim (by simp only [Bool.and_eq_true]; exact ⟨ok.1.2, ok.2⟩)).plain
  | access eo en => exact twinAccessOK_sound ok

/-- The steps of a block, each one with the relation after it, and the two terminators. -/
structure FlowBlock where
  steps : List (FlowStep × Rel)
  old : Jump
  new : Jump

def FlowBlock.before (b : FlowBlock) : FPMemoryBlock := ⟨b.steps.flatMap (·.1.old), b.old⟩
def FlowBlock.after (b : FlowBlock) : FPMemoryBlock := ⟨b.steps.flatMap (·.1.new), b.new⟩

def flowStepsOK (D : Rel) : List (FlowStep × Rel) → Bool
  | [] => true
  | (x, D') :: xs => x.ok D D' && flowStepsOK D' xs

def flowLast (D : Rel) : List (FlowStep × Rel) → Rel
  | [] => D
  | (_, D') :: xs => flowLast D' xs

theorem flowStepsOK_sound : ∀ {xs : List (FlowStep × Rel)} {D : Rel}, flowStepsOK D xs = true →
    xs.flatMap (·.1.linksOld) = xs.flatMap (·.1.linksNew) → (∀ x ∈ xs, x.1.linksOld.length = x.1.linksNew.length) →
      FPMemorySim D {} (xs.flatMap (·.1.old)) (xs.flatMap (·.1.new)) (flowLast D xs) {}
  | [], D, _, _, _ => fun _ => MemorySim.nil D {}
  | (x, D') :: xs, D, ok, same, len => by
    simp only [flowStepsOK, Bool.and_eq_true] at ok
    simp only [List.flatMap_cons] at same ⊢
    obtain ⟨a, b⟩ := List.append_inj same (len _ (.head _))
    exact (FlowStep.sound ok.1 a).append (flowStepsOK_sound ok.2 b fun y m => len y (.tail _ m))

/-- The relation at the start of each block. A block without a row has the relation of the entry. -/
def flowRel (Γ : List Rel) (i : Nat) : Rel := Γ[i]?.getD {}

def flowBlocksOK (C : MemoryContract) (Γ : List Rel) : Nat → List FlowBlock → Bool
  | _, [] => true
  | i, b :: bs => flowStepsOK (flowRel Γ i) b.steps &&
      b.steps.all (fun x => x.1.linksOld.length == x.1.linksNew.length) &&
      memoryTermOK C (flowRel Γ) (fun _ => {}) (flowLast (flowRel Γ i) b.steps) {} b.old b.new && flowBlocksOK C Γ (i+1) bs

def flowOK (C : MemoryContract) (Γ : List Rel) (bs : List FlowBlock) : Bool :=
  (flowRel Γ 0).entryOK && flowBlocksOK C Γ 0 bs

/-- The instructions that the links compare, for the two sides. -/
def flowOld (bs : List FlowBlock) : List (List (List (Option FPInst))) := bs.map fun b => b.steps.flatMap (·.1.linksOld)
def flowNew (bs : List FlowBlock) : List (List (List (Option FPInst))) := bs.map fun b => b.steps.flatMap (·.1.linksNew)

theorem flowBlocksOK_sound {C : MemoryContract} {Γ : List Rel} {env : FPEnv} : ∀ {bs : List FlowBlock} {i : Nat},
    flowBlocksOK C Γ i bs = true → flowOld bs = flowNew bs →
      MemoryBlocksSim C (flowRel Γ) (fun _ => {}) i (bs.map fun b => b.before.at env) (bs.map fun b => b.after.at env)
  | [], i, _, _ => .nil i
  | b :: bs, i, ok, same => by
    simp only [flowBlocksOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    simp only [flowOld, flowNew, List.map_cons, List.cons.injEq] at same
    exact .cons (.mk (flowStepsOK_sound ok.1.1.1 same.1 ok.1.1.2 env) ok.1.2) (flowBlocksOK_sound ok.2 same.2)

/-- **The claim of a generated file.** Each block of the old function permits the same block of the new one. -/
theorem FPMemoryProgram.refines_of_flow {C : MemoryContract} (Γ : List Rel) (bs : List FlowBlock) {old new : FPMemoryProgram}
    (before : old.blocks = bs.map FlowBlock.before) (after : new.blocks = bs.map FlowBlock.after)
    (ok : flowOK C Γ bs = true) (same : flowOld bs = flowNew bs) : old.Refines C new := by
  intro env
  simp only [flowOK, Bool.and_eq_true] at ok
  refine MemoryProgram.refines_of_blocks (flowRel Γ) (fun _ => {}) ?_ ?_
  · rw [ok.1]; rfl
  · show MemoryBlocksSim C (flowRel Γ) (fun _ => {}) 0 (old.blocks.map fun b => ⟨compileMemory env b.insts, b.term⟩)
      (new.blocks.map fun b => ⟨compileMemory env b.insts, b.term⟩)
    rw [before, after, List.map_map, List.map_map]
    exact flowBlocksOK_sound ok.2 same

/-- The first certificate of a step is the one for the ordinary form of the new instructions. -/
def flowUsesLicence (bs : List FlowBlock) : Bool :=
  bs.any fun b => b.steps.any fun x => match x.1 with
    | .sites _ _ _ C => match C with
      | c :: _ => c.fix.any fun | .pick k => k % 2 == 1 | _ => false
      | [] => false
    | .access _ _ => false

/-- The instructions of one function without the accesses. `GMIR/Reassoc.lean` reads the groupings from them. -/
def FPMemoryProgram.sites (p : FPMemoryProgram) : List FPInst :=
  p.blocks.flatMap fun b => b.insts.filterMap fun | .fp i => some i | .access _ => none

end GMIR
