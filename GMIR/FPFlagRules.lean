import GMIR.FPWideRules

/-!
Rules for the instructions that stand for a fast-math flag (Phase 2.9, C2, 29C10 to 29C15).

**Selection.** The old function has choices for its flags, and a proof can select one result of each choice before it
compares the functions. `FPProgram.choose` writes this selection as a program:

| Old instruction | Selected instruction |
|---|---|
| `pick 1`: keep the operation, or use a rewrite | the constant 0 or 1 |
| `flip`, `hole` | a copy of the operand |

`FPProgram.choose_refines` proves that the old function has each execution of the selected one. So the rest of the proof is
about a program without these choices, and it uses the ordinary rules.

**Steps.** A mark that the new function also has stays in the selected program.

| Rule | Use |
|---|---|
| `mark` | the same flag on both sides, or fewer rewrite flags on the new side (`FPMark.covers`) |
| `newMark` | a mark of the new side whose result the old side does not have |
| `rewrite` | an `FPRewrite` on both sides with one text. The ordinary value and each operand must be related |
| `oldRewrite`, `newRewrite` | an `FPRewrite` of one side whose result the other side does not have |
| `constantMark` | `flip` of a constant gives the zero that the proof needs |
| `arm` | a G_SELECT of the old side with a known condition, after a selection |
| `arms` | a G_SELECT of the old side between one value and itself: the poison of a value flag |
-/

namespace GMIR
open RegionCore

/-! ## Selection -/

/-- One selection. `none` keeps the instruction. -/
def FPInst.choose (i : FPInst) : Option Nat → FPInst
  | none => i
  | some k => match i with
    | .base (.pick 1 d) => .base (.det ⟨1, d, .lit (BitVec.ofNat 1 k)⟩)
    | .mark m d s => .base (.det ⟨m.format.width, d, .input s⟩)
    | i => i

/-- The old instruction has each result of the selected one. -/
theorem FPInst.choose_run (env : FPEnv) (i : FPInst) (c : Option Nat) (s : Regs) (n : Nat) :
    ∃ m, (i.compile env).run s m = ((i.choose c).compile env).run s n := by
  cases c with
  | none => exact ⟨n, rfl⟩
  | some k =>
    simp only [FPInst.choose]
    split
    · exact ⟨k, rfl⟩
    · next m d x =>
      refine ⟨0, ?_⟩
      show some (s.set m.format.width d (siteValue m.format.width (m.run env) (0 % 2 ^ m.coins) (s m.format.width x))) =
        some (s.set m.format.width d (s m.format.width x))
      congr 2
      cases s m.format.width x with
      | poison => rfl
      | val v => simp only [siteValue, Nat.zero_mod, FPMark.run_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact ⟨n, rfl⟩

/-- One selection for each instruction. An instruction after the end of the list stays. -/
def chooseInsts : List FPInst → List (Option Nat) → List FPInst
  | i :: A, c :: cs => i.choose c :: chooseInsts A cs
  | A, _ => A

theorem chooseInsts_runs {env : FPEnv} : ∀ {A : List FPInst} {cs : List (Option Nat)} {s : Regs} {r : Option Regs},
    Runs (compileAll env (chooseInsts A cs)) s r → Runs (compileAll env A) s r
  | [], _, _, _, h => by simpa only [chooseInsts] using h
  | _ :: _, [], _, _, h => by simpa only [chooseInsts] using h
  | i :: A, c :: cs, s, r, h => by
    have h : Runs ((i.choose c).compile env :: compileAll env (chooseInsts A cs)) s r := h
    show Runs (i.compile env :: compileAll env A) s r
    cases h with
    | trap e => obtain ⟨m, q⟩ := i.choose_run env c s _; exact .trap (q.trans e)
    | cons e rest => obtain ⟨m, q⟩ := i.choose_run env c s _; exact .cons (q.trans e) (chooseInsts_runs rest)

def FPBlock.choose (b : FPBlock) (cs : List (Option Nat)) : FPBlock := ⟨chooseInsts b.insts cs, b.term⟩

def chooseBlocks : List FPBlock → List (List (Option Nat)) → List FPBlock
  | b :: bs, cs :: rest => b.choose cs :: chooseBlocks bs rest
  | bs, _ => bs

theorem FPInst.choose_direct (i : FPInst) (c : Option Nat) (h : i.direct = true) : (i.choose c).direct = true := by
  cases c with
  | none => exact h
  | some k => simp only [FPInst.choose]; split <;> first | rfl | exact h

theorem chooseInsts_direct : ∀ (A : List FPInst) (cs : List (Option Nat)), A.all FPInst.direct = true →
    (chooseInsts A cs).all FPInst.direct = true
  | [], _, _ => by simp only [chooseInsts, List.all_nil]
  | _ :: _, [], h => by simpa only [chooseInsts] using h
  | i :: A, c :: cs, h => by
    simp only [chooseInsts, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨i.choose_direct c h.1, chooseInsts_direct A cs h.2⟩

theorem chooseBlocks_direct : ∀ (bs : List FPBlock) (cs : List (List (Option Nat))), bs.all FPBlock.direct = true →
    (chooseBlocks bs cs).all FPBlock.direct = true
  | [], _, _ => by simp only [chooseBlocks, List.all_nil]
  | _ :: _, [], h => by simpa only [chooseBlocks] using h
  | b :: bs, c :: cs, h => by
    simp only [chooseBlocks, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨chooseInsts_direct b.insts c h.1, chooseBlocks_direct bs cs h.2⟩

theorem chooseBlocks_term : ∀ (bs : List FPBlock) (cs : List (List (Option Nat))),
    (chooseBlocks bs cs).map FPBlock.term = bs.map FPBlock.term
  | [], _ => by simp only [chooseBlocks]
  | _ :: _, [] => by simp only [chooseBlocks]
  | _ :: bs, _ :: cs => by simp only [chooseBlocks, List.map_cons, chooseBlocks_term bs cs]; rfl

theorem chooseBlocks_get : ∀ {bs : List FPBlock} {cs : List (List (Option Nat))} {pc : Nat} {b : FPBlock},
    (chooseBlocks bs cs)[pc]? = some b → ∃ a c, bs[pc]? = some a ∧ b = a.choose c
  | [], _, _, _, h => by simp only [chooseBlocks, List.getElem?_nil, reduceCtorEq] at h
  | a :: bs, [], pc, b, h => by
    simp only [chooseBlocks] at h
    exact ⟨b, [], h, by cases b with | mk A t => cases A <;> rfl⟩
  | a :: bs, c :: cs, 0, b, h => by
    simp only [chooseBlocks, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨a, c, rfl, h.symm⟩
  | _ :: bs, _ :: cs, pc + 1, b, h => by
    simp only [chooseBlocks, List.getElem?_cons_succ] at h ⊢
    exact chooseBlocks_get h

theorem chooseBlocks_none : ∀ {bs : List FPBlock} {cs : List (List (Option Nat))} {pc : Nat},
    (chooseBlocks bs cs)[pc]? = none → bs[pc]? = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simpa only [chooseBlocks] using h
  | _ :: _, _ :: _, 0, h => by simp only [chooseBlocks, List.getElem?_cons_zero, reduceCtorEq] at h
  | _ :: bs, _ :: cs, pc + 1, h => by
    simp only [chooseBlocks, List.getElem?_cons_succ] at h ⊢
    exact chooseBlocks_none h

/-- The program after the selection. -/
def FPProgram.choose (p : FPProgram) (cs : List (List (Option Nat))) : FPProgram where
  blocks := chooseBlocks p.blocks cs
  closed := by rw [chooseBlocks_term]; exact p.closed
  direct := chooseBlocks_direct p.blocks cs p.direct

theorem FPProgram.choose_step {p : FPProgram} {cs : List (List (Option Nat))} {env : FPEnv} {c : Config}
    {r : Step Config Obs} (h : ((p.choose cs).at env).StepTo c r) : (p.at env).StepTo c r := by
  have look : ∀ q : FPProgram, (q.at env).blocks[c.pc]? = (q.blocks[c.pc]?).map (FPBlock.at env) := fun q =>
    List.getElem?_map ..
  rcases h with ⟨none', e⟩ | ⟨b, m, get, run, e⟩
  · rw [look, Option.map_eq_none_iff] at none'
    exact .inl ⟨by rw [look, chooseBlocks_none none']; rfl, e⟩
  · rw [look, Option.map_eq_some_iff] at get
    obtain ⟨b', get, rfl⟩ := get
    obtain ⟨a, k, old, rfl⟩ := chooseBlocks_get get
    exact .inr ⟨a.at env, m, by rw [look p, old]; rfl, chooseInsts_runs run, e⟩

/-- The old function has each behavior of the selected program. -/
theorem FPProgram.choose_refines (p : FPProgram) (cs : List (List (Option Nat))) : p.Refines (p.choose cs) := by
  intro env
  refine ChoiceProgram.refines_of_steps (fun c c' => c = c') (fun _ => rfl) ?_
  rintro c _ rfl u r' st
  have st := FPProgram.choose_step st
  refine ⟨r', st, ?_⟩
  cases r' with
  | undef => exact absurd st u
  | done o => exact ⟨o, rfl, ObsRefines.refl o⟩
  | next d => exact ⟨d, rfl, rfl⟩

/-- A proof about the selected program is a proof about the old function. -/
theorem FPProgram.Refines.chosen {old mid new : FPProgram} (cs : List (List (Option Nat))) (h : mid.Refines new)
    (e : (old.choose cs).blocks = mid.blocks) : old.Refines new := by
  have same : old.choose cs = mid := by
    cases mid with
    | mk blocks closed direct => cases e; rfl
  exact (old.choose_refines cs).trans (same ▸ h)

/-! ## Steps -/

/-- The value that the mark writes with the choice number `n`. -/
def markValue (env : FPEnv) (m : FPMark) (x : Nat) (s : Regs) (n : Nat) : Value m.format.width :=
  siteValue m.format.width (m.run env) (n % 2 ^ m.coins) (s m.format.width x)

theorem mark_writes (env : FPEnv) (m : FPMark) (d x : Nat) :
    ((FPInst.mark m d x).compile env).Writes m.format.width d (markValue env m x) := fun _ _ => rfl

theorem mark_step (env : FPEnv) (m : FPMark) (d x n : Nat) (s : Regs) :
    Runs (compileAll env [.mark m d x]) s (some (s.set m.format.width d (markValue env m x s n))) :=
  Runs.one (mark_writes env m d x s n)

/-- A mark on both sides. The old side has each result of the new one. -/
theorem FPSim.mark {D D' : Rel} {F : List OldFact} (m k : FPMark) {d d' x y : Nat} (covers : m.covers k = true)
    (rel : D.related m.format.width x y = true)
    (ok : frameOK D [(m.format.width, d)] [(m.format.width, d')] [(m.format.width, d, d')] [] [] D' = true) :
    FPSim D F [.mark m d x] [.mark k d' y] D' (keepFacts [.mark m d x] F) := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  have e := e.symm.trans (mark_writes env k d' y sn n)
  have format := (FPMark.covers_run covers env 0 0).1
  have coins := (FPMark.covers_run covers env 0 0).2.1
  -- One old choice for the value of the operand.
  have value : ∃ j, GMIR.Refines (markValue env m x so j)
      (siteValue m.format.width (k.run env) (n % 2 ^ k.coins) (sn m.format.width y)) := by
    have r := hd.related rel
    cases v : so m.format.width x with
    | poison => exact ⟨0, by rw [markValue, v]; exact True.intro⟩
    | val b =>
      rw [v] at r
      rw [← (refines_iff.1 r).resolve_left (by simp)]
      rcases (FPMark.covers_run covers env b.toNat (n % 2 ^ k.coins)).2.2 with c | c
      · exact ⟨n, by rw [markValue, v]; simp only [siteValue, coins, c]; exact .refl _⟩
      · exact ⟨0, by rw [markValue, v]; simp only [siteValue, Nat.zero_mod, c]; exact .refl _⟩
  obtain ⟨j, ref⟩ := value
  have r := mark_step env m d x j so
  have write : rn = some (sn.set m.format.width d'
      (siteValue m.format.width (k.run env) (n % 2 ^ k.coins) (sn m.format.width y))) := by
    rw [format]; exact e
  refine .inr ⟨_, _, r, write, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (Regs.keep_one sn _ d' _) ?_ (by simp) (by simp)
  intro w a b mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  rw [Regs.set_same, Regs.set_same]
  exact ref

/-- A mark of the new side only. -/
theorem FPSim.newMark {D D' : Rel} {F : List OldFact} (m : FPMark) {d x : Nat}
    (ok : frameOK D [] [(m.format.width, d)] [] [] [] D' = true) : FPSim D F [] [.mark m d x] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  exact .inr ⟨so, _, .nil so, e.symm.trans (mark_writes env m d x sn n),
    hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) (by simp), hf⟩

/-! ### Rewrites without a rule -/

/-- The value that the instruction writes with the choice number `n`. -/
def rewriteValue (env : FPEnv) (R : FPRewrite) (x a b : Nat) (s : Regs) (n : Nat) : Value R.f.width :=
  siteValue₃ R.f.width (R.run env) (n % 2 ^ R.coins) (s R.f.width x) (s R.f.width a) (s R.f.width b)

theorem rewrite_writes (env : FPEnv) (R : FPRewrite) (d x a b : Nat) :
    ((FPInst.rewrite R d x a b).compile env).Writes R.f.width d (rewriteValue env R x a b) := fun _ _ => rfl

theorem rewrite_step (env : FPEnv) (R : FPRewrite) (d x a b n : Nat) (s : Regs) :
    Runs (compileAll env [.rewrite R d x a b]) s (some (s.set R.f.width d (rewriteValue env R x a b s n))) :=
  Runs.one (rewrite_writes env R d x a b s n)

/-- The same expression on both sides. The ordinary values are related, and so is each operand. -/
theorem FPSim.rewrite {D D' : Rel} {F : List OldFact} (R : FPRewrite) {d d' x x' a a' b b' : Nat}
    (rx : D.related R.f.width x x' = true) (ra : D.related R.f.width a a' = true) (rb : D.related R.f.width b b' = true)
    (ok : frameOK D [(R.f.width, d)] [(R.f.width, d')] [(R.f.width, d, d')] [] [] D' = true) :
    FPSim D F [.rewrite R d x a b] [.rewrite R d' x' a' b'] D' (keepFacts [.rewrite R d x a b] F) := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  have r := rewrite_step env R d x a b n so
  refine .inr ⟨_, _, r, e.symm.trans (rewrite_writes env R d' x' a' b' sn n), ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (Regs.keep_one sn _ d' _) ?_ (by simp) (by simp)
  intro w p q mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [Regs.set_same]
  exact siteValue₃_refines _ (hd.related rx) (hd.related ra) (hd.related rb)

/-- A rewrite of the old side that the proof does not select. -/
theorem FPSim.oldRewrite {D D' : Rel} {F : List OldFact} (R : FPRewrite) {d x a b : Nat}
    (ok : frameOK D [(R.f.width, d)] [] [] [] [] D' = true) :
    FPSim D F [.rewrite R d x a b] [] D' (keepFacts [.rewrite R d x a b] F) := by
  intro env so sn hd hf rn run
  cases run
  have r := rewrite_step env R d x a b 0 so
  exact .inr ⟨_, sn, r, rfl, hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) (by simp) (by simp) (by simp), hf.keep r⟩

/-- A rewrite of the new side with a result that nothing uses. -/
theorem FPSim.newRewrite {D D' : Rel} {F : List OldFact} (R : FPRewrite) {d x a b : Nat}
    (ok : frameOK D [] [(R.f.width, d)] [] [] [] D' = true) : FPSim D F [] [.rewrite R d x a b] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  exact .inr ⟨so, _, .nil so, e.symm.trans (rewrite_writes env R d x a b sn n),
    hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) (by simp), hf⟩

/-! ### Constants -/

/-- `flip` of the constant `n` gives the constant `c` with the choice `k`. The new side has `c` in each register of `ys`. -/
theorem FPSim.constantMark {D D' : Rel} {F : List OldFact} (f : FPFormat) {d x n k c : Nat} {ys : List Nat}
    (value : (flipRun f (n % 2 ^ f.width) (k % 2) == c) = true)
    (known : decide ((f.width, x, n) ∈ D.oldConst) = true)
    (same : (ys.all fun y => decide ((f.width, y, c) ∈ D.newConst)) = true)
    (ok : frameOK D [(f.width, d)] [] (ys.map fun y => (f.width, d, y)) [(f.width, d, c)] [] D' = true) :
    FPSim D F [.mark (.flip f) d x] [] D' (keepFacts [.mark (.flip f) d x] F) := by
  intro env so sn hd hf rn run
  cases run
  have r := mark_step env (.flip f) d x k so
  have v : markValue env (.flip f) x so k = constVal f.width c := by
    show siteValue f.width (flipRun f) (k % 2 ^ 1) (so f.width x) = _
    rw [hd.oldConst _ _ _ (of_decide_eq_true known)]
    simp only [siteValue, constVal, BitVec.toNat_ofNat, Nat.pow_one, eq_of_beq value]
  refine .inr ⟨_, sn, r, rfl, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) ?_ ?_ (by simp)
  · intro w a b m
    simp only [List.mem_map, Prod.mk.injEq] at m
    obtain ⟨y, m, rfl, rfl, rfl⟩ := m
    have g := List.all_eq_true.1 same y m
    have w : (so.set f.width d (markValue env (.flip f) x so k : Value f.width)) f.width d = constVal f.width c :=
      (Regs.set_same ..).trans v
    show GMIR.Refines ((so.set f.width d (markValue env (.flip f) x so k : Value f.width)) f.width d) _
    rw [w, hd.newConst _ _ _ (of_decide_eq_true g)]
    exact .refl _
  · intro w a b m
    simp only [List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨rfl, rfl, rfl⟩ := m
    exact (Regs.set_same ..).trans v

/-! ### A select on the old side

After a selection, one operand of a G_SELECT between two rewrites is unused, and the condition of a value flag gives poison or
the value. In both cases the new side can have no register for the other operands, so a rule about all operands does not apply. -/

private theorem select_step (env : FPEnv) (w d c a b : Nat) (s : Regs) :
    Runs (compileAll env [.base (.det ⟨w, d, .select (.input c) (.input a) (.input b)⟩)]) s
      (some (s.set w d (choose (s 1 c) (s w a) (s w b)))) := Runs.cons (n := 0) rfl (.nil _)

private theorem FPSim.pickArm {D D' : Rel} {F : List OldFact} {w d c a b x : Nat} {ys : List Nat}
    (value : ∀ so sn, D.Holds so sn → GMIR.Refines (choose (so 1 c) (so w a) (so w b)) (so w x))
    (rel : (ys.all fun y => D.related w x y) = true)
    (ok : frameOK D [(w, d)] [] (ys.map fun y => (w, d, y)) [] [] D' = true) :
    FPSim D F [.base (.det ⟨w, d, .select (.input c) (.input a) (.input b)⟩)] [] D'
      (keepFacts [.base (.det ⟨w, d, .select (.input c) (.input a) (.input b)⟩)] F) := by
  intro env so sn hd hf rn run
  cases run
  have r := select_step env w d c a b so
  refine .inr ⟨_, sn, r, rfl, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
  intro v e y m
  simp only [List.mem_map, Prod.mk.injEq] at m
  obtain ⟨y, m, rfl, rfl, rfl⟩ := m
  rw [Regs.set_same]
  exact (value so sn hd).trans (hd.related (List.all_eq_true.1 rel y m))

/-- The condition is the constant `k`. -/
theorem FPSim.arm {D D' : Rel} {F : List OldFact} (w : Nat) {d c a b k : Nat} {ys : List Nat}
    (known : decide ((1, c, k) ∈ D.oldConst) = true)
    (rel : (ys.all fun y => D.related w (if k % 2 = 1 then a else b) y) = true)
    (ok : frameOK D [(w, d)] [] (ys.map fun y => (w, d, y)) [] [] D' = true) :
    FPSim D F [.base (.det ⟨w, d, .select (.input c) (.input a) (.input b)⟩)] [] D'
      (keepFacts [.base (.det ⟨w, d, .select (.input c) (.input a) (.input b)⟩)] F) := by
  refine FPSim.pickArm (x := if k % 2 = 1 then a else b) (fun so sn hd => ?_) rel ok
  rw [hd.oldConst _ _ _ (of_decide_eq_true known)]
  by_cases h : k % 2 = 1
  · have e : BitVec.ofNat 1 k = 1#1 := by apply BitVec.eq_of_toNat_eq; simp [h]
    simp only [constVal, choose, e, h, ite_true]; exact .refl _
  · have e : BitVec.ofNat 1 k = 0#1 := by apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [constVal, choose, e, h, ite_false]; exact .refl _

/-- Both values are one register. The result is its value or poison. -/
theorem FPSim.arms {D D' : Rel} {F : List OldFact} (w : Nat) {d c a : Nat} {ys : List Nat}
    (rel : (ys.all fun y => D.related w a y) = true)
    (ok : frameOK D [(w, d)] [] (ys.map fun y => (w, d, y)) [] [] D' = true) :
    FPSim D F [.base (.det ⟨w, d, .select (.input c) (.input a) (.input a)⟩)] [] D'
      (keepFacts [.base (.det ⟨w, d, .select (.input c) (.input a) (.input a)⟩)] F) := by
  refine FPSim.pickArm (x := a) (fun so sn _ => ?_) rel ok
  cases so 1 c with
  | poison => exact True.intro
  | val v => simp only [choose, ite_self]; exact .refl _

end GMIR
