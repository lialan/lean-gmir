import GMIR.Commute
import GMIR.FPBlock
import GMIR.FPFlagRules
import GMIR.FPRefute

/-!
Claims under the licence of a rewrite flag.

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, "Rewrite-based flags".

A rewrite flag permits a second expression for the same value. The program has both expressions, a `pick 1` and a
G_SELECT between them. So the permitted results of a function are a finite union: one part for each value of the picks.
The flags of an instruction are also in the program, as the mark `hole` on its result (GMIR/FPFlag.lean).

| Name | Statement |
|---|---|
| `variants_behaviors` | the behaviors of a function are the union of the behaviors of its variants |
| `refinesOn_of_variants` | the old function permits the new one, if for EACH variant of the new function there is one selection of the old function that permits it |
| `FPInst.fix_run` | the old instruction has each result of the selected one. With `lower`, the licence of the new mark is a part of the old licence |
| `refutedOn_of_variants` | one result of the new function is not a result of ANY variant of the old function |

A mark of the new side holds for each value of `FPEnv.passive`. So a new flag has no proof, if no old instruction with this
flag gives the same value.
-/

namespace GMIR
open RegionCore

/-! ## Selection on the old side -/

inductive FPFix where
  | keep
  /-- The value of a `pick 1`. -/
  | pick (k : Nat)
  /-- The mark permits its operand. -/
  | drop
  /-- The mark permits each result of a mark with fewer flags. -/
  | lower (L : Licence)
  /-- The other order of the operands of a commutative operation (GMIR/Commute.lean). It needs no flag. -/
  | exchange

def FPInst.fix (i : FPInst) : FPFix → FPInst
  | .keep => i
  | .pick k => i.choose (some k)
  | .drop => i.choose (some 0)
  | .lower L => match i with
    | .mark (.hole M f) d s => if M.covers L then .mark (.hole L f) d s else i
    | i => i
  | .exchange => i.exchange

/-- The old instruction has each result of the selected one. -/
theorem FPInst.fix_run (env : FPEnv) (i : FPInst) (c : FPFix) (s : Regs) (n : Nat) :
    ∃ m, (i.compile env).run s m = ((i.fix c).compile env).run s n := by
  cases c with
  | keep => exact ⟨n, rfl⟩
  | pick k => exact i.choose_run env (some k) s n
  | drop => exact i.choose_run env (some 0) s n
  | exchange => exact i.exchange_run env s n
  | lower L =>
    simp only [FPInst.fix]
    split
    · next M f d x =>
      split
      · next h =>
        show ∃ m, some (s.set f.width d (siteValue f.width (holeRun env M) (m % 2 ^ (3 + f.width)) (s f.width x))) =
          some (s.set f.width d (siteValue f.width (holeRun env L) (n % 2 ^ (3 + f.width)) (s f.width x)))
        cases s f.width x with
        | poison => exact ⟨0, rfl⟩
        | val v =>
          rcases holeRun_covers h env v.toNat (n % 2 ^ (3 + f.width)) with e | e
          · exact ⟨n, by simp only [siteValue, e]⟩
          · exact ⟨0, by simp only [siteValue, Nat.zero_mod, e]⟩
      · exact ⟨n, rfl⟩
    · exact ⟨n, rfl⟩

def fixInsts : List FPInst → List FPFix → List FPInst
  | i :: A, c :: cs => i.fix c :: fixInsts A cs
  | A, _ => A

theorem fixInsts_runs {env : FPEnv} : ∀ {A : List FPInst} {cs : List FPFix} {s : Regs} {r : Option Regs},
    Runs (compileAll env (fixInsts A cs)) s r → Runs (compileAll env A) s r
  | [], _, _, _, h => by simpa only [fixInsts] using h
  | _ :: _, [], _, _, h => by simpa only [fixInsts] using h
  | i :: A, c :: cs, s, r, h => by
    have h : Runs ((i.fix c).compile env :: compileAll env (fixInsts A cs)) s r := h
    show Runs (i.compile env :: compileAll env A) s r
    cases h with
    | trap e => obtain ⟨m, q⟩ := i.fix_run env c s _; exact .trap (q.trans e)
    | cons e rest => obtain ⟨m, q⟩ := i.fix_run env c s _; exact .cons (q.trans e) (fixInsts_runs rest)

/-- A G_SELECT after the selection of its condition. -/
theorem choose_first {w : Nat} (a b : Value w) : choose (.val 1#1) a b = a := rfl
theorem choose_second {w : Nat} (a b : Value w) : choose (.val 0#1) a b = b := rfl

/-! ## Variants -/

/-- The two values of a `pick 1`. Each other instruction stays. -/
def FPInst.arms : FPInst → List FPInst
  | .base (.pick 1 d) => [.base (.det ⟨1, d, .lit 0#1⟩), .base (.det ⟨1, d, .lit 1#1⟩)]
  | i => [i]

theorem FPInst.arms_run {env : FPEnv} (i : FPInst) (s : Regs) (r : Option Regs) :
    (∃ n, (i.compile env).run s n = r) ↔ ∃ j ∈ i.arms, ∃ n, (j.compile env).run s n = r := by
  unfold FPInst.arms
  split
  · next d =>
    constructor
    · rintro ⟨n, e⟩
      by_cases h : n % 2 = 0
      · refine ⟨_, .head _, 0, e ▸ ?_⟩
        have v : BitVec.ofNat 1 n = 0#1 := by apply BitVec.eq_of_toNat_eq; simp [h]
        show some (s.set 1 d (.val 0#1)) = some (s.set 1 d (.val (BitVec.ofNat 1 n)))
        rw [v]
      · refine ⟨_, .tail _ (.head _), 0, e ▸ ?_⟩
        have v : BitVec.ofNat 1 n = 1#1 := by apply BitVec.eq_of_toNat_eq; simp; omega
        show some (s.set 1 d (.val 1#1)) = some (s.set 1 d (.val (BitVec.ofNat 1 n)))
        rw [v]
    · rintro ⟨j, m, n, e⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨0, e⟩
      · exact ⟨1, e⟩
  · simp only [List.mem_singleton, exists_eq_left]

/-- The instruction lists for all values of the marked picks. `bs` marks the picks to split. -/
def variants : List FPInst → List Bool → List (List FPInst)
  | i :: A, b :: bs => (if b then i.arms else [i]).flatMap fun j => (variants A bs).map (j :: ·)
  | A, _ => [A]

theorem runs_cons {i : ChoiceInst} {A : List ChoiceInst} {s : Regs} {r : Option Regs} :
    Runs (i :: A) s r ↔ ((∃ n, i.run s n = none) ∧ r = none) ∨ ∃ t, (∃ n, i.run s n = some t) ∧ Runs A t r := by
  constructor
  · intro h
    cases h with
    | trap e => exact .inl ⟨⟨_, e⟩, rfl⟩
    | cons e rest => exact .inr ⟨_, ⟨_, e⟩, rest⟩
  · rintro (⟨⟨n, e⟩, rfl⟩ | ⟨t, ⟨n, e⟩, rest⟩)
    · exact .trap e
    · exact .cons e rest

/-- An execution of the list is an execution of one variant, and the other way round. -/
theorem variants_runs {env : FPEnv} : ∀ {A : List FPInst} {bs : List Bool} {s : Regs} {r : Option Regs},
    Runs (compileAll env A) s r ↔ ∃ A' ∈ variants A bs, Runs (compileAll env A') s r
  | [], _, _, _ => by simp only [variants, List.mem_singleton, exists_eq_left]
  | _ :: _, [], _, _ => by simp only [variants, List.mem_singleton, exists_eq_left]
  | i :: A, b :: bs, s, r => by
    have arm : ∀ r, (∃ n, (i.compile env).run s n = r) ↔
        ∃ j ∈ (if b then i.arms else [i]), ∃ n, (j.compile env).run s n = r := by
      intro r
      cases b with
      | true => exact i.arms_run s r
      | false => simp only [Bool.false_eq_true, ite_false, List.mem_singleton, exists_eq_left]
    -- Each arm has at least one variant of the rest.
    have some' : ∃ A', A' ∈ variants A bs := by
      obtain ⟨r, run⟩ := Runs.total (compileAll env A) s
      obtain ⟨A', m, _⟩ := (variants_runs (bs := bs)).1 run
      exact ⟨A', m⟩
    show Runs (i.compile env :: compileAll env A) s r ↔ _
    rw [runs_cons]
    simp only [variants, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (⟨e, rfl⟩ | ⟨t, e, rest⟩)
      · obtain ⟨j, m, e⟩ := (arm _).1 e
        obtain ⟨A', m'⟩ := some'
        exact ⟨_, ⟨j, m, A', m', rfl⟩, runs_cons.2 (.inl ⟨e, rfl⟩)⟩
      · obtain ⟨j, m, e⟩ := (arm _).1 e
        obtain ⟨A', m', rest⟩ := (variants_runs (bs := bs)).1 rest
        exact ⟨_, ⟨j, m, A', m', rfl⟩, runs_cons.2 (.inr ⟨t, e, rest⟩)⟩
    · rintro ⟨_, ⟨j, m, A', m', rfl⟩, run⟩
      rcases runs_cons.1 run with ⟨e, rfl⟩ | ⟨t, e, rest⟩
      · exact .inl ⟨(arm _).2 ⟨j, m, e⟩, rfl⟩
      · exact .inr ⟨t, (arm _).2 ⟨j, m, e⟩, (variants_runs (bs := bs)).2 ⟨A', m', rest⟩⟩

/-! ## Behaviors of one block -/

/-- The behavior after the instructions of the block. -/
def blockEnd (tag : String) (obs : List (Nat × Nat)) : Option Regs → Outcome Empty Obs
  | none => .ub []
  | some t => .ret [] ⟨tag, obs.map fun (w, r) => ⟨w, r, t w r⟩⟩

theorem oneBlock_step {tag : String} {obs : List (Nat × Nat)} {A : List FPInst} {da : A.all FPInst.direct = true}
    {env : FPEnv} {z : Regs} {r : Step Config Obs} : ((oneBlock tag obs A da).at env).StepTo (Program.init z) r ↔
      ∃ m, Runs (compileAll env A) z m ∧ r = Jump.after (.ret tag obs) m := by
  constructor
  · rintro (⟨g, _⟩ | ⟨b, m, g, run, e⟩)
    · cases g
    · cases g; exact ⟨m, run, e⟩
  · rintro ⟨m, run, e⟩
    exact .inr ⟨_, m, rfl, run, e⟩

theorem oneBlock_behaviors {tag : String} {obs : List (Nat × Nat)} {A : List FPInst} {da : A.all FPInst.direct = true}
    {env : FPEnv} {z : Regs} {s : Outcome Empty Obs} :
    ((oneBlock tag obs A da).at env).machine.behaviors (Program.init z) s ↔
      ∃ m, Runs (compileAll env A) z m ∧ s = blockEnd tag obs m := by
  have last : ∀ {c}, ¬ ((oneBlock tag obs A da).at env).StepTo (Program.init z) (.next c) := by
    intro c st
    obtain ⟨m, _, e⟩ := oneBlock_step.1 st
    cases m <;> cases e
  have here : ∀ {t : Config}, ((oneBlock tag obs A da).at env).machine.Reaches (Program.init z) t →
      t = Program.init z := by
    rintro t ⟨n, st⟩
    cases n with
    | zero => exact (NMachine.Steps.zero_eq st).symm
    | succ n => obtain ⟨_, e, _⟩ := st.succ_cases; exact absurd e last
  constructor
  · intro h
    cases s with
    | ret l o =>
      obtain ⟨t, reach, st, log⟩ := h
      cases here reach
      obtain ⟨m, run, e⟩ := oneBlock_step.1 st
      cases log
      cases m with
      | none => cases e
      | some t => cases e; exact ⟨some t, run, rfl⟩
    | ub l =>
      obtain ⟨t, reach, st, log⟩ := h
      cases here reach
      obtain ⟨m, run, e⟩ := oneBlock_step.1 st
      cases log
      cases m with
      | none => exact ⟨none, run, rfl⟩
      | some t => cases e
    | div d =>
      obtain ⟨f, ⟨first, next⟩, _⟩ := h
      have st := next 0
      rw [first] at st
      exact absurd st last
  · rintro ⟨m, run, rfl⟩
    cases m with
    | none => exact ⟨_, ⟨0, .refl _⟩, oneBlock_step.2 ⟨none, run, rfl⟩, rfl⟩
    | some t => exact ⟨_, ⟨0, .refl _⟩, oneBlock_step.2 ⟨some t, run, rfl⟩, rfl⟩

theorem arms_direct {i : FPInst} (h : i.direct = true) : ∀ j ∈ i.arms, j.direct = true := by
  unfold FPInst.arms
  split
  · intro j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> rfl
  · intro j m; cases List.mem_singleton.1 m; exact h

theorem variants_direct : ∀ {A : List FPInst} {bs : List Bool}, A.all FPInst.direct = true →
    ∀ A' ∈ variants A bs, A'.all FPInst.direct = true
  | [], _, h, _, m => by simp only [variants, List.mem_singleton] at m; exact m ▸ h
  | _ :: _, [], h, _, m => by simp only [variants, List.mem_singleton] at m; exact m ▸ h
  | i :: A, b :: bs, h, _, m => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [variants, List.mem_flatMap, List.mem_map] at m
    obtain ⟨j, mj, A', m', rfl⟩ := m
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, variants_direct h.2 A' m'⟩
    cases b with
    | true => exact arms_direct h.1 j mj
    | false => cases List.mem_singleton.1 mj; exact h.1

/-- **The permitted set.** A function has exactly the behaviors of its variants, and there is a finite number of them. -/
theorem variants_behaviors {tag : String} {obs : List (Nat × Nat)} {A : List FPInst} (da : A.all FPInst.direct = true)
    (bs : List Bool) (env : FPEnv) (z : Regs) (s : Outcome Empty Obs) :
    ((oneBlock tag obs A da).at env).machine.behaviors (Program.init z) s ↔
      ∃ (A' : List FPInst) (m : A' ∈ variants A bs),
        ((oneBlock tag obs A' (variants_direct da A' m)).at env).machine.behaviors (Program.init z) s := by
  simp only [oneBlock_behaviors]
  constructor
  · rintro ⟨r, run, e⟩
    obtain ⟨A', m, run⟩ := (variants_runs (bs := bs)).1 run
    exact ⟨A', m, r, run, e⟩
  · rintro ⟨A', m, r, run, e⟩
    exact ⟨r, (variants_runs (bs := bs)).2 ⟨A', m, run⟩, e⟩

/-! ## Refinement -/

/-- For each new list there is a selection of the old side that permits it. -/
inductive Permitted (P : Regs → Prop) (tag : String) (obs : List (Nat × Nat)) (A : List FPInst) :
    List (List FPInst) → Prop
  | nil : Permitted P tag obs A []
  | cons {A' B' : List FPInst} {rest : List (List FPInst)} (cs : List FPFix) (same : fixInsts A cs = A')
    {da : A'.all FPInst.direct = true} {db : B'.all FPInst.direct = true}
    (h : (oneBlock tag obs A' da).RefinesOn (oneBlock tag obs B' db) P) (more : Permitted P tag obs A rest) :
    Permitted P tag obs A (B' :: rest)

theorem Permitted.get {P : Regs → Prop} {tag : String} {obs : List (Nat × Nat)} {A : List FPInst}
    {Bs : List (List FPInst)} (h : Permitted P tag obs A Bs) : ∀ B' ∈ Bs, ∃ (cs : List FPFix)
      (da : (fixInsts A cs).all FPInst.direct = true) (db : B'.all FPInst.direct = true),
      (oneBlock tag obs (fixInsts A cs) da).RefinesOn (oneBlock tag obs B' db) P := by
  induction h with
  | nil => intro _ m; cases m
  | @cons A' B' rest cs same da db h _ ih =>
    intro B'' m
    rcases List.mem_cons.1 m with rfl | m
    · subst same; exact ⟨cs, da, db, h⟩
    · exact ih B'' m

/-- **Refinement under a licence.** Each result of the new function is a member of the permitted set of the old one. -/
theorem refinesOn_of_variants {P : Regs → Prop} {tag : String} {obs : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (bs : List Bool)
    (h : Permitted P tag obs A (variants B bs)) : (oneBlock tag obs A da).RefinesOn (oneBlock tag obs B db) P := by
  intro env z hz
  refine ⟨NMachine.nonempty _, fun t ht => ?_⟩
  obtain ⟨m, run, rfl⟩ := oneBlock_behaviors.1 ht
  obtain ⟨B', mem, run⟩ := (variants_runs (bs := bs)).1 run
  obtain ⟨cs, da', db', r⟩ := h.get B' mem
  obtain ⟨s, hs, al⟩ := (r env z hz).2 _ (oneBlock_behaviors.2 ⟨m, run, rfl⟩)
  obtain ⟨m', run', e⟩ := oneBlock_behaviors.1 hs
  exact ⟨s, oneBlock_behaviors.2 ⟨m', fixInsts_runs run', e⟩, al⟩

theorem refines_of_variants {tag : String} {obs : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (bs : List Bool)
    (h : Permitted (fun _ => True) tag obs A (variants B bs)) :
    (oneBlock tag obs A da).Refines (oneBlock tag obs B db) :=
  refinesOn_of_variants bs h

/-! ## Refutation -/

/-- The selection that a row of choice numbers makes at the marked picks. -/
def fixesOf : List Bool → List Nat → List FPFix
  | b :: bs, ns => (if b then .pick (ns.headD 0 % 2) else .keep) :: fixesOf bs ns.tail
  | [], _ => []

/-- `FPProgram.refutes` against each of the old functions `olds`, with one execution of the new function. -/
def refutesEach (olds : List FPProgram) (new : FPProgram) (z : List (Nat × Nat × Nat)) (fuel : Nat)
    (coins : List (List Nat)) : Bool :=
  symNew new (fun en next => olds.all fun old => symOld old (fun eo => eo.clash en) fuel 0 (symEntry z) next)
    coins 0 (symEntry z) 1

/-- One behavior of the new function that no function of the list allows. -/
theorem refutesEach_sound {olds : List FPProgram} {new : FPProgram} {z : List (Nat × Nat × Nat)} {fuel : Nat}
    {coins : List (List Nat)} (h : refutesEach olds new z fuel coins = true) {env : FPEnv} (idle : env.Idle) :
    ∃ t, (new.at env).machine.behaviors (Program.init (entryRegs z)) t ∧ ∀ old ∈ olds, ∀ s,
      (old.at env).machine.behaviors (Program.init (entryRegs z)) s → ¬ s.Allows ObsRefines t := by
  have st := symEntry_ok z
  obtain ⟨en, ρ, src, g, be⟩ := symNew_ok idle st h
  have src := List.all_eq_true.1 src
  have st' : St ρ ρ.length (symEntry z) (entryRegs z) :=
    ⟨rfl, g.get st.zero, fun w i => (st.holds w i).grow g⟩
  have all : ∀ {t : Outcome Empty Obs} {old : FPProgram},
      (old.at env).AllDone (fun o => ¬ (Outcome.ret [] o : Outcome Empty Obs).Allows ObsRefines t) fuel
        (Program.init (entryRegs z)) → ∀ s, (old.at env).machine.behaviors (Program.init (entryRegs z)) s →
          ¬ s.Allows ObsRefines t := by
    intro t old done s hs al
    obtain ⟨o, e, no⟩ := done.returns s hs
    rw [e] at al
    exact no al
  cases en with
  | undef =>
    exact ⟨.ub [], be, fun old m => all
      (symOld_ok idle (ρ0 := ρ) (fun _ _ _ _ _ _ _ _ al => al) (.refl ρ) st' (src old m))⟩
  | done tag ys =>
    obtain ⟨o', bn, et, hy⟩ := be
    refine ⟨.ret [] o', bn, fun old m => all
      (symOld_ok idle (ρ0 := ρ) (fun ρ' g' tag' xs o c eo hx al => ?_) (.refl ρ) st' (src old m))⟩
    have al : ([] : List Empty) = [] ∧ ObsRefines o o' := al
    exact SEnd.clash_ok (g'.get st'.zero) eo hx et (hy.grow g') c al.2

/-- The function of each variant. A list that is not `direct` has no function, so it is not in the result. -/
def variantBlocks (tag : String) (obs : List (Nat × Nat)) (A : List FPInst) (bs : List Bool) : List FPProgram :=
  (variants A bs).filterMap fun A' => if h : A'.all FPInst.direct = true then some (oneBlock tag obs A' h) else none

/-- **Refutation under a licence.** One result of the new function is not a member of the permitted set of the old one. -/
theorem refutedOn_of_variants {P : Regs → Prop} {tag : String} {obs : List (Nat × Nat)} {A B B' : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} {db' : B'.all FPInst.direct = true}
    {z : List (Nat × Nat × Nat)} {fuel : Nat} {coins : List (List Nat)} (legal : P (entryRegs z)) (bs : List Bool)
    (cs : List FPFix) (same : fixInsts B cs = B')
    (h : refutesEach (variantBlocks tag obs A bs) (oneBlock tag obs B' db') z fuel coins = true) :
    (oneBlock tag obs A da).RefutedOn (oneBlock tag obs B db) P := by
  subst same
  intro env idle
  obtain ⟨t, ht, bad⟩ := refutesEach_sound h idle
  obtain ⟨m, run, e⟩ := oneBlock_behaviors.1 ht
  refine not_behaviorRefines legal (oneBlock_behaviors.2 ⟨m, fixInsts_runs run, e⟩) fun s hs => ?_
  obtain ⟨A', mem, hs⟩ := (variants_behaviors da bs env _ s).1 hs
  refine bad (oneBlock tag obs A' (variants_direct da A' mem)) (List.mem_filterMap.2 ⟨A', mem, ?_⟩) s hs
  rw [dite_eq_left (variants_direct da A' mem)]

end GMIR
