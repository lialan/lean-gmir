import GMIR.FPFusedSite
import GMIR.FPFlip

/-!
Programs with floating-point sites that Lean can print (Phase 2.9, A2).

`FPInst` adds conversion and canonicalize sites to `ChoiceInst`. It is syntax
only: `compile` gives the meaning with `ChoiceInst`, so there is one contract,
`ChoiceProgram.Refines`. The claim holds for EACH `FPEnv`, because the pin does
not give the "extra" NaN payloads of a target. A refutation also holds for each.

WAITS FOR 2.6 C2: automatic composition, refutation search and strict replay for
programs with choices. Until then a function with one of the two sites gets no
verdict. A function with bit operations only is a `Program`, and the production
path decides it. `Program.Refines` states the same claim: `fpProgram_det`.
-/

namespace GMIR
open Lean RegionCore

/-! ## Programs -/

inductive FPInst where
  | base (i : ChoiceInst)
  /-- G_FPEXT or G_FPTRUNC. Register `tmp` of width `b.coins` holds the choice. -/
  | cast (a b : FPFormat) (dst src tmp : Nat)
  /-- G_FCANONICALIZE. -/
  | canon (f : FPFormat) (dst src tmp : Nat)
  /-- G_FADD, G_FSUB, G_FMUL or G_FDIV on registers `a` and `b`. -/
  | arith (op : FPOp) (f : FPFormat) (dst a b tmp : Nat)
  /-- G_FSQRT. -/
  | root (f : FPFormat) (dst src tmp : Nat)
  /-- `cast` with the input mode `i` and the output mode `o`. The mode is a part of the
      program, so programs of two modes are different and a proof cannot serve both. -/
  | castIn (i o : Flush) (a b : FPFormat) (dst src tmp : Nat)
  /-- `canon` with a denormal mode. -/
  | canonIn (i o : Flush) (f : FPFormat) (dst src tmp : Nat)
  /-- G_FMA or G_FMAD on registers `a`, `b` and `c`. -/
  | fused (k : FPFused) (f : FPFormat) (dst a b c tmp : Nat)
  /-- One of the eight minimum and maximum operations on registers `a` and `b`. -/
  | extreme (op : FPExtreme) (f : FPFormat) (dst a b tmp : Nat)
  /-- The choice of `nsz` for one operand: a zero can have the other sign (GMIR/FPFlags.lean). -/
  | flip (f : FPFormat) (dst src tmp : Nat)

def FPInst.compile (env : FPEnv) : FPInst → List ChoiceInst
  | .base i => [i]
  | .cast a b dst src tmp => castSite env a b dst src tmp
  | .canon f dst src tmp => canonSite env f dst src tmp
  | .arith op f dst a b tmp => arithSite env op f dst a b tmp
  | .root f dst src tmp => rootSite env f dst src tmp
  | .castIn i o a b dst src tmp => castInSite env i o a b dst src tmp
  | .canonIn i o f dst src tmp => canonInSite env i o f dst src tmp
  | .fused k f dst a b c tmp => fusedSite env k f dst a b c tmp
  | .extreme op f dst a b tmp => extremeSite env op f dst a b tmp
  | .flip f dst src tmp => flipSite f dst src tmp

/-- The two forms of the default mode have one meaning. The importer writes the short one. -/
theorem FPInst.compile_ieee (env : FPEnv) (a b : FPFormat) (dst src tmp : Nat) :
    (FPInst.castIn .ieee .ieee a b dst src tmp).compile env = (FPInst.cast a b dst src tmp).compile env ∧
    (FPInst.canonIn .ieee .ieee a dst src tmp).compile env = (FPInst.canon a dst src tmp).compile env := by
  simp only [FPInst.compile, castInSite, castSite, canonInSite, canonSite, castIn_ieee, canonIn_ieee, and_self]

def compileAll (env : FPEnv) (A : List FPInst) : List ChoiceInst := A.flatMap (FPInst.compile env)

structure FPBlock where
  insts : List FPInst
  term : Jump

structure FPProgram where
  blocks : List FPBlock
  closed : closedTerms (blocks.map FPBlock.term) = true

def FPProgram.at (p : FPProgram) (env : FPEnv) : ChoiceProgram where
  blocks := p.blocks.map fun b => ⟨compileAll env b.insts, b.term⟩
  closed := by
    have h := p.closed
    rw [List.map_map]
    exact h

/-- The claim about two functions with floating-point sites. -/
def FPProgram.Refines (old new : FPProgram) : Prop := ∀ env, (old.at env).Refines (new.at env)

/-- No target can make the claim true. This is stronger than `¬ old.Refines new`. -/
def FPProgram.Refuted (old new : FPProgram) : Prop := ∀ env, ¬ (old.at env).Refines (new.at env)

theorem FPProgram.Refuted.not_refines {old new : FPProgram} (h : old.Refuted new) : ¬ old.Refines new :=
  fun r => h ⟨fun _ _ _ => false, fun _ => none, false, false⟩ (r _)

/-! ## Execution with listed choices -/

/-- The choice register is not the operand. -/
def FPInst.separate : FPInst → Bool
  | .base _ => true
  | .cast a b _ src tmp => !(a.width == b.coins && src == tmp)
  | .canon f _ src tmp | .root f _ src tmp => !(f.width == f.coins && src == tmp)
  | .arith _ f _ a b tmp => !(f.width == f.coins && (a == tmp || b == tmp))
  | .castIn _ _ a b _ src tmp => !(a.width == b.coins && src == tmp)
  | .canonIn _ _ f _ src tmp => !(f.width == f.coins && src == tmp)
  | .fused k f _ a b c tmp => !(f.width == k.coins f && (a == tmp || b == tmp || c == tmp))
  | .extreme _ f _ a b tmp => !(f.width == FPExtreme.coins f && (a == tmp || b == tmp))
  | .flip f _ src tmp => !(f.width == 1 && src == tmp)

def FPInst.step (env : FPEnv) (s : Regs) (n : Nat) : FPInst → Option Regs
  | .base i => i.run s n
  | .cast a b dst src tmp =>
    some (siteRegs a.width b.width b.coins (castRun env a b) dst src tmp s (n % 2 ^ b.coins))
  | .canon f dst src tmp =>
    some (siteRegs f.width f.width f.coins (canonRun env f) dst src tmp s (n % 2 ^ f.coins))
  | .arith op f dst a b tmp =>
    some (siteRegs₂ f.width f.width f.coins (arithRun env op f) dst a b tmp s (n % 2 ^ f.coins))
  | .root f dst src tmp =>
    some (siteRegs f.width f.width f.coins (rootRun env f) dst src tmp s (n % 2 ^ f.coins))
  | .castIn i o a b dst src tmp =>
    some (siteRegs a.width b.width b.coins (GMIR.castIn env i o a b) dst src tmp s (n % 2 ^ b.coins))
  | .canonIn i o f dst src tmp =>
    some (siteRegs f.width f.width f.coins (GMIR.canonIn env i o f) dst src tmp s (n % 2 ^ f.coins))
  | .fused k f dst a b c tmp =>
    some (siteRegs₃ f.width f.width (k.coins f) (fusedRun env k f) dst a b c tmp s (n % 2 ^ k.coins f))
  | .extreme op f dst a b tmp =>
    some (siteRegs₂ f.width f.width (FPExtreme.coins f) (extremeRun env op f) dst a b tmp s (n % 2 ^ FPExtreme.coins f))
  | .flip f dst src tmp => some (siteRegs f.width f.width 1 (flipRun f) dst src tmp s (n % 2 ^ 1))

/-- One choice number for each instruction. A missing number is 0. -/
def fpRun (env : FPEnv) : List FPInst → List Nat → Regs → Option Regs
  | [], _, s => some s
  | i :: rest, ns, s =>
    match i.step env s (ns.headD 0) with
    | none => none
    | some t => fpRun env rest ns.tail t

theorem FPInst.runs_iff {env : FPEnv} {i : FPInst} (sep : i.separate = true) {s : Regs}
    {r : Option Regs} : Runs (i.compile env) s r ↔ ∃ n, i.step env s n = r := by
  cases i with
  | base i =>
    constructor
    · exact fun h => h.single
    · rintro ⟨n, e⟩
      cases r with
      | none => exact .trap e
      | some t => exact Runs.one e
  | cast a b dst src tmp =>
    have ne : ¬ (a.width = b.coins ∧ src = tmp) := by
      rintro ⟨p, q⟩
      simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite ne).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ b.coins, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | canon f dst src tmp =>
    have ne : ¬ (f.width = f.coins ∧ src = tmp) := by
      rintro ⟨p, q⟩
      simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite ne).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ f.coins, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | arith op f dst a b tmp =>
    have ne : ¬ (f.width = f.coins ∧ a = tmp) ∧ ¬ (f.width = f.coins ∧ b = tmp) := by
      constructor <;> rintro ⟨p, q⟩ <;> simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite₂ ne.1 ne.2).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ f.coins, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | root f dst src tmp =>
    have ne : ¬ (f.width = f.coins ∧ src = tmp) := by
      rintro ⟨p, q⟩
      simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite ne).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ f.coins, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | castIn i o a b dst src tmp =>
    have ne : ¬ (a.width = b.coins ∧ src = tmp) := by
      rintro ⟨p, q⟩
      simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite ne).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ b.coins, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | canonIn i o f dst src tmp =>
    have ne : ¬ (f.width = f.coins ∧ src = tmp) := by
      rintro ⟨p, q⟩
      simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite ne).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ f.coins, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | fused k f dst a b c tmp =>
    have ne : ¬ (f.width = k.coins f ∧ a = tmp) ∧ ¬ (f.width = k.coins f ∧ b = tmp) ∧
        ¬ (f.width = k.coins f ∧ c = tmp) := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨p, q⟩ <;> simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite₃ ne.1 ne.2.1 ne.2.2).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ k.coins f, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | extreme op f dst a b tmp =>
    have ne : ¬ (f.width = FPExtreme.coins f ∧ a = tmp) ∧ ¬ (f.width = FPExtreme.coins f ∧ b = tmp) := by
      constructor <;> rintro ⟨p, q⟩ <;> simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite₂ ne.1 ne.2).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ FPExtreme.coins f, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩
  | flip f dst src tmp =>
    have ne : ¬ (f.width = 1 ∧ src = tmp) := by
      rintro ⟨p, q⟩
      simp [FPInst.separate, p, q] at sep
    refine (Runs.fpSite ne).trans ⟨?_, ?_⟩
    · rintro ⟨n, lt, e⟩
      exact ⟨n, by rw [e, FPInst.step, Nat.mod_eq_of_lt lt]⟩
    · rintro ⟨n, e⟩
      exact ⟨n % 2 ^ 1, Nat.mod_lt _ (Nat.two_pow_pos _), e.symm⟩

/-- The lists of choice numbers give all results of the instructions and no others. -/
theorem runs_fpRun {env : FPEnv} : ∀ {A : List FPInst}, A.all FPInst.separate = true → ∀ {s : Regs}
    {r : Option Regs}, Runs (compileAll env A) s r ↔ ∃ ns, fpRun env A ns s = r
  | [], _, s, r => by
    constructor
    · intro h; cases h; exact ⟨[], rfl⟩
    · rintro ⟨_, rfl⟩; exact .nil s
  | i :: A, sep, s, r => by
    simp only [List.all_cons, Bool.and_eq_true] at sep
    have split : compileAll env (i :: A) = i.compile env ++ compileAll env A := rfl
    rw [split]
    constructor
    · intro h
      rcases h.append_split with ⟨a, rfl⟩ | ⟨t, a, b⟩
      · obtain ⟨n, e⟩ := (FPInst.runs_iff sep.1).1 a
        exact ⟨[n], by simp only [fpRun, List.headD_cons, e]⟩
      · obtain ⟨n, e⟩ := (FPInst.runs_iff sep.1).1 a
        obtain ⟨ns, e'⟩ := (runs_fpRun sep.2).1 b
        exact ⟨n :: ns, by simp only [fpRun, List.headD_cons, List.tail_cons, e, e']⟩
    · rintro ⟨ns, e⟩
      cases h : i.step env s (ns.headD 0) with
      | none =>
        simp only [fpRun, h] at e
        subst e
        exact ((FPInst.runs_iff sep.1).2 ⟨_, h⟩).append_none _
      | some t =>
        simp only [fpRun, h] at e
        exact ((FPInst.runs_iff sep.1).2 ⟨_, h⟩).append ((runs_fpRun sep.2).2 ⟨_, e⟩)

/-! ## Proof rules -/

def FPSim (D : Rel) (A B : List FPInst) (D' : Rel) : Prop :=
  ∀ env, ChoicesSim D (compileAll env A) (compileAll env B) D'

theorem FPSim.nil (D : Rel) : FPSim D [] [] D := fun _ => .nil D

theorem FPSim.append {D D₁ D₂ : Rel} {A B A' B' : List FPInst} (h : FPSim D A B D₁)
    (g : FPSim D₁ A' B' D₂) : FPSim D (A ++ A') (B ++ B') D₂ := by
  intro env
  simp only [compileAll, List.flatMap_append]
  exact (h env).append (g env)

theorem compileAll_base (env : FPEnv) (A : List ChoiceInst) : compileAll env (A.map .base) = A := by
  induction A with
  | nil => rfl
  | cons i A ih => exact congrArg (i :: ·) ih

/-- Each rule of `GMIR/Choice.lean` holds for instructions without a floating-point site. -/
theorem FPSim.base {D D' : Rel} {A B : List ChoiceInst} (h : ChoicesSim D A B D') :
    FPSim D (A.map .base) (B.map .base) D' := by
  intro env
  rw [compileAll_base, compileAll_base]
  exact h

theorem siteValue_refines {v w : Nat} {run : Nat → Nat → Nat} (n : Nat) {x y : Value v}
    (r : GMIR.Refines x y) : GMIR.Refines (siteValue w run n x) (siteValue w run n y) := by
  rcases refines_iff.1 r with p | p
  · rw [p]; exact True.intro
  · rw [p]; exact Refines.refl _

/-- One site on both sides with related operands: the old choice is the new one. -/
theorem ChoicesSim.fpSite {D D' : Rel} {v w c d d' a b t u : Nat} {run : Nat → Nat → Nat}
    (rel : D.related v a b = true) (sa : ¬ (v = c ∧ a = t)) (sb : ¬ (v = c ∧ b = u))
    (ok : frameOK D [(c, t), (w, d)] [(c, u), (w, d')] [(w, d, d')] [] [] D' = true) :
    ChoicesSim D (fpSite v w c run d a t) (fpSite v w c run d' b u) D' := by
  intro so sn hd rn r
  obtain ⟨n, lt, e⟩ := (Runs.fpSite sb).1 r
  have ro : Runs (GMIR.fpSite v w c run d a t) so (some (siteRegs v w c run d a t so n)) :=
    (Runs.fpSite sa).2 ⟨n, lt, rfl⟩
  rw [e] at r
  refine .inr ⟨_, _, ro, e, ?_⟩
  refine hd.frame ok (fun _ _ no => ro.keep no) (fun _ _ no => r.keep no) ?_ (by simp) (by simp)
  intro w' x y mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [siteRegs, Regs.set_same]
  exact siteValue_refines n (hd.related rel)

theorem FPSim.cast {D D' : Rel} {a b : FPFormat} {d d' x y t u : Nat} (rel : D.related a.width x y = true)
    (sep : (!(a.width == b.coins && (x == t || y == u))) = true)
    (ok : frameOK D [(b.coins, t), (b.width, d)] [(b.coins, u), (b.width, d')] [(b.width, d, d')] [] [] D'
      = true) : FPSim D [.cast a b d x t] [.cast a b d' y u] D' := by
  intro env
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at sep
  simp only [compileAll, List.flatMap_cons, List.flatMap_nil, List.append_nil, FPInst.compile]
  exact .fpSite rel (fun ⟨p, q⟩ => sep.elim (· p) (·.1 q)) (fun ⟨p, q⟩ => sep.elim (· p) (·.2 q)) ok

theorem siteValue₂_refines {v w : Nat} {run : Nat → Nat → Nat → Nat} (n : Nat) {x x' y y' : Value v}
    (r : GMIR.Refines x x') (s : GMIR.Refines y y') :
    GMIR.Refines (siteValue₂ w run n x y) (siteValue₂ w run n x' y') := by
  rcases refines_iff.1 r with p | p
  · rw [p]; exact True.intro
  · rcases refines_iff.1 s with q | q
    · rw [q]; cases x <;> exact True.intro
    · rw [p, q]; exact Refines.refl _

/-- One arithmetic operation on both sides with related operands. -/
theorem FPSim.arith {D D' : Rel} {op : FPOp} {f : FPFormat} {d d' a a' b b' t u : Nat}
    (ra : D.related f.width a a' = true) (rb : D.related f.width b b' = true)
    (sa : (FPInst.arith op f d a b t).separate = true) (sb : (FPInst.arith op f d' a' b' u).separate = true)
    (ok : frameOK D [(f.coins, t), (f.width, d)] [(f.coins, u), (f.width, d')] [(f.width, d, d')] [] [] D'
      = true) : FPSim D [.arith op f d a b t] [.arith op f d' a' b' u] D' := by
  intro env so sn hd rn r
  have one : ∀ i : FPInst, compileAll env [i] = i.compile env := fun i => List.append_nil _
  rw [one] at r ⊢
  obtain ⟨n, e⟩ := (FPInst.runs_iff sb).1 r
  have ro := (FPInst.runs_iff (env := env) (s := so) sa).2 ⟨n, rfl⟩
  simp only [FPInst.step] at e ro
  rw [← e] at r
  refine .inr ⟨_, _, ro, e.symm, ?_⟩
  have ro' : Runs (arithSite env op f d a b t) so _ := ro
  have r' : Runs (arithSite env op f d' a' b' u) sn _ := r
  refine hd.frame ok (fun _ _ no => ro'.keep no) (fun _ _ no => r'.keep no) ?_ (by simp) (by simp)
  intro w' x y mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [siteRegs₂, Regs.set_same]
  exact siteValue₂_refines _ (hd.related ra) (hd.related rb)

/-- One square root on both sides with related operands. -/
theorem FPSim.root {D D' : Rel} {f : FPFormat} {d d' x y t u : Nat} (rel : D.related f.width x y = true)
    (sep : (!(f.width == f.coins && (x == t || y == u))) = true)
    (ok : frameOK D [(f.coins, t), (f.width, d)] [(f.coins, u), (f.width, d')] [(f.width, d, d')] [] [] D'
      = true) : FPSim D [.root f d x t] [.root f d' y u] D' := by
  intro env
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at sep
  simp only [compileAll, List.flatMap_cons, List.flatMap_nil, List.append_nil, FPInst.compile]
  exact .fpSite rel (fun ⟨p, q⟩ => sep.elim (· p) (·.1 q)) (fun ⟨p, q⟩ => sep.elim (· p) (·.2 q)) ok

/-- `FPSim.cast` in a denormal mode. The mode of the two sides is one. -/
theorem FPSim.castIn {D D' : Rel} {i o : Flush} {a b : FPFormat} {d d' x y t u : Nat}
    (rel : D.related a.width x y = true) (sep : (!(a.width == b.coins && (x == t || y == u))) = true)
    (ok : frameOK D [(b.coins, t), (b.width, d)] [(b.coins, u), (b.width, d')] [(b.width, d, d')] [] [] D'
      = true) : FPSim D [.castIn i o a b d x t] [.castIn i o a b d' y u] D' := by
  intro env
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at sep
  simp only [compileAll, List.flatMap_cons, List.flatMap_nil, List.append_nil, FPInst.compile]
  exact .fpSite rel (fun ⟨p, q⟩ => sep.elim (· p) (·.1 q)) (fun ⟨p, q⟩ => sep.elim (· p) (·.2 q)) ok

/-! ## Programs without a choice

A function whose floating-point operations are bit operations has no site. The
import writes it as a `Program`. These theorems state that the claim of the
production path about that program is the claim of this file. -/

def _root_.GMIR.Program.withFP (p : Program) : FPProgram where
  blocks := p.blocks.map fun b => ⟨b.insts.map fun i => .base (.det i), b.term⟩
  closed := by
    have h := p.closed
    rw [List.map_map]
    simpa [closedTerms, closedBlocks, Function.comp_def] using h

theorem Program.withFP_at (p : Program) (env : FPEnv) : p.withFP.at env = p.withChoices := by
  have e : p.withFP.at env = ⟨p.blocks.map Block.withChoices, p.withChoices.closed⟩ := by
    simp only [FPProgram.at, Program.withFP, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    show (⟨compileAll env (b.insts.map fun i => .base (.det i)), b.term⟩ : ChoiceBlock) = b.withChoices
    have s := compileAll_base env (b.insts.map ChoiceInst.det)
    rw [List.map_map] at s
    exact congrArg (ChoiceBlock.mk · b.term) s
  exact e

theorem fpProgram_det {old new : Program} : old.withFP.Refines new.withFP ↔ old.Refines new := by
  constructor
  · intro h
    have x := h ⟨fun _ _ _ => false, fun _ => none, false, false⟩
    rw [Program.withFP_at, Program.withFP_at] at x
    exact Program.withChoices_refines.1 x
  · intro h env
    rw [Program.withFP_at, Program.withFP_at]
    exact Program.withChoices_refines.2 h

/-- A refutation of the `Program` claim holds for each environment. -/
theorem fpProgram_det_refuted {old new : Program} : old.withFP.Refuted new.withFP ↔ ¬ old.Refines new := by
  constructor
  · exact fun h r => h.not_refines (fpProgram_det.2 r)
  · intro h env r
    rw [Program.withFP_at, Program.withFP_at] at r
    exact h (Program.withChoices_refines.1 r)

/-- The local claim of a changed region: it holds for each environment. -/
def FPValid (A B : List FPInst) (ins outs : List (Nat × Nat × Nat)) : Prop :=
  ∀ env, ChoiceValid (compileAll env A) (compileAll env B) ins outs

/-- The claim for one environment. `ns` are the new choices. One list `ms` of old choices must serve all outputs. -/
theorem ChoiceValid.of_fpRun {env : FPEnv} {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (sa : A.all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (H : ∀ so sn : Regs, (∀ x ∈ ins, GMIR.Refines (so x.1 x.2.1) (sn x.1 x.2.2)) → ∀ ns : List Nat,
      ∃ ms : List Nat, match fpRun env A ms so with
        | none => True
        | some to => ∃ tn, fpRun env B ns sn = some tn ∧
            ∀ o ∈ outs, GMIR.Refines (to o.1 o.2.1) (tn o.1 o.2.2)) :
    ChoiceValid (compileAll env A) (compileAll env B) ins outs := by
  intro so sn hin _ _ rn run
  obtain ⟨ns, e⟩ := (runs_fpRun sb).1 run
  obtain ⟨ms, h⟩ := H so sn hin ns
  cases o : fpRun env A ms so with
  | none => exact .inl ((runs_fpRun sa).2 ⟨ms, o⟩)
  | some to =>
    rw [o] at h
    obtain ⟨tn, en, out⟩ := h
    exact .inr ⟨to, tn, (runs_fpRun sa).2 ⟨ms, o⟩, e.symm.trans en, out⟩

theorem FPValid.of_coins {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (sa : A.all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (H : ∀ env (so sn : Regs), (∀ x ∈ ins, GMIR.Refines (so x.1 x.2.1) (sn x.1 x.2.2)) → ∀ ns : List Nat,
      ∃ ms : List Nat, match fpRun env A ms so with
        | none => True
        | some to => ∃ tn, fpRun env B ns sn = some tn ∧
            ∀ o ∈ outs, GMIR.Refines (to o.1 o.2.1) (tn o.1 o.2.2)) : FPValid A B ins outs :=
  fun env => ChoiceValid.of_fpRun sa sb (H env)

/-- The registers that an instruction writes. They do not depend on the environment. -/
def FPInst.defs : FPInst → List (Nat × Nat)
  | .base i => [i.def]
  | .cast _ b dst _ tmp => [(b.coins, tmp), (b.width, dst)]
  | .canon f dst _ tmp | .arith _ f dst _ _ tmp | .root f dst _ tmp => [(f.coins, tmp), (f.width, dst)]
  | .castIn _ _ _ b dst _ tmp => [(b.coins, tmp), (b.width, dst)]
  | .canonIn _ _ f dst _ tmp => [(f.coins, tmp), (f.width, dst)]
  | .fused k f dst _ _ _ tmp => [(k.coins f, tmp), (f.width, dst)]
  | .extreme _ f dst _ _ tmp => [(FPExtreme.coins f, tmp), (f.width, dst)]
  | .flip f dst _ tmp => [(1, tmp), (f.width, dst)]

theorem compileAll_defs (env : FPEnv) (A : List FPInst) :
    (compileAll env A).map ChoiceInst.def = A.flatMap FPInst.defs := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    have split : compileAll env (i :: A) = i.compile env ++ compileAll env A := rfl
    rw [split, List.map_append, ih, List.flatMap_cons]
    cases i <;> rfl

/-- The side condition of a changed region. The kernel can decide it. -/
def fpRegionOK (D : Rel) (A B : List FPInst) (ins outs : List (Nat × Nat × Nat)) (D' : Rel) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) &&
  frameOK D (A.flatMap FPInst.defs) (B.flatMap FPInst.defs) outs [] [] D'

theorem ChoicesSim.fpRegion {env : FPEnv} {D D' : Rel} {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (valid : ChoiceValid (compileAll env A) (compileAll env B) ins outs) (ok : fpRegionOK D A B ins outs D' = true) :
    ChoicesSim D (compileAll env A) (compileAll env B) D' := by
  refine .region valid ?_
  simp only [fpRegionOK, Bool.and_eq_true] at ok
  simp only [choiceRegionOK, compileAll_defs, ok.1, ok.2, subsetOf, List.all_nil, Bool.and_self]

theorem FPSim.region {D D' : Rel} {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (valid : FPValid A B ins outs) (ok : fpRegionOK D A B ins outs D' = true) : FPSim D A B D' :=
  fun env => .fpRegion (valid env) ok

theorem FPProgram.refines_at_of_block {env : FPEnv} {A B : List FPInst} {D : Rel} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true}
    (sim : ChoicesSim {} (compileAll env A) (compileAll env B) D) (term : termOK (fun _ => {}) D ja jb = true) :
    ((⟨[⟨A, ja⟩], ha⟩ : FPProgram).at env).Refines ((⟨[⟨B, jb⟩], hb⟩ : FPProgram).at env) :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide) (.cons (.mk sim term) (.nil _))

theorem FPProgram.refines_of_block {A B : List FPInst} {D : Rel} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true}
    (sim : FPSim {} A B D) (term : termOK (fun _ => {}) D ja jb = true) :
    (⟨[⟨A, ja⟩], ha⟩ : FPProgram).Refines ⟨[⟨B, jb⟩], hb⟩ :=
  fun env => FPProgram.refines_at_of_block (sim env) term

/-! ## Refutation -/

/-- One target execution from `z`, and a proof that no source execution from `z`
    allows it. `ns` is arbitrary: the proof covers each source choice. -/
theorem FPProgram.not_refines_of_block {env : FPEnv} {A B : List FPInst} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true} (z : Regs)
    (sa : A.all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (H : ∃ ms tn o', fpRun env B ms z = some tn ∧ jb.exec tn = .done o' ∧
      ∀ ns, ∃ to o, fpRun env A ns z = some to ∧ ja.exec to = .done o ∧ ¬ ObsRefines o o') :
    ¬ ((⟨[⟨A, ja⟩], ha⟩ : FPProgram).at env).Refines ((⟨[⟨B, jb⟩], hb⟩ : FPProgram).at env) := by
  obtain ⟨ms, tn, o', run, done, src⟩ := H
  have only : ∀ r, ((⟨[⟨A, ja⟩], ha⟩ : FPProgram).at env).StepTo (Program.init z) r →
      ∃ o, r = .done o ∧ ¬ ObsRefines o o' := by
    rintro r (⟨g, _⟩ | ⟨b, m, g, rs, e⟩)
    · cases g
    · cases g
      obtain ⟨ns, x⟩ := (runs_fpRun sa).1 rs
      obtain ⟨to, o, x', d, no⟩ := src ns
      refine ⟨o, ?_, no⟩
      rw [e, ← x]
      exact (congrArg (Jump.after ja) x').trans d
  refine ChoiceProgram.not_refines_of_allDone (z := z) (n := 1) (t := .ret [] o') ?_ ?_
  · refine ⟨fun st => ?_, fun o st al => ?_, fun d st => ?_⟩
    · obtain ⟨_, e, _⟩ := only _ st; cases e
    · obtain ⟨_, e, no⟩ := only _ st
      cases e
      exact no (al : ([] : List Empty) = [] ∧ ObsRefines o o').2
    · obtain ⟨_, e, _⟩ := only _ st; cases e
  · refine ⟨Program.init z, ⟨0, .refl _⟩, Or.inr ⟨_, some tn, rfl, (runs_fpRun sb).2 ⟨ms, run⟩, ?_⟩, rfl⟩
    exact done.symm

theorem FPProgram.refuted_of_block {A B : List FPInst} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true} (z : Regs)
    (sa : A.all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (H : ∀ env, ∃ ms tn o', fpRun env B ms z = some tn ∧ jb.exec tn = .done o' ∧
      ∀ ns, ∃ to o, fpRun env A ns z = some to ∧ ja.exec to = .done o ∧ ¬ ObsRefines o o') :
    (⟨[⟨A, ja⟩], ha⟩ : FPProgram).Refuted ⟨[⟨B, jb⟩], hb⟩ :=
  fun env => FPProgram.not_refines_of_block z sa sb (H env)

/-! ## Bit operations

The importer writes G_FNEG and G_FABS as integer instructions. These theorems
state that the instructions have the meaning of `FPBits.signOp`. The sign
operations change no other bit, so a signaling NaN stays signaling. -/

theorem neg_xor {w : Nat} (e : Env) (a : Expr w) :
    (Expr.bin .xor a (.lit (BitVec.intMin w))).eval e = FPBits.signOp true (a.eval e) := by
  simp only [Expr.eval]
  cases a.eval e <;> rfl

theorem abs_and {w : Nat} (e : Env) (a : Expr w) :
    (Expr.bin .and a (.lit (~~~(BitVec.intMin w)))).eval e = FPBits.signOp false (a.eval e) := by
  simp only [Expr.eval]
  cases a.eval e <;> rfl

/-- The masks that `integration/region_float.py` writes. -/
theorem sign_masks : ∀ f ∈ FPFormat.all, (BitVec.intMin f.width).toNat = 2 ^ (f.width - 1) ∧
    (~~~(BitVec.intMin f.width)).toNat = 2 ^ (f.width - 1) - 1 := by decide +kernel

/-! ## Report -/

def FPInst.json : FPInst → Json
  | .base i => i.json
  | .cast a b dst src tmp =>
    toJson [toJson "cast", toJson a.name, toJson b.name, toJson dst, toJson src, toJson tmp]
  | .canon f dst src tmp => toJson [toJson "canon", toJson f.name, toJson dst, toJson src, toJson tmp]
  | .arith op f dst a b tmp =>
    toJson [toJson "arith", toJson op.name, toJson f.name, toJson dst, toJson a, toJson b, toJson tmp]
  | .root f dst src tmp => toJson [toJson "root", toJson f.name, toJson dst, toJson src, toJson tmp]
  | .castIn i o a b dst src tmp =>
    toJson [toJson "castIn", toJson i.name, toJson o.name, toJson a.name, toJson b.name, toJson dst, toJson src,
      toJson tmp]
  | .canonIn i o f dst src tmp =>
    toJson [toJson "canonIn", toJson i.name, toJson o.name, toJson f.name, toJson dst, toJson src, toJson tmp]
  | .fused k f dst a b c tmp =>
    toJson [toJson "fused", toJson k.name, toJson f.name, toJson dst, toJson a, toJson b, toJson c, toJson tmp]
  | .extreme op f dst a b tmp =>
    toJson [toJson "extreme", toJson op.name, toJson f.name, toJson dst, toJson a, toJson b, toJson tmp]
  | .flip f dst src tmp => toJson [toJson "flip", toJson f.name, toJson dst, toJson src, toJson tmp]

/-- `integration/region_float.py` computes the same document from the graph. -/
def FPProgram.json (p : FPProgram) : Json :=
  Json.mkObj [("schema", "LeanFPProgram/v1"), ("blocks", toJson (p.blocks.map fun b =>
    Json.mkObj [("insts", toJson (b.insts.map FPInst.json)), ("term", b.term.json)]))]

end GMIR
