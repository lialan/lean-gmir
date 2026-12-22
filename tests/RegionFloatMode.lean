import GMIR.FPModeTrip
import GMIR.FPRound
import Lean.Elab.Tactic.ElabTerm

/-!
Rounding and denormal modes in complete functions (Phase 2.9, 29A09 to 29A11).

Each program is the import of one side of a pair in tests/mode_cases.py. tests/test_float_env.py
compares the lists. The mode is a part of each program (`castIn`, `canonIn`). Each theorem holds for
EACH `FPEnv`. A refutation covers each choice of the source.
-/

namespace RegionFloatModeTest
open GMIR RegionCore

open Lean in
/-- `rfl` without a test in the elaborator. The kernel makes the test. -/
elab "kernel_rfl" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  let type ← instantiateMVars (← g.getType)
  let some (α, a, _) := type.eq? | throwError "not an equation"
  g.assign (mkApp2 (.const ``Eq.refl [← Meta.getLevel α]) α a)
  return []

open Lean in
/-- `exact` without a test of the type in the elaborator. The kernel makes the test. -/
elab "kernel_exact " t:term : tactic => Elab.Tactic.withMainContext do
  let e ← Elab.Tactic.elabTerm t none
  (← Elab.Tactic.getMainGoal).assign (← instantiateMVars e)
  Elab.Tactic.replaceMainGoal []

/-- The numbers of `$vgpr0` to `$vgpr5`. -/
abbrev vgpr0 : Nat := 41190471791152
abbrev vgpr1 : Nat := 41190471791153
abbrev vgpr2 : Nat := 41190471791154
abbrev vgpr3 : Nat := 41190471791155
abbrev vgpr4 : Nat := 41190471791156
abbrev vgpr5 : Nat := 41190471791157

/-! ## The form of a claim -/

/-- The first `k` registers are the results. -/
def outs (k : Nat) : List Nat := [vgpr0, vgpr1, vgpr2, vgpr3, vgpr4, vgpr5].take k
def leave (k : Nat) : Jump := .ret "fixture-end" ((outs k).map (32, ·))
def function (k : Nat) (A : List FPInst) : FPProgram := ⟨[⟨A, leave k⟩], rfl⟩

/-- The results of an execution. -/
def results (k : Nat) (r : Option Regs) : Option (List (Value 32)) := r.map fun t => (outs k).map fun o => t 32 o

/-- `ms` is one source execution with the results `vs`. Each target execution has these results. -/
theorem constant {k : Nat} {A B : List FPInst} (ms : List Nat) (vs : List (BitVec 32))
    (sa : A.all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (old : ∀ env so, results k (fpRun env A ms so) = some (vs.map .val))
    (new : ∀ env sn ns, results k (fpRun env B ns sn) = some (vs.map .val))
    (ok : fpRegionOK {} A B [] ((outs k).map fun o => (32, o, o)) { kill := 2 ^ 32 - 1 } = true)
    (term : termOK (fun _ => {}) { kill := 2 ^ 32 - 1 } (leave k) (leave k) = true) :
    (function k A).Refines (function k B) := by
  refine FPProgram.refines_of_block (.region (FPValid.of_coins sa sb fun env so sn _ ns => ⟨ms, ?_⟩) ok) term
  have a := old env so
  have b := new env sn ns
  cases x : fpRun env A ms so with
  | none => trivial
  | some to =>
    cases y : fpRun env B ns sn with
    | none => rw [y] at b; cases b
    | some tn =>
      rw [x] at a
      rw [y] at b
      have same : (outs k).map (fun o => to 32 o) = (outs k).map fun o => tn 32 o :=
        (Option.some.inj a).trans (Option.some.inj b).symm
      refine ⟨tn, rfl, fun o ho => ?_⟩
      obtain ⟨r, mem, rfl⟩ := List.mem_map.1 ho
      show GMIR.Refines (to 32 r) (tn 32 r)
      rw [List.map_inj_left.1 same r mem]
      exact .refl _

/-- `ms` is one target execution with the result `u`. No source execution has the result `u` or poison. -/
theorem refuted {A B : List FPInst} (z : Regs) (ms : List Nat) (u : BitVec 32)
    (sa : A.all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (new : ∀ env, results 1 (fpRun env B ms z) = some [.val u])
    (old : ∀ env ns, ∃ v, results 1 (fpRun env A ns z) = some [.val v] ∧ v ≠ u) :
    (function 1 A).Refuted (function 1 B) := by
  have one : ∀ {r : Option Regs} {v}, results 1 r = some [.val v] → ∃ t, r = some t ∧ t 32 vgpr0 = .val v := by
    intro r v h
    cases r with
    | none => cases h
    | some t => exact ⟨t, rfl, (List.cons.inj (Option.some.inj h)).1⟩
  refine FPProgram.refuted_of_block z sa sb fun env => ?_
  obtain ⟨tn, run, e⟩ := one (new env)
  refine ⟨ms, tn, _, run, rfl, fun ns => ?_⟩
  obtain ⟨v, h, ne⟩ := old env ns
  obtain ⟨to, run', e'⟩ := one h
  refine ⟨to, _, run', rfl, ?_⟩
  rintro ⟨_, ⟨_, _, r⟩, _⟩
  have r' : GMIR.Refines (to 32 vgpr0) (tn 32 vgpr0) := r
  rw [e, e'] at r'
  exact ne r'

def entry (x : Nat) : Regs := entryRegs [(32, vgpr0, x)]

/-- One choice number for each instruction. Each conversion flushes its result. -/
def flushed : List Nat := List.replicate 32 1

/-- A step without a choice. -/
theorem plain {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D') :
    FPSim D (A.map fun i => .base (.det i)) (B.map fun i => .base (.det i)) D' := by
  have s := FPSim.base (ChoicesSim.det h)
  rwa [List.map_map, List.map_map] at s

/-- The same expression on both sides, with other register numbers. -/
theorem moved {D D' : Rel} {A B : List Inst} {ins : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    (same : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) []) o.1 o.2.1 =
      symExec B (initSym (ins.map fun x => (x.1, x.2.2)) []) o.1 o.2.2)
    (ok : regionOK D A B ins [] [] [o] D' = true) :
    FPSim D (A.map fun i => .base (.det i)) (B.map fun i => .base (.det i)) D' :=
  plain (.region (regionRule_refl same) ok)

def read : List Inst := [⟨32, 0, .input vgpr0⟩, ⟨16, 1, .resize false (.input 0 : Expr 32)⟩]
def write (r t : Nat) : List Inst := [⟨32, t, .resize false (.input r : Expr 16)⟩, ⟨32, vgpr0, .input t⟩]
def tail : Rel := { kill := 0xfc, pairs := [(16, 3, 1)] }

theorem read_same : FPSim {} (read.map fun i => .base (.det i)) (read.map fun i => .base (.det i)) {} :=
  plain (.same (by decide +kernel))

/-! ## Programs -/

def round_half_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x3f801000#32 : Expr 32)⟩),
   .cast .single .half 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, 3, (.lit 0xbf801000#32 : Expr 32)⟩),
   .cast .single .half 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨32, 6, (.lit 0x3f803000#32 : Expr 32)⟩),
   .cast .single .half 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨32, 9, (.lit 0xbf803000#32 : Expr 32)⟩),
   .cast .single .half 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨32, 12, (.lit 0x3f800fff#32 : Expr 32)⟩),
   .cast .single .half 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨32, 15, (.lit 0x3f801001#32 : Expr 32)⟩),
   .cast .single .half 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def round_half_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00003c00#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x0000bc00#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00003c02#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x0000bc02#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00003c00#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x00003c01#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def round_bfloat_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x3f808000#32 : Expr 32)⟩),
   .cast .single .bfloat 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, 3, (.lit 0xbf808000#32 : Expr 32)⟩),
   .cast .single .bfloat 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨32, 6, (.lit 0x3f818000#32 : Expr 32)⟩),
   .cast .single .bfloat 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨32, 9, (.lit 0xbf818000#32 : Expr 32)⟩),
   .cast .single .bfloat 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨32, 12, (.lit 0x3f807fff#32 : Expr 32)⟩),
   .cast .single .bfloat 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨32, 15, (.lit 0x3f808001#32 : Expr 32)⟩),
   .cast .single .bfloat 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def round_bfloat_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00003f80#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x0000bf80#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00003f82#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x0000bf82#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00003f80#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x00003f81#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def round_single_old : List FPInst :=
  [.base (.det ⟨64, 0, (.lit 0x3ff0000010000000#64 : Expr 64)⟩),
   .cast .double .single 1 0 24,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨64, 3, (.lit 0xbff0000010000000#64 : Expr 64)⟩),
   .cast .double .single 4 3 25,
   .base (.det ⟨32, 5, (.input 4 : Expr 32)⟩),
   .base (.det ⟨64, 6, (.lit 0x3ff0000030000000#64 : Expr 64)⟩),
   .cast .double .single 7 6 26,
   .base (.det ⟨32, 8, (.input 7 : Expr 32)⟩),
   .base (.det ⟨64, 9, (.lit 0xbff0000030000000#64 : Expr 64)⟩),
   .cast .double .single 10 9 27,
   .base (.det ⟨32, 11, (.input 10 : Expr 32)⟩),
   .base (.det ⟨64, 12, (.lit 0x3ff000000fffffff#64 : Expr 64)⟩),
   .cast .double .single 13 12 28,
   .base (.det ⟨32, 14, (.input 13 : Expr 32)⟩),
   .base (.det ⟨64, 15, (.lit 0x3ff0000010000001#64 : Expr 64)⟩),
   .cast .double .single 16 15 29,
   .base (.det ⟨32, 17, (.input 16 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def round_single_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x3f800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0xbf800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x3f800002#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0xbf800002#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x3f800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x3f800001#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def truncate_positive_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x3f803000#32 : Expr 32)⟩),
   .cast .single .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def truncate_positive_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00003c01#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩)]

def truncate_negative_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0xbf803000#32 : Expr 32)⟩),
   .cast .single .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def truncate_negative_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x0000bc01#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩)]

def away_from_even_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x3f801000#32 : Expr 32)⟩),
   .cast .single .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def one_rounding_old : List FPInst :=
  [.base (.det ⟨64, 0, (.lit 0x3ff0100000000001#64 : Expr 64)⟩),
   .cast .double .bfloat 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def one_rounding_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00003f81#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩)]

def two_roundings_old : List FPInst :=
  [.base (.det ⟨64, 0, (.lit 0x3ff0020000000001#64 : Expr 64)⟩),
   .cast .double .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def two_roundings_new : List FPInst :=
  [.base (.det ⟨64, 0, (.lit 0x3ff0020000000001#64 : Expr 64)⟩),
   .cast .double .single 1 0 5,
   .cast .single .half 2 1 6,
   .base (.det ⟨32, 3, .resize false (.input 2 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 3 : Expr 32)⟩)]

def input_default_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .cast .half .single 1 0 24,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨16, 3, (.lit 0x8001#16 : Expr 16)⟩),
   .cast .half .single 4 3 25,
   .base (.det ⟨32, 5, (.input 4 : Expr 32)⟩),
   .base (.det ⟨16, 6, (.lit 0x03ff#16 : Expr 16)⟩),
   .cast .half .single 7 6 26,
   .base (.det ⟨32, 8, (.input 7 : Expr 32)⟩),
   .base (.det ⟨16, 9, (.lit 0x83ff#16 : Expr 16)⟩),
   .cast .half .single 10 9 27,
   .base (.det ⟨32, 11, (.input 10 : Expr 32)⟩),
   .base (.det ⟨16, 12, (.lit 0x0400#16 : Expr 16)⟩),
   .cast .half .single 13 12 28,
   .base (.det ⟨32, 14, (.input 13 : Expr 32)⟩),
   .base (.det ⟨16, 15, (.lit 0x8400#16 : Expr 16)⟩),
   .cast .half .single 16 15 29,
   .base (.det ⟨32, 17, (.input 16 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def input_default_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x33800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0xb3800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x387fc000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0xb87fc000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x38800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0xb8800000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def input_preserve_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 1 0 24,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨16, 3, (.lit 0x8001#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 4 3 25,
   .base (.det ⟨32, 5, (.input 4 : Expr 32)⟩),
   .base (.det ⟨16, 6, (.lit 0x03ff#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 7 6 26,
   .base (.det ⟨32, 8, (.input 7 : Expr 32)⟩),
   .base (.det ⟨16, 9, (.lit 0x83ff#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 10 9 27,
   .base (.det ⟨32, 11, (.input 10 : Expr 32)⟩),
   .base (.det ⟨16, 12, (.lit 0x0400#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 13 12 28,
   .base (.det ⟨32, 14, (.input 13 : Expr 32)⟩),
   .base (.det ⟨16, 15, (.lit 0x8400#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 16 15 29,
   .base (.det ⟨32, 17, (.input 16 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def input_preserve_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x80000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x80000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x38800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0xb8800000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def input_positive_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .castIn .positiveZero .ieee .half .single 1 0 24,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨16, 3, (.lit 0x8001#16 : Expr 16)⟩),
   .castIn .positiveZero .ieee .half .single 4 3 25,
   .base (.det ⟨32, 5, (.input 4 : Expr 32)⟩),
   .base (.det ⟨16, 6, (.lit 0x03ff#16 : Expr 16)⟩),
   .castIn .positiveZero .ieee .half .single 7 6 26,
   .base (.det ⟨32, 8, (.input 7 : Expr 32)⟩),
   .base (.det ⟨16, 9, (.lit 0x83ff#16 : Expr 16)⟩),
   .castIn .positiveZero .ieee .half .single 10 9 27,
   .base (.det ⟨32, 11, (.input 10 : Expr 32)⟩),
   .base (.det ⟨16, 12, (.lit 0x0400#16 : Expr 16)⟩),
   .castIn .positiveZero .ieee .half .single 13 12 28,
   .base (.det ⟨32, 14, (.input 13 : Expr 32)⟩),
   .base (.det ⟨16, 15, (.lit 0x8400#16 : Expr 16)⟩),
   .castIn .positiveZero .ieee .half .single 16 15 29,
   .base (.det ⟨32, 17, (.input 16 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def input_positive_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x38800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0xb8800000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def input_kept_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 1 0 4,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def input_kept_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x33800000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩)]

def input_sign_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x8001#16 : Expr 16)⟩),
   .castIn .preserveSign .ieee .half .single 1 0 4,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def input_sign_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩)]

def output_mode_no_read_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .cast .half .single 1 0 4,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def input_mode_writes_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x33800000#32 : Expr 32)⟩),
   .cast .single .half 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, 3, (.lit 0xb3800000#32 : Expr 32)⟩),
   .cast .single .half 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨32, 6, (.lit 0x387fc000#32 : Expr 32)⟩),
   .cast .single .half 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨32, 9, (.lit 0xb87fc000#32 : Expr 32)⟩),
   .cast .single .half 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨32, 12, (.lit 0x38800000#32 : Expr 32)⟩),
   .cast .single .half 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨32, 15, (.lit 0xb8800000#32 : Expr 32)⟩),
   .cast .single .half 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def input_mode_writes_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000001#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x00008001#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x000003ff#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x000083ff#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00000400#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x00008400#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def input_mode_no_write_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x33800000#32 : Expr 32)⟩),
   .cast .single .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def output_preserve_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x33800000#32 : Expr 32)⟩),
   .castIn .ieee .preserveSign .single .half 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, 3, (.lit 0xb3800000#32 : Expr 32)⟩),
   .castIn .ieee .preserveSign .single .half 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨32, 6, (.lit 0x387fc000#32 : Expr 32)⟩),
   .castIn .ieee .preserveSign .single .half 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨32, 9, (.lit 0xb87fc000#32 : Expr 32)⟩),
   .castIn .ieee .preserveSign .single .half 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨32, 12, (.lit 0x38800000#32 : Expr 32)⟩),
   .castIn .ieee .preserveSign .single .half 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨32, 15, (.lit 0xb8800000#32 : Expr 32)⟩),
   .castIn .ieee .preserveSign .single .half 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def output_preserve_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x00008000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x00008000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00000400#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x00008400#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def output_positive_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x33800000#32 : Expr 32)⟩),
   .castIn .ieee .positiveZero .single .half 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, 3, (.lit 0xb3800000#32 : Expr 32)⟩),
   .castIn .ieee .positiveZero .single .half 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨32, 6, (.lit 0x387fc000#32 : Expr 32)⟩),
   .castIn .ieee .positiveZero .single .half 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨32, 9, (.lit 0xb87fc000#32 : Expr 32)⟩),
   .castIn .ieee .positiveZero .single .half 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨32, 12, (.lit 0x38800000#32 : Expr 32)⟩),
   .castIn .ieee .positiveZero .single .half 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨32, 15, (.lit 0xb8800000#32 : Expr 32)⟩),
   .castIn .ieee .positiveZero .single .half 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def output_positive_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00000400#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x00008400#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def output_sign_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0xb3800000#32 : Expr 32)⟩),
   .castIn .ieee .positiveZero .single .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def output_sign_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00008000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩)]

def output_choice_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000001#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩)]

def output_choice_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x33800000#32 : Expr 32)⟩),
   .castIn .ieee .preserveSign .single .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def single_input_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00010000#32 : Expr 32)⟩),
   .castIn .preserveSign .ieee .single .bfloat 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, 3, (.lit 0x80010000#32 : Expr 32)⟩),
   .castIn .preserveSign .ieee .single .bfloat 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨32, 6, (.lit 0x007f0000#32 : Expr 32)⟩),
   .castIn .preserveSign .ieee .single .bfloat 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨32, 9, (.lit 0x807f0000#32 : Expr 32)⟩),
   .castIn .preserveSign .ieee .single .bfloat 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨32, 12, (.lit 0x00800000#32 : Expr 32)⟩),
   .castIn .preserveSign .ieee .single .bfloat 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨32, 15, (.lit 0x80800000#32 : Expr 32)⟩),
   .castIn .preserveSign .ieee .single .bfloat 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def single_input_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x00008000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x00008000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00000080#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x00008080#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def single_output_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .castIn .ieee .preserveSign .bfloat .single 1 0 24,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨16, 3, (.lit 0x8001#16 : Expr 16)⟩),
   .castIn .ieee .preserveSign .bfloat .single 4 3 25,
   .base (.det ⟨32, 5, (.input 4 : Expr 32)⟩),
   .base (.det ⟨16, 6, (.lit 0x007f#16 : Expr 16)⟩),
   .castIn .ieee .preserveSign .bfloat .single 7 6 26,
   .base (.det ⟨32, 8, (.input 7 : Expr 32)⟩),
   .base (.det ⟨16, 9, (.lit 0x807f#16 : Expr 16)⟩),
   .castIn .ieee .preserveSign .bfloat .single 10 9 27,
   .base (.det ⟨32, 11, (.input 10 : Expr 32)⟩),
   .base (.det ⟨16, 12, (.lit 0x0080#16 : Expr 16)⟩),
   .castIn .ieee .preserveSign .bfloat .single 13 12 28,
   .base (.det ⟨32, 14, (.input 13 : Expr 32)⟩),
   .base (.det ⟨16, 15, (.lit 0x8080#16 : Expr 16)⟩),
   .castIn .ieee .preserveSign .bfloat .single 16 15 29,
   .base (.det ⟨32, 17, (.input 16 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def single_output_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x80000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x80000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x80800000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def single_output_kept_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00010000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x80010000#32 : Expr 32)⟩),
   .base (.det ⟨32, 2, (.lit 0x007f0000#32 : Expr 32)⟩),
   .base (.det ⟨32, 3, (.lit 0x807f0000#32 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.lit 0x00800000#32 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.lit 0x80800000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 5 : Expr 32)⟩)]

def double_input_old : List FPInst :=
  [.base (.det ⟨64, 0, (.lit 0x8000000000000001#64 : Expr 64)⟩),
   .castIn .positiveZero .ieee .double .single 1 0 8,
   .base (.det ⟨32, 2, (.input 1 : Expr 32)⟩),
   .base (.det ⟨64, 3, (.lit 0x800fffffffffffff#64 : Expr 64)⟩),
   .castIn .positiveZero .ieee .double .single 4 3 9,
   .base (.det ⟨32, 5, (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩)]

def double_input_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 1 : Expr 32)⟩)]

def canonicalize_flush_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .canonIn .preserveSign .preserveSign .half 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨16, 3, (.lit 0x8001#16 : Expr 16)⟩),
   .canonIn .preserveSign .preserveSign .half 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨16, 6, (.lit 0x03ff#16 : Expr 16)⟩),
   .canonIn .preserveSign .preserveSign .half 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨16, 9, (.lit 0x83ff#16 : Expr 16)⟩),
   .canonIn .preserveSign .preserveSign .half 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨16, 12, (.lit 0x0400#16 : Expr 16)⟩),
   .canonIn .preserveSign .preserveSign .half 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨16, 15, (.lit 0x8400#16 : Expr 16)⟩),
   .canonIn .preserveSign .preserveSign .half 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def canonicalize_default_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .canon .half 1 0 24,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨16, 3, (.lit 0x8001#16 : Expr 16)⟩),
   .canon .half 4 3 25,
   .base (.det ⟨32, 5, .resize false (.input 4 : Expr 16)⟩),
   .base (.det ⟨16, 6, (.lit 0x03ff#16 : Expr 16)⟩),
   .canon .half 7 6 26,
   .base (.det ⟨32, 8, .resize false (.input 7 : Expr 16)⟩),
   .base (.det ⟨16, 9, (.lit 0x83ff#16 : Expr 16)⟩),
   .canon .half 10 9 27,
   .base (.det ⟨32, 11, .resize false (.input 10 : Expr 16)⟩),
   .base (.det ⟨16, 12, (.lit 0x0400#16 : Expr 16)⟩),
   .canon .half 13 12 28,
   .base (.det ⟨32, 14, .resize false (.input 13 : Expr 16)⟩),
   .base (.det ⟨16, 15, (.lit 0x8400#16 : Expr 16)⟩),
   .canon .half 16 15 29,
   .base (.det ⟨32, 17, .resize false (.input 16 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, vgpr1, (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr2, (.input 8 : Expr 32)⟩),
   .base (.det ⟨32, vgpr3, (.input 11 : Expr 32)⟩),
   .base (.det ⟨32, vgpr4, (.input 14 : Expr 32)⟩),
   .base (.det ⟨32, vgpr5, (.input 17 : Expr 32)⟩)]

def canonicalize_kept_old : List FPInst :=
  [.base (.det ⟨16, 0, (.lit 0x0001#16 : Expr 16)⟩),
   .canonIn .preserveSign .preserveSign .half 1 0 4,
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def trip_f16_flush32_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .castIn .ieee .preserveSign .half .single 2 1 6,
   .castIn .preserveSign .ieee .single .half 3 2 7,
   .base (.det ⟨32, 4, .resize false (.input 3 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 4 : Expr 32)⟩)]

def trip_f16_flush32_new : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def trip_f16_flush_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .castIn .preserveSign .preserveSign .half .single 2 1 6,
   .castIn .preserveSign .preserveSign .single .half 3 2 7,
   .base (.det ⟨32, 4, .resize false (.input 3 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 4 : Expr 32)⟩)]

def trip_bf16_flush32_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .castIn .ieee .preserveSign .bfloat .single 2 1 6,
   .castIn .preserveSign .ieee .single .bfloat 3 2 7,
   .base (.det ⟨32, 4, .resize false (.input 3 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 4 : Expr 32)⟩)]

/-- tests/test_float_env.py compares this table with the import of tests/mode_cases.py. -/
def cases : List (String × Nat × List FPInst × List FPInst) :=
  [("round_half", 6, round_half_old, round_half_new),
   ("round_bfloat", 6, round_bfloat_old, round_bfloat_new),
   ("round_single", 6, round_single_old, round_single_new),
   ("truncate_positive", 1, truncate_positive_old, truncate_positive_new),
   ("truncate_negative", 1, truncate_negative_old, truncate_negative_new),
   ("away_from_even", 1, away_from_even_old, truncate_positive_new),
   ("one_rounding", 1, one_rounding_old, one_rounding_new),
   ("two_roundings", 1, two_roundings_old, two_roundings_new),
   ("input_default", 6, input_default_old, input_default_new),
   ("input_preserve", 6, input_preserve_old, input_preserve_new),
   ("input_positive", 6, input_positive_old, input_positive_new),
   ("input_kept", 1, input_kept_old, input_kept_new),
   ("input_sign", 1, input_sign_old, input_sign_new),
   ("output_mode_reads", 6, input_default_old, input_default_new),
   ("output_mode_no_read", 1, output_mode_no_read_old, input_sign_new),
   ("input_mode_writes", 6, input_mode_writes_old, input_mode_writes_new),
   ("input_mode_no_write", 1, input_mode_no_write_old, input_sign_new),
   ("output_preserve", 6, output_preserve_old, output_preserve_new),
   ("output_kept", 6, output_preserve_old, input_mode_writes_new),
   ("output_positive", 6, output_positive_old, output_positive_new),
   ("output_sign", 1, output_sign_old, output_sign_new),
   ("output_choice", 1, output_choice_old, output_choice_new),
   ("single_input", 6, single_input_old, single_input_new),
   ("single_output", 6, single_output_old, single_output_new),
   ("single_output_kept", 6, single_output_old, single_output_kept_new),
   ("double_input", 2, double_input_old, double_input_new),
   ("canonicalize_flush", 6, canonicalize_flush_old, output_preserve_new),
   ("canonicalize_default", 6, canonicalize_default_old, input_mode_writes_new),
   ("canonicalize_kept", 1, canonicalize_kept_old, output_choice_old),
   ("trip_f16_flush32", 1, trip_f16_flush32_old, trip_f16_flush32_new),
   ("trip_f16_flush", 1, trip_f16_flush_old, trip_f16_flush32_new),
   ("trip_bf16_flush32", 1, trip_bf16_flush32_old, trip_f16_flush32_new)]

/-! ## The cases -/

theorem round_half : (function 6 round_half_old).Refines (function 6 round_half_new) :=
  constant [] [0x00003c00, 0x0000bc00, 0x00003c02, 0x0000bc02, 0x00003c00, 0x00003c01]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem round_bfloat : (function 6 round_bfloat_old).Refines (function 6 round_bfloat_new) :=
  constant [] [0x00003f80, 0x0000bf80, 0x00003f82, 0x0000bf82, 0x00003f80, 0x00003f81]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem round_single : (function 6 round_single_old).Refines (function 6 round_single_new) :=
  constant [] [0x3f800000, 0xbf800000, 0x3f800002, 0xbf800002, 0x3f800000, 0x3f800001]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem truncate_positive : (function 1 truncate_positive_old).Refuted (function 1 truncate_positive_new) :=
  refuted (entry 0) [] 0x00003c01 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0x3c02, by kernel_rfl, by decide⟩

theorem truncate_negative : (function 1 truncate_negative_old).Refuted (function 1 truncate_negative_new) :=
  refuted (entry 0) [] 0x0000bc01 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0xbc02, by kernel_rfl, by decide⟩

theorem away_from_even : (function 1 away_from_even_old).Refuted (function 1 truncate_positive_new) :=
  refuted (entry 0) [] 0x00003c01 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0x3c00, by kernel_rfl, by decide⟩

theorem one_rounding : (function 1 one_rounding_old).Refines (function 1 one_rounding_new) :=
  constant [] [0x00003f81]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem two_roundings : (function 1 two_roundings_old).Refuted (function 1 two_roundings_new) :=
  refuted (entry 0) [] 0x3c00 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0x3c01, by kernel_rfl, by decide⟩

theorem input_default : (function 6 input_default_old).Refines (function 6 input_default_new) :=
  constant [] [0x33800000, 0xb3800000, 0x387fc000, 0xb87fc000, 0x38800000, 0xb8800000]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem input_preserve : (function 6 input_preserve_old).Refines (function 6 input_preserve_new) :=
  constant [] [0x00000000, 0x80000000, 0x00000000, 0x80000000, 0x38800000, 0xb8800000]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem input_positive : (function 6 input_positive_old).Refines (function 6 input_positive_new) :=
  constant [] [0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x38800000, 0xb8800000]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem input_kept : (function 1 input_kept_old).Refuted (function 1 input_kept_new) :=
  refuted (entry 0) [] 0x33800000 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0, by kernel_rfl, by decide⟩

theorem input_sign : (function 1 input_sign_old).Refuted (function 1 input_sign_new) :=
  refuted (entry 0) [] 0x00000000 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0x80000000, by kernel_rfl, by decide⟩

theorem output_mode_reads : (function 6 input_default_old).Refines (function 6 input_default_new) :=
  constant [] [0x33800000, 0xb3800000, 0x387fc000, 0xb87fc000, 0x38800000, 0xb8800000]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem output_mode_no_read : (function 1 output_mode_no_read_old).Refuted (function 1 input_sign_new) :=
  refuted (entry 0) [] 0x00000000 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0x33800000, by kernel_rfl, by decide⟩

theorem input_mode_writes : (function 6 input_mode_writes_old).Refines (function 6 input_mode_writes_new) :=
  constant [] [0x00000001, 0x00008001, 0x000003ff, 0x000083ff, 0x00000400, 0x00008400]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem input_mode_no_write : (function 1 input_mode_no_write_old).Refuted (function 1 input_sign_new) :=
  refuted (entry 0) [] 0x00000000 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨1, by kernel_rfl, by decide⟩

theorem output_preserve : (function 6 output_preserve_old).Refines (function 6 output_preserve_new) :=
  constant flushed [0x00000000, 0x00008000, 0x00000000, 0x00008000, 0x00000400, 0x00008400]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem output_kept : (function 6 output_preserve_old).Refines (function 6 input_mode_writes_new) :=
  constant [] [0x00000001, 0x00008001, 0x000003ff, 0x000083ff, 0x00000400, 0x00008400]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem output_positive : (function 6 output_positive_old).Refines (function 6 output_positive_new) :=
  constant flushed [0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000400, 0x00008400]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

/-- Both permitted results of the source, and the target has neither. -/
theorem output_sign : (function 1 output_sign_old).Refuted (function 1 output_sign_new) :=
  refuted (entry 0) [] 0x8000 (by decide) (by decide) (fun _ => by kernel_rfl) fun env ns => by
    have two := (castIn_value_iff (env := env) (i := .ieee) (o := .positiveZero) (a := .single) (b := .half)
      (x := 0xb3800000) (by decide)).1 ⟨_, Nat.mod_lt (ns.tail.headD 0) (Nat.two_pow_pos FPFormat.half.coins), rfl⟩
    refine ⟨BitVec.setWidth 32 (BitVec.ofNat 16 (castIn env .ieee .positiveZero .single .half 0xb3800000
      (ns.tail.headD 0 % 2 ^ FPFormat.half.coins))), by kernel_rfl, ?_⟩
    rcases two with e | ⟨_, _, e⟩ <;> rw [e] <;> decide +kernel

theorem output_choice : (function 1 output_choice_old).Refuted (function 1 output_choice_new) :=
  refuted (entry 0) [0, 1] 0 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨1, by kernel_rfl, by decide⟩

theorem single_input : (function 6 single_input_old).Refines (function 6 single_input_new) :=
  constant [] [0x00000000, 0x00008000, 0x00000000, 0x00008000, 0x00000080, 0x00008080]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem single_output : (function 6 single_output_old).Refines (function 6 single_output_new) :=
  constant flushed [0x00000000, 0x80000000, 0x00000000, 0x80000000, 0x00800000, 0x80800000]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem single_output_kept : (function 6 single_output_old).Refines (function 6 single_output_kept_new) :=
  constant [] [0x00010000, 0x80010000, 0x007f0000, 0x807f0000, 0x00800000, 0x80800000]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem double_input : (function 2 double_input_old).Refines (function 2 double_input_new) :=
  constant [] [0x00000000, 0x00000000]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem canonicalize_flush : (function 6 canonicalize_flush_old).Refines (function 6 output_preserve_new) :=
  constant [] [0x00000000, 0x00008000, 0x00000000, 0x00008000, 0x00000400, 0x00008400]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem canonicalize_default : (function 6 canonicalize_default_old).Refines (function 6 input_mode_writes_new) :=
  constant [] [0x00000001, 0x00008001, 0x000003ff, 0x000083ff, 0x00000400, 0x00008400]
    (by decide) (by decide) (fun _ _ => by kernel_rfl) (fun _ _ _ => by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem canonicalize_kept : (function 1 canonicalize_kept_old).Refuted (function 1 output_choice_old) :=
  refuted (entry 0) [] 0x00000001 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0, by kernel_rfl, by decide⟩

theorem trip_f16_flush32 : (function 1 trip_f16_flush32_old).Refines (function 1 trip_f16_flush32_new) :=
  FPProgram.refines_of_block (D := { kill := 0xfc }) (.append read_same (.append
    (.region (D' := tail) (trip_valid_single .preserveSign .preserveSign 1 1 2 3 6 7) (by decide +kernel))
    (moved (A := write 3 4) (B := write 1 2) (ins := [(16, 3, 1)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel))))
    (by decide +kernel)

/-- The source must read the subnormal operand as zero, and the target keeps it. -/
theorem trip_f16_flush : (function 1 trip_f16_flush_old).Refuted (function 1 trip_f16_flush32_new) :=
  refuted (entry 1) [] 1 (by decide) (by decide) (fun _ => by kernel_rfl)
    fun _ _ => ⟨0, by kernel_rfl, by decide⟩

/-- The `f32` value of a subnormal `bf16` value is subnormal. The second conversion must read zero, for
    each choice of the first one. -/
theorem bfloat_flushed (env : FPEnv) (n m : Nat) : castIn env .preserveSign .ieee .single .bfloat
    (BitVec.ofNat 32 (castIn env .ieee .preserveSign .bfloat .single 1 n)).toNat m = 0 := by
  have first : castIn env .ieee .preserveSign .bfloat .single 1 n = 0 ∨
      castIn env .ieee .preserveSign .bfloat .single 1 n = 65536 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · refine .inr ?_
      simp only [castIn, Flush.output, h]
      kernel_exact (rfl : (65536 : Nat) = 65536)
    · refine .inl ?_
      simp only [castIn, Flush.output, h]
      kernel_exact (rfl : (0 : Nat) = 0)
  rcases first with e | e <;> rw [e] <;> kernel_exact (rfl : (0 : Nat) = 0)

theorem trip_bf16_flush32 : (function 1 trip_bf16_flush32_old).Refuted (function 1 trip_f16_flush32_new) :=
  refuted (entry 1) [] 1 (by decide) (by decide) (fun _ => by kernel_rfl) fun env ns => ⟨0, by
    kernel_exact congrArg (fun v => some [Value.val (BitVec.setWidth 32 (BitVec.ofNat 16 v))])
      (bfloat_flushed env (ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins)
        (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.bfloat.coins)), by decide⟩

/-! ## Report -/

#print axioms round_half
#print axioms round_bfloat
#print axioms round_single
#print axioms truncate_positive
#print axioms truncate_negative
#print axioms away_from_even
#print axioms one_rounding
#print axioms two_roundings
#print axioms input_default
#print axioms input_preserve
#print axioms input_positive
#print axioms input_kept
#print axioms input_sign
#print axioms output_mode_reads
#print axioms output_mode_no_read
#print axioms input_mode_writes
#print axioms input_mode_no_write
#print axioms output_preserve
#print axioms output_kept
#print axioms output_positive
#print axioms output_sign
#print axioms output_choice
#print axioms single_input
#print axioms single_output
#print axioms single_output_kept
#print axioms double_input
#print axioms canonicalize_flush
#print axioms canonicalize_default
#print axioms canonicalize_kept
#print axioms trip_f16_flush32
#print axioms trip_f16_flush
#print axioms trip_bf16_flush32
#print axioms GMIR.roundQuotient_spec
#print axioms GMIR.roundQuotient_closest
#print axioms GMIR.FPFormat.round_nearest
#print axioms GMIR.FPFormat.round_even
#print axioms GMIR.FPFormat.roundBits_exact
#print axioms GMIR.pack_round
#print axioms GMIR.resize_round
#print axioms GMIR.bfloat_round_eq
#print axioms GMIR.castValue_round
#print axioms GMIR.half_ties
#print axioms GMIR.bfloat_ties
#print axioms GMIR.single_ties
#print axioms GMIR.two_roundings
#print axioms GMIR.castIn_ieee
#print axioms GMIR.canonIn_ieee
#print axioms GMIR.castIn_value_iff
#print axioms GMIR.castIn_nan
#print axioms GMIR.input_boundary
#print axioms GMIR.FPInst.compile_ieee
#print axioms GMIR.FPSim.castIn
#print axioms GMIR.trip_run_single
#print axioms GMIR.trip_valid_single

open Lean in
#eval IO.println (Json.mkObj (cases.map fun (n, k, a, b) =>
  (n, toJson [(function k a).json, (function k b).json]))).compress

end RegionFloatModeTest
