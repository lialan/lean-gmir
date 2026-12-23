import GMIR.FPProgram
import Lean.Elab.Tactic.ElabTerm

/-!
Floating-point formats and NaN results in complete functions (Phase 2.9, 29A03 and 29A05 to 29A08).

Each program is the import of one side of a pair in tests/float_site_cases.py. tests/test_float_sites.py
compares the lists. Each theorem holds for EACH `FPEnv`: no theorem uses a target rule for NaN payloads.
A refutation covers each choice of the source.
-/

namespace RegionFloatSitesTest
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

/-- The number of `$vgpr0`. -/
def vgpr0 : Nat := 41190471791152

/-! ## Programs -/

def trip_f16_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .cast .half .single 2 1,
   .cast .single .half 3 2,
   .base (.det ⟨32, 4, .resize false (.input 3 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 4 : Expr 32)⟩)]

def trip_f16_new : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, 2, .resize false (.input 1 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 2 : Expr 32)⟩)]

def trip_bf16_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .cast .bfloat .single 2 1,
   .cast .single .bfloat 3 2,
   .base (.det ⟨32, 4, .resize false (.input 3 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 4 : Expr 32)⟩)]

def split_choice_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .cast .half .single 2 1,
   .base (.det ⟨32, 3, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, 4, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, 5, .bin .xor (.input 3 : Expr 32) (.input 4 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 5 : Expr 32)⟩)]

def split_choice_new : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .cast .half .single 2 1,
   .cast .half .single 3 1,
   .base (.det ⟨32, 4, (.input 2 : Expr 32)⟩),
   .base (.det ⟨32, 5, (.input 3 : Expr 32)⟩),
   .base (.det ⟨32, 6, .bin .xor (.input 4 : Expr 32) (.input 5 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 6 : Expr 32)⟩)]

def double_neg_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .base (.det ⟨16, 2, .bin .xor (.input 1 : Expr 16) (.lit 0x8000#16 : Expr 16)⟩),
   .base (.det ⟨16, 3, .bin .xor (.input 2 : Expr 16) (.lit 0x8000#16 : Expr 16)⟩),
   .base (.det ⟨32, 4, .resize false (.input 3 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 4 : Expr 32)⟩)]

def drop_canonicalize_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .canon .half 2 1,
   .base (.det ⟨32, 3, .resize false (.input 2 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 3 : Expr 32)⟩)]

def drop_abs_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .base (.det ⟨16, 2, .bin .«and» (.input 1 : Expr 16) (.lit 0x7fff#16 : Expr 16)⟩),
   .base (.det ⟨32, 3, .resize false (.input 2 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 3 : Expr 32)⟩)]

def bitcasts_old : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .base (.det ⟨16, 2, (.input 1 : Expr 16)⟩),
   .base (.det ⟨16, 3, (.input 2 : Expr 16)⟩),
   .base (.det ⟨32, 4, .resize false (.input 3 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 4 : Expr 32)⟩)]

def zero_sign_old : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x00000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 1 : Expr 32)⟩)]

def zero_sign_new : List FPInst :=
  [.base (.det ⟨32, 0, (.lit 0x80000000#32 : Expr 32)⟩),
   .base (.det ⟨32, 1, (.input 0 : Expr 32)⟩),
   .base (.det ⟨32, vgpr0, (.input 1 : Expr 32)⟩)]

/-- tests/test_float_sites.py compares this table with the import of tests/float_site_cases.py. -/
def cases : List (String × List FPInst × List FPInst) :=
  [("trip_f16", trip_f16_old, trip_f16_new),
   ("trip_bf16", trip_bf16_old, trip_f16_new),
   ("reverse_f16", trip_f16_new, trip_f16_old),
   ("reverse_f16_quiet", trip_f16_new, trip_f16_old),
   ("reverse_bf16", trip_f16_new, trip_bf16_old),
   ("split_choice", split_choice_old, split_choice_new),
   ("merge_choice", split_choice_new, split_choice_old),
   ("double_neg", double_neg_old, trip_f16_new),
   ("drop_canonicalize", drop_canonicalize_old, trip_f16_new),
   ("add_canonicalize", trip_f16_new, drop_canonicalize_old),
   ("drop_abs", drop_abs_old, trip_f16_new),
   ("bitcasts", bitcasts_old, trip_f16_new),
   ("zero_sign", zero_sign_old, zero_sign_new)]

/-! ## The form of a claim -/

def leave : Jump := .ret "fixture-end" [(32, vgpr0)]
def function (A : List FPInst) (direct : A.all FPInst.direct = true := by fp_direct) : FPProgram :=
  ⟨[⟨A, leave⟩], rfl, FPBlock.direct_one direct⟩

theorem proved {A B : List FPInst} {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} {D : Rel}
    {F : List OldFact} (sim : FPSim {} [] A B D F) (term : termOK (fun _ => {}) D leave leave = true) :
    (function A da).Refines (function B db) := FPProgram.refines_of_block sim term

/-- `ms` is one target execution with the result `u`. No source execution has the result `u` or poison. -/
theorem refuted {A B : List FPInst} {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (z : Regs) (ms : List Nat) (u : FPEnv → BitVec 32)
    (new : ∀ env, ∃ tn, fpRun env B ms z = some tn ∧ tn 32 vgpr0 = .val (u env))
    (old : ∀ env ns, ∃ to v, fpRun env A ns z = some to ∧ to 32 vgpr0 = .val v ∧ v ≠ u env) :
    (function A da).Refuted (function B db) := by
  refine FPProgram.refuted_of_block z fun env => ?_
  obtain ⟨tn, run, e⟩ := new env
  refine ⟨ms, tn, _, run, rfl, fun ns => ?_⟩
  obtain ⟨to, v, run', e', ne⟩ := old env ns
  refine ⟨to, _, run', rfl, ?_⟩
  rintro ⟨_, ⟨_, _, r⟩, _⟩
  have r' : GMIR.Refines (to 32 vgpr0) (tn 32 vgpr0) := r
  rw [e, e'] at r'
  exact ne r'

def entry (x : Nat) : Regs := entryRegs [(32, vgpr0, x)]

/-- A step without a choice. -/
theorem plain {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D') :
    FPSim D [] (A.map fun i => .base (.det i)) (B.map fun i => .base (.det i)) D' [] := by
  have s := (FPSim.base (F := []) (ChoicesSim.det h)).forget
  rwa [List.map_map, List.map_map] at s

/-- The same expression on both sides, with other register numbers. -/
theorem moved {D D' : Rel} {A B : List Inst} {ins : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    (same : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) []) o.1 o.2.1 =
      symExec B (initSym (ins.map fun x => (x.1, x.2.2)) []) o.1 o.2.2)
    (ok : regionOK D A B ins [] [] [o] D' = true) :
    FPSim D [] (A.map fun i => .base (.det i)) (B.map fun i => .base (.det i)) D' [] :=
  plain (.region (regionRule_refl same) ok)

/-! ## 29A05 and 29A08: the fold is a restriction -/

def read : List Inst := [⟨32, 0, .input vgpr0⟩, ⟨16, 1, .resize false (.input 0 : Expr 32)⟩]
/-- The low 16 bits of the result are register `r`, and `t` is free. -/
def write (r t : Nat) : List Inst := [⟨32, t, .resize false (.input r : Expr 16)⟩, ⟨32, vgpr0, .input t⟩]

/-- Registers 2 to 7 have different meanings on the two sides. -/
def tail : Rel := { kill := 0xfc, pairs := [(16, 3, 1)] }

theorem read_same : FPSim {} [] (read.map fun i => .base (.det i)) (read.map fun i => .base (.det i)) {} [] :=
  plain (.same (by decide +kernel))

theorem trip_sim {a : FPFormat} (h : a = .half ∨ a = .bfloat) :
    FPSim {} [] [.cast a .single 2 1, .cast .single a 3 2] [] tail [] := by
  rcases h with rfl | rfl
  · exact FPSim.forget (FPSim.append (D₁ := { kill := 0xfc }) (A := [.cast .half .single 2 1]) (B := [])
      (FPSim.extend Trip.half (by decide +kernel))
      (FPSim.truncate (x := 1) (y := 1) Trip.half (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  · exact FPSim.forget (FPSim.append (D₁ := { kill := 0xfc }) (A := [.cast .bfloat .single 2 1]) (B := [])
      (FPSim.extend Trip.bfloat (by decide +kernel))
      (FPSim.truncate (x := 1) (y := 1) Trip.bfloat (by decide +kernel) (by decide +kernel) (by decide +kernel)))

theorem trip_f16 : (function trip_f16_old).Refines (function trip_f16_new) :=
  proved (D := { kill := 0xfc }) (.append read_same (.append (trip_sim (.inl rfl))
    (moved (A := write 3 4) (B := write 1 2) (ins := [(16, 3, 1)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel))))
    (by decide +kernel)

theorem trip_bf16 : (function trip_bf16_old).Refines (function trip_f16_new) :=
  proved (D := { kill := 0xfc }) (.append read_same (.append (trip_sim (.inr rfl))
    (moved (A := write 3 4) (B := write 1 2) (ins := [(16, 3, 1)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel))))
    (by decide +kernel)

/-! The source keeps the operand. The target can return the preferred NaN. -/

theorem reverse_f16 : (function trip_f16_new).Refuted (function trip_f16_old) :=
  refuted (entry 0x7c01) [] (fun _ => 0x7e00) (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0x7c01, rfl, by kernel_rfl, by decide⟩

theorem reverse_f16_quiet : (function trip_f16_new).Refuted (function trip_f16_old) :=
  refuted (entry 0x7e01) [] (fun _ => 0x7e00) (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0x7e01, rfl, by kernel_rfl, by decide⟩

theorem reverse_bf16 : (function trip_f16_new).Refuted (function trip_bf16_old) :=
  refuted (entry 0x7f81) [] (fun _ => 0x7fc0) (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0x7f81, rfl, by kernel_rfl, by decide⟩

/-! ## 29A06: one execution has one result -/

theorem xor_same (n : Nat) (run : Nat → Nat → Nat) (u : BitVec 16) :
    Op.xor.eval (siteValue 32 run n (.val u)) (siteValue 32 run n (.val u)) = .val 0 :=
  congrArg Value.val (BitVec.xor_self (x := BitVec.ofNat 32 (run u.toNat n)))

theorem xor_signs (env : FPEnv) :
    Op.xor.eval (siteValue 32 (castRun env .half .single) 0 (.val 0x7c01#16))
      (siteValue 32 (castRun env .half .single) 1 (.val 0x7c01#16)) = .val 0x80000000 := by
  have n : FPFormat.half.isNaN 0x7c01 = true := by decide
  have a : castRun env .half .single 0x7c01 0 = 0x7fc00000 := by rw [castRun, n]; rfl
  have b : castRun env .half .single 0x7c01 1 = 0xffc00000 := by rw [castRun, n]; rfl
  show Value.val (BitVec.ofNat 32 (castRun env .half .single 0x7c01 0) ^^^
    BitVec.ofNat 32 (castRun env .half .single 0x7c01 1)) = _
  rw [a, b]
  rfl

/-- The two target conversions take a positive and a negative NaN. For each source
    choice, the two reads agree, so the XOR is zero. -/
theorem split_choice : (function split_choice_old).Refuted (function split_choice_new) :=
  refuted (entry 0x7c01) [0, 0, 0, 1] (fun _ => 0x80000000)
    (fun env => ⟨_, rfl, by kernel_exact xor_signs env⟩)
    fun env ns => ⟨_, 0, rfl, by
      kernel_exact xor_same (ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) (castRun env .half .single) 0x7c01, by decide⟩

def twoReads : List FPInst := [.cast .half .single 2 1, .cast .half .single 3 1, .base (.det ⟨32, 4, .input 2⟩),
  .base (.det ⟨32, 5, .input 3⟩), .base (.det ⟨32, 6, .bin .xor (.input 4) (.input 5)⟩)]
def oneRead : List FPInst := [.cast .half .single 2 1, .base (.det ⟨32, 3, .input 2⟩),
  .base (.det ⟨32, 4, .input 2⟩), .base (.det ⟨32, 5, .bin .xor (.input 3) (.input 4)⟩)]

/-- Two independent choices can take one common value. -/
theorem merge_valid : FPValid twoReads oneRead [(16, 1, 1)] [(32, 6, 5)] := by
  refine FPValid.of_coins fun env so sn hin ns => ?_
  have r : GMIR.Refines (so 16 1) (sn 16 1) := hin (16, 1, 1) (List.mem_singleton.2 rfl)
  have s := siteValue_refines (w := 32) (run := castRun env .half .single) (ns.headD 0 % 2 ^ FPFormat.single.coins) r
  refine ⟨[ns.headD 0, ns.headD 0], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  have x : ∀ {a b : Value 32}, GMIR.Refines a b → GMIR.Refines (Op.xor.eval a a) (Op.xor.eval b b) := by
    intro a b h
    rcases refines_iff.1 h with p | p
    · rw [p]; exact True.intro
    · rw [p]; exact .refl _
  exact x s

theorem merge_choice : (function split_choice_new).Refines (function split_choice_old) :=
  proved (D := { kill := 0x3fc }) (.append read_same (.append
    (FPSim.forget (FPSim.region (D' := { kill := 0x3fc, pairs := [(32, 6, 5)] }) merge_valid (by decide +kernel)))
    (moved (A := [⟨32, vgpr0, .input 6⟩]) (B := [⟨32, vgpr0, .input 5⟩])
      (ins := [(32, 6, 5)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel))))
    (by decide +kernel)

/-! ## 29A07: sign operations and G_FCANONICALIZE -/

theorem double_neg_valid : FPValid (([⟨16, 2, .bin .xor (.input 1) (.lit 0x8000#16)⟩,
    ⟨16, 3, .bin .xor (.input 2) (.lit 0x8000#16)⟩] : List Inst).map fun i => .base (.det i)) []
    [(16, 1, 1)] [(16, 3, 1)] := by
  refine FPValid.of_coins fun env so sn hin ns => ⟨[], ?_⟩
  have r : GMIR.Refines (so 16 1) (sn 16 1) := hin (16, 1, 1) (List.mem_singleton.2 rfl)
  show ∃ tn, _ ∧ _
  refine ⟨sn, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  have two : ∀ v : Value 16, Op.xor.eval (Op.xor.eval v (.val 0x8000#16)) (.val 0x8000#16) = v := by
    intro v
    cases v with
    | poison => rfl
    | val x => exact congrArg Value.val (show x ^^^ 0x8000#16 ^^^ 0x8000#16 = x by rw [BitVec.xor_assoc]; simp)
  have e : GMIR.Refines (Op.xor.eval (Op.xor.eval (so 16 1) (.val 0x8000#16)) (.val 0x8000#16)) (sn 16 1) := by
    rw [two]; exact r
  exact e

theorem double_neg : (function double_neg_old).Refines (function trip_f16_new) :=
  proved (D := { kill := 0xfc }) (.append read_same (.append (FPSim.forget (FPSim.region (D' := tail) double_neg_valid (by decide +kernel)))
    (moved (A := write 3 4) (B := write 1 2) (ins := [(16, 3, 1)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel))))
    (by decide +kernel)

/-- The result for a NaN of `f16`, as one value. `s` and `p` are the choice or the constant of the target. -/
theorem canon_half (env : FPEnv) (n : Nat) : ∃ s p, s < 2 ∧ p < 512 ∧
    canonRun env .half 0x7c01 n = s * 32768 + 32256 + p := by
  have nan : FPFormat.half.isNaN 0x7c01 = true := by decide
  have form : ∀ s p, FPFormat.half.nan s 1 p = s * 32768 + 32256 + p := by
    intro s p
    show s * 32768 + 31 * 1024 + (1 * 512 + p) = _
    omega
  cases c : env.canonical .half with
  | none => exact ⟨n % 2, 1, Nat.mod_lt _ (by decide), by decide, by simp only [canonRun, nan, c, ite_true]; exact form _ _⟩
  | some e => exact ⟨e.1 % 2, e.2 % 512, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), by
      simp only [canonRun, nan, c, ite_true]; exact form _ _⟩

/-- The word that `G_ZEXT` makes from a result of G_FCANONICALIZE is not the signaling operand. -/
theorem canon_changes (env : FPEnv) (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 16 (canonRun env .half 0x7c01 n)) ≠ 0x7c01#32 := by
  obtain ⟨s, p, hs, hp, e⟩ := canon_half env n
  rw [e]
  intro h
  have t := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at t
  omega

/-- The source has only quiet results, and the target keeps a signaling NaN. -/
theorem drop_canonicalize : (function drop_canonicalize_old).Refuted (function trip_f16_new) :=
  refuted (entry 0x7c01) [] (fun _ => 0x7c01) (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun env ns =>
    ⟨_, BitVec.setWidth 32 (BitVec.ofNat 16 (canonRun env .half 0x7c01 (ns.tail.tail.headD 0 % 2 ^ FPFormat.half.coins))),
      rfl, by kernel_rfl, canon_changes env _⟩

theorem add_canonicalize : (function trip_f16_new).Refuted (function drop_canonicalize_old) :=
  refuted (entry 0x7c01) [] (fun env => BitVec.setWidth 32 (BitVec.ofNat 16 (canonRun env .half 0x7c01 0)))
    (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun env _ => ⟨_, 0x7c01, rfl, by kernel_rfl, (canon_changes env 0).symm⟩

/-! Two executions of G_FCANONICALIZE, and the XOR of their bits. -/

def canon_twice : List FPInst :=
  [.base (.det ⟨32, 0, (.input vgpr0 : Expr 32)⟩),
   .base (.det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩),
   .canon .half 2 1,
   .canon .half 3 1,
   .base (.det ⟨16, 4, (.input 2 : Expr 16)⟩),
   .base (.det ⟨16, 5, (.input 3 : Expr 16)⟩),
   .base (.det ⟨16, 6, .bin .xor (.input 4 : Expr 16) (.input 5 : Expr 16)⟩),
   .base (.det ⟨32, 7, .resize false (.input 6 : Expr 16)⟩),
   .base (.det ⟨32, vgpr0, (.input 7 : Expr 32)⟩)]

/-- With one canonical NaN the two results are equal, for each list of choices. -/
theorem canon_twice_single {env : FPEnv} {e : Nat × Nat} (c : env.canonical .half = some e) (ns : List Nat) :
    ∃ to, fpRun env canon_twice ns (entry 0x7c01) = some to ∧ to 32 vgpr0 = .val 0 := by
  refine ⟨_, rfl, ?_⟩
  have nan : FPFormat.half.isNaN 0x7c01 = true := by decide
  have same : ∀ a b : Nat, BitVec.setWidth 32 (BitVec.ofNat 16 (canonRun env .half 0x7c01 a) ^^^
      BitVec.ofNat 16 (canonRun env .half 0x7c01 b)) = 0#32 := by
    intro a b
    rw [canon_single c nan nan a b, BitVec.xor_self]
    rfl
  have s := congrArg Value.val (same (ns.tail.tail.headD 0 % 2 ^ FPFormat.half.coins)
    (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.half.coins))
  kernel_exact s

/-- Without one, the sign of each execution is free. -/
theorem canon_twice_free {env : FPEnv} (c : env.canonical .half = none) :
    ∃ to, fpRun env canon_twice [0, 0, 0, 1] (entry 0x7c01) = some to ∧ to 32 vgpr0 = .val 0x8000 := by
  refine ⟨_, rfl, ?_⟩
  have nan : FPFormat.half.isNaN 0x7c01 = true := by decide
  have a : canonRun env .half 0x7c01 0 = 0x7e01 := by simp only [canonRun, nan, c, ite_true]; rfl
  have b : canonRun env .half 0x7c01 1 = 0xfe01 := by simp only [canonRun, nan, c, ite_true]; rfl
  have s : BitVec.setWidth 32 (BitVec.ofNat 16 (canonRun env .half 0x7c01 0) ^^^
      BitVec.ofNat 16 (canonRun env .half 0x7c01 1)) = 0x8000#32 := by rw [a, b]; rfl
  have s' := congrArg Value.val s
  kernel_exact s'

theorem drop_abs : (function drop_abs_old).Refuted (function trip_f16_new) :=
  refuted (entry 0xfc01) [] (fun _ => 0xfc01) (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0x7c01, rfl, by kernel_rfl, by decide⟩

/-! ## 29A03: bits and values -/

theorem bitcasts : (function bitcasts_old).Refines (function trip_f16_new) :=
  proved (D := { kill := 0xfc }) (.append read_same
    (moved (A := [⟨16, 2, .input 1⟩, ⟨16, 3, .input 2⟩] ++ write 3 4) (B := write 1 2) (ins := [(16, 1, 1)])
      (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel))) (by decide +kernel)

/-- `fcmp oeq` gives true for the two zeros (`FPFormat.zeros`), and the functions are different. -/
theorem zero_sign : (function zero_sign_old).Refuted (function zero_sign_new) :=
  refuted (entry 0) [] (fun _ => 0x80000000) (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0, rfl, by kernel_rfl, by decide⟩

/-! ## Report -/

#print axioms trip_f16
#print axioms trip_bf16
#print axioms reverse_f16
#print axioms reverse_f16_quiet
#print axioms reverse_bf16
#print axioms split_choice
#print axioms merge_choice
#print axioms double_neg
#print axioms drop_canonicalize
#print axioms add_canonicalize
#print axioms drop_abs
#print axioms bitcasts
#print axioms zero_sign
#print axioms canon_quiet
#print axioms canon_single
#print axioms fpProgram_det
#print axioms fpProgram_det_refuted
#print axioms canon_twice_single
#print axioms canon_twice_free
#print axioms FPFormat.boundary_classes
#print axioms FPFormat.single_patterns
#print axioms FPFormat.half_3c00
#print axioms FPFormat.bfloat_3c00
#print axioms FPFormat.zeros
#print axioms FPFormat.nan_not_equal
#print axioms FPFormat.encode_fields
#print axioms FPFormat.nan_fields
#print axioms classBit_half
#print axioms classBit_single
#print axioms classBit_double
#print axioms classBit_not_bfloat
#print axioms nanAllowed_iff
#print axioms castRun_nan_iff
#print axioms resize_exact
#print axioms neg_xor
#print axioms abs_and
#print axioms sign_masks
#print axioms FPInst.step_run
#print axioms runs_fpRun
#print axioms FPSim.site
#print axioms FPSim.extend
#print axioms FPSim.truncate
#print axioms FPSim.region
#print axioms FPProgram.refines_of_block
#print axioms FPProgram.refuted_of_block
#print axioms FPProgram.Refuted.not_refines
#print axioms trip_run

open Lean in
def shown (A : List FPInst) : Json := if h : A.all FPInst.direct = true then (function A h).json else Json.null

open Lean in
#eval IO.println (Json.mkObj ((cases.map fun (n, a, b) => (n, toJson [shown a, shown b])) ++
  [("canon_twice", toJson [(function canon_twice).json])])).compress

end RegionFloatSitesTest
