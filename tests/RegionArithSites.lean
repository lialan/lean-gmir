import GMIR.FPArithRules
import GMIR.FPFold
import Lean.Elab.Tactic.ElabTerm

/-!
Arithmetic, division and square root in complete functions (Phase 2.9, 29B05 to 29B08).

Each program is the import of one side of a pair of ARITH in tests/arith_site_cases.py.
tests/test_arith_sites.py compares the lists. Each theorem holds for EACH `FPEnv`, and a
refutation covers each choice of the source. The form is that of tests/RegionFloatSites.lean.
-/

namespace RegionArithSitesTest
open GMIR RegionCore

open Lean in
/-- `rfl` without a test in the elaborator. The kernel makes the test. -/
elab "kernel_rfl" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  let type ← instantiateMVars (← g.getType)
  let some (α, a, _) := type.eq? | throwError "not an equation"
  g.assign (mkApp2 (.const ``Eq.refl [← Meta.getLevel α]) α a)
  return []

/-- The number of `$vgpr0`. -/
def vgpr0 : Nat := 41190471791152

/-! ## Programs -/

def read : List Inst := [⟨32, 0, .input vgpr0⟩, ⟨16, 1, .resize false (.input 0 : Expr 32)⟩]
/-- The low 16 bits of the result are register `r`, and `t` is free. -/
def write (r t : Nat) : List Inst := [⟨32, t, .resize false (.input r : Expr 16)⟩, ⟨32, vgpr0, .input t⟩]
def det (A : List Inst) : List FPInst := A.map fun i => .base (.det i)

/-- An operation on the 16-bit input and a constant. -/
def binary16 (op : FPArithOp) (f : FPFormat) (c : Nat) : List FPInst :=
  det read ++ ([litInst 16 2 c, .arith op f 3 1 2] ++ det (write 3 4))
def same16 : List FPInst := det read ++ ([] ++ det (write 1 2))
/-- The 16-bit constant `c`. -/
def const16 (c : Nat) : List FPInst := det read ++ ([litInst 16 2 c] ++ det (write 2 3))
/-- An operation with two equal operands. -/
def twice16 (op : FPArithOp) : List FPInst := det read ++ ([.arith op .half 2 1 1] ++ det (write 2 3))
/-- An operation on two constants, and the square root of one. -/
def fold16 (op : FPArithOp) (x y : Nat) : List FPInst :=
  det read ++ ([litInst 16 2 x, litInst 16 3 y, .arith op .half 4 2 3] ++ det (write 4 5))
def foldRoot (x : Nat) : List FPInst := det read ++ ([litInst 16 2 x, .root .half 3 2] ++ det (write 3 4))
def root16 : List FPInst := det read ++ ([.root .half 2 1] ++ det (write 2 3))
def rootAbs : List FPInst :=
  det read ++ ([.base (.det ⟨16, 2, .bin .and (.input 1) (.lit 0x7fff#16)⟩), .root .half 3 2] ++ det (write 3 4))

def binary32 (op : FPArithOp) (c : Nat) : List FPInst :=
  det [⟨32, 0, .input vgpr0⟩] ++ ([litInst 32 1 c, .arith op .single 2 0 1] ++ det [⟨32, vgpr0, .input 2⟩])
def same32 : List FPInst := det [⟨32, 0, .input vgpr0⟩] ++ ([] ++ det [⟨32, vgpr0, .input 0⟩])

/-- tests/test_arith_sites.py compares this table with the import of tests/arith_site_cases.py. -/
def cases : List (String × List FPInst × List FPInst) :=
  [("add_neg_zero_f16", binary16 .add .half 0x8000, same16),
   ("add_neg_zero_bf16", binary16 .add .bfloat 0x8000, same16),
   ("add_neg_zero_f32", binary32 .add 0x80000000, same32),
   ("sub_zero_f16", binary16 .sub .half 0, same16),
   ("add_zero_f16", binary16 .add .half 0, same16),
   ("add_zero_f32", binary32 .add 0, same32),
   ("cancel_f16", twice16 .sub, const16 0),
   ("mul_one_f16", binary16 .mul .half 0x3c00, same16),
   ("mul_one_bf16", binary16 .mul .bfloat 0x3f80, same16),
   ("mul_zero_f16", binary16 .mul .half 0, const16 0),
   ("mul_zero_sign_f16", binary16 .mul .half 0, const16 0),
   ("fold_mul_overflow", fold16 .mul 0x7bff 0x4000, const16 0x7c00),
   ("fold_mul_underflow", fold16 .mul 0x8001 0x3800, const16 0x8000),
   ("div_one_f16", binary16 .div .half 0x3c00, same16),
   ("div_one_f32", binary32 .div 0x3f800000, same32),
   ("div_self_f16", twice16 .div, const16 0x3c00),
   ("fold_div_neg_zero", fold16 .div 0x3c00 0x8000, const16 0xfc00),
   ("div_zero_is_not_ub", fold16 .div 0x3c00 0, const16 0),
   ("fold_third", fold16 .div 0x3c00 0x4200, const16 0x3555),
   ("truncated_two_thirds", fold16 .div 0x4000 0x4200, const16 0x3955),
   ("reciprocal_f16", binary16 .div .half 0x4200, binary16 .mul .half 0x3555),
   ("sqrt_of_abs", root16, rootAbs),
   ("fold_sqrt_two", foldRoot 0x4000, const16 0x3da8),
   ("fold_sqrt_neg_zero", foldRoot 0x8000, const16 0x8000)]

/-! ## The form of a claim -/

def leave : Jump := .ret "fixture-end" [(32, vgpr0)]
def function (A : List FPInst) (direct : A.all FPInst.direct = true := by fp_direct) : FPProgram :=
  ⟨[⟨A, leave⟩], rfl, FPBlock.direct_one direct⟩

/-- `ms` is one target execution with the result `u`. No source execution has the result `u` or poison. -/
theorem refuted {A B : List FPInst} {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true}
    (z : Regs) (ms : List Nat) (u : BitVec 32)
    (new : ∀ env, ∃ tn, fpRun env B ms z = some tn ∧ tn 32 vgpr0 = .val u)
    (old : ∀ env ns, ∃ to v, fpRun env A ns z = some to ∧ to 32 vgpr0 = .val v ∧ v ≠ u) :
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

theorem plain {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D') : FPSim D [] (det A) (det B) D' [] := by
  have s := (FPSim.base (F := []) (ChoicesSim.det h)).forget
  rwa [List.map_map, List.map_map] at s

/-- The same expression on both sides, with other register numbers. -/
theorem moved {D D' : Rel} {A B : List Inst} {ins : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    (same : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) []) o.1 o.2.1 =
      symExec B (initSym (ins.map fun x => (x.1, x.2.2)) []) o.1 o.2.2)
    (ok : regionOK D A B ins [] [] [o] D' = true) : FPSim D [] (det A) (det B) D' [] :=
  plain (.region (regionRule_refl same) ok)

/-! ## Proofs -/

/-- Registers 2 to 7 have different meanings on the two sides. -/
theorem in16 {A B : List FPInst} {r s t u : Nat} {ins : List (Nat × Nat × Nat)}
    (valid : FPValid A B ins [(16, r, s)])
    (ok : fpRegionOK {} A B ins [(16, r, s)] { kill := 0xfc, pairs := [(16, r, s)] } = true)
    (last : FPSim { kill := 0xfc, pairs := [(16, r, s)] } [] (det (write r t)) (det (write s u)) { kill := 0xfc } [])
    (da : A.all FPInst.direct = true := by fp_direct) (db : B.all FPInst.direct = true := by fp_direct) :
    (function (det read ++ (A ++ det (write r t)))).Refines (function (det read ++ (B ++ det (write s u)))) :=
  FPProgram.refines_of_block (D := { kill := 0xfc })
    (.append (plain (.same (by decide +kernel))) (.append (.region valid ok) last)) (by decide +kernel)

theorem last_same : FPSim { kill := 0xfc, pairs := [(16, 3, 1)] } [] (det (write 3 4)) (det (write 1 2)) { kill := 0xfc } [] :=
  moved (ins := [(16, 3, 1)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel)
theorem last_fold : FPSim { kill := 0xfc, pairs := [(16, 4, 2)] } [] (det (write 4 5)) (det (write 2 3)) { kill := 0xfc } [] :=
  moved (ins := [(16, 4, 2)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel)
theorem last_root : FPSim { kill := 0xfc, pairs := [(16, 3, 2)] } [] (det (write 3 4)) (det (write 2 3)) { kill := 0xfc } [] :=
  moved (ins := [(16, 3, 2)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel)

theorem in32 {A : List FPInst} (valid : FPValid A [] [(32, 0, 0)] [(32, 2, 0)])
    (ok : fpRegionOK {} A [] [(32, 0, 0)] [(32, 2, 0)] { kill := 0x16, pairs := [(32, 2, 0)] } = true)
    (da : A.all FPInst.direct = true := by fp_direct) :
    (function (det [⟨32, 0, .input vgpr0⟩] ++ (A ++ det [⟨32, vgpr0, .input 2⟩]))).Refines (function same32) :=
  FPProgram.refines_of_block (D := { kill := 0x16 })
    (.append (plain (.same (by decide +kernel))) (.append (.region valid ok)
      (moved (ins := [(32, 2, 0)]) (o := (32, vgpr0, vgpr0)) rfl (by decide +kernel)))) (by decide +kernel)

theorem half_in : FPFormat.half ∈ FPFormat.all := by decide
theorem bfloat_in : FPFormat.bfloat ∈ FPFormat.all := by decide
theorem single_in : FPFormat.single ∈ FPFormat.all := by decide

theorem add_neg_zero_f16 : (function (binary16 .add .half 0x8000)).Refines (function same16) :=
  in16 (add_zero_valid half_in 1 1 3 2 (by decide)) (by decide +kernel) last_same
theorem add_neg_zero_bf16 : (function (binary16 .add .bfloat 0x8000)).Refines (function same16) :=
  in16 (add_zero_valid bfloat_in 1 1 3 2 (by decide)) (by decide +kernel) last_same
theorem add_neg_zero_f32 : (function (binary32 .add 0x80000000)).Refines (function same32) :=
  in32 (add_zero_valid single_in 0 0 2 1 (by decide)) (by decide +kernel)
theorem sub_zero_f16 : (function (binary16 .sub .half 0)).Refines (function same16) :=
  in16 (sub_zero_valid half_in 1 1 3 2 (by decide)) (by decide +kernel) last_same
theorem mul_one_f16 : (function (binary16 .mul .half 0x3c00)).Refines (function same16) :=
  in16 (mul_one_valid half_in 1 1 3 2 (by decide)) (by decide +kernel) last_same
theorem mul_one_bf16 : (function (binary16 .mul .bfloat 0x3f80)).Refines (function same16) :=
  in16 (mul_one_valid bfloat_in 1 1 3 2 (by decide)) (by decide +kernel) last_same
theorem div_one_f16 : (function (binary16 .div .half 0x3c00)).Refines (function same16) :=
  in16 (div_one_valid half_in 1 1 3 2 (by decide)) (by decide +kernel) last_same
theorem div_one_f32 : (function (binary32 .div 0x3f800000)).Refines (function same32) :=
  in32 (div_one_valid single_in 0 0 2 1 (by decide)) (by decide +kernel)

theorem folded {op : FPArithOp} {x y z : Nat} (lx : x < 65536) (ly : y < 65536) (nx : FPFormat.half.isNaN x = false)
    (ny : FPFormat.half.isNaN y = false) (value : FPFormat.half.arith op x y = some z) :
    (function (fold16 op x y)).Refines (function (const16 z)) :=
  in16 (fold_valid (f := .half) lx ly nx ny value 2 3 4 2 (by decide)) (by kernel_rfl) last_fold
theorem folded_root {x z : Nat} (lx : x < 65536) (nx : FPFormat.half.isNaN x = false)
    (value : FPFormat.half.root x = some z) : (function (foldRoot x)).Refines (function (const16 z)) :=
  in16 (fold_root_valid (f := .half) lx nx value 2 3 2) (by kernel_rfl) last_root

theorem fold_mul_overflow : (function (fold16 .mul 0x7bff 0x4000)).Refines (function (const16 0x7c00)) :=
  folded (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fold_mul_underflow : (function (fold16 .mul 0x8001 0x3800)).Refines (function (const16 0x8000)) :=
  folded (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fold_div_neg_zero : (function (fold16 .div 0x3c00 0x8000)).Refines (function (const16 0xfc00)) :=
  folded (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fold_third : (function (fold16 .div 0x3c00 0x4200)).Refines (function (const16 0x3555)) :=
  folded (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem truncated_two_thirds : (function (fold16 .div 0x4000 0x4200)).Refines (function (const16 0x3955)) :=
  folded (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fold_sqrt_two : (function (foldRoot 0x4000)).Refines (function (const16 0x3da8)) :=
  folded_root (by decide) (by decide +kernel) (by decide +kernel)
theorem fold_sqrt_neg_zero : (function (foldRoot 0x8000)).Refines (function (const16 0x8000)) :=
  folded_root (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Refutations -/

theorem add_zero_f16 : (function (binary16 .add .half 0)).Refuted (function same16) :=
  refuted (entry 0x8000) [] 0x8000 (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0, rfl, by kernel_rfl, by decide⟩
theorem add_zero_f32 : (function (binary32 .add 0)).Refuted (function same32) :=
  refuted (entry 0x80000000) [] 0x80000000 (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0, rfl, by kernel_rfl, by decide⟩
/-- `-1 * 0` is -0. -/
theorem mul_zero_sign_f16 : (function (binary16 .mul .half 0)).Refuted (function (const16 0)) :=
  refuted (entry 0xbc00) [] 0 (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0x8000, rfl, by kernel_rfl, by decide⟩
/-- A division by zero has the result +inf, so it does not permit each target. -/
theorem div_zero_is_not_ub : (function (fold16 .div 0x3c00 0)).Refuted (function (const16 0)) :=
  refuted (entry 0) [] 0 (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0x7c00, rfl, by kernel_rfl, by decide⟩
theorem reciprocal_f16 : (function (binary16 .div .half 0x4200)).Refuted (function (binary16 .mul .half 0x3555)) :=
  refuted (entry 0x3c01) [] 0x3556 (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, 0x3557, rfl, by kernel_rfl, by decide⟩

/-- The word that G_ZEXT makes from an invalid result has the bits of a quiet NaN. -/
theorem nan_word {y : Nat} (h : ∃ s < 2, ∃ p < 2 ^ (FPFormat.half.frac - 1), y = FPFormat.half.nan s 1 p) {u : BitVec 32}
    (small : u.toNat < 32256) : BitVec.setWidth 32 (BitVec.ofNat 16 y) ≠ u := by
  obtain ⟨s, hs, p, hp, rfl⟩ := h
  have form : FPFormat.half.nan s 1 p = s * 32768 + 32256 + p := by
    show s * 32768 + 31 * 1024 + (1 * 512 + p) = _
    omega
  have hp' : p < 512 := hp
  rw [form]
  intro e
  have t := congrArg BitVec.toNat e
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at t
  omega

/-- 29B05: inf - inf is a NaN. -/
theorem cancel_f16 : (function (twice16 .sub)).Refuted (function (const16 0)) :=
  refuted (entry 0x7c00) [] 0 (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun env ns =>
    ⟨_, BitVec.setWidth 32 (BitVec.ofNat 16 (arithRun env .sub .half 0x7c00 0x7c00
      (ns.tail.tail.headD 0 % 2 ^ FPFormat.half.coins))), rfl, by kernel_rfl,
      nan_word (invalid_arith env (by decide +kernel) (by decide +kernel) (by decide +kernel) _) (by decide)⟩
/-- 29B06: inf * 0 is a NaN. -/
theorem mul_zero_f16 : (function (binary16 .mul .half 0)).Refuted (function (const16 0)) :=
  refuted (entry 0x7c00) [] 0 (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun env ns =>
    ⟨_, BitVec.setWidth 32 (BitVec.ofNat 16 (arithRun env .mul .half 0x7c00 0
      (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.half.coins))), rfl, by kernel_rfl,
      nan_word (invalid_arith env (by decide +kernel) (by decide +kernel) (by decide +kernel) _) (by decide)⟩
/-- 29B07: 0 / 0 is a NaN. -/
theorem div_self_f16 : (function (twice16 .div)).Refuted (function (const16 0x3c00)) :=
  refuted (entry 0) [] 0x3c00 (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun env ns =>
    ⟨_, BitVec.setWidth 32 (BitVec.ofNat 16 (arithRun env .div .half 0 0
      (ns.tail.tail.headD 0 % 2 ^ FPFormat.half.coins))), rfl, by kernel_rfl,
      nan_word (invalid_arith env (by decide +kernel) (by decide +kernel) (by decide +kernel) _) (by decide)⟩
/-- 29B08: the root of -4 is a NaN, and the target has 2. -/
theorem sqrt_of_abs : (function root16).Refuted (function rootAbs) :=
  refuted (entry 0xc400) [] 0x4000 (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun env ns =>
    ⟨_, BitVec.setWidth 32 (BitVec.ofNat 16 (rootRun env .half 0xc400
      (ns.tail.tail.headD 0 % 2 ^ FPFormat.half.coins))), rfl, by kernel_rfl,
      nan_word (invalid_root env (by decide +kernel) (by decide +kernel) _) (by decide)⟩

/-! ## Report -/

#print axioms add_neg_zero_f16
#print axioms add_neg_zero_bf16
#print axioms add_neg_zero_f32
#print axioms sub_zero_f16
#print axioms add_zero_f16
#print axioms add_zero_f32
#print axioms cancel_f16
#print axioms mul_one_f16
#print axioms mul_one_bf16
#print axioms mul_zero_f16
#print axioms mul_zero_sign_f16
#print axioms fold_mul_overflow
#print axioms fold_mul_underflow
#print axioms div_one_f16
#print axioms div_one_f32
#print axioms div_self_f16
#print axioms fold_div_neg_zero
#print axioms div_zero_is_not_ub
#print axioms fold_third
#print axioms truncated_two_thirds
#print axioms reciprocal_f16
#print axioms sqrt_of_abs
#print axioms fold_sqrt_two
#print axioms fold_sqrt_neg_zero
#print axioms add_zero_valid
#print axioms sub_zero_valid
#print axioms mul_one_valid
#print axioms div_one_valid
#print axioms fold_valid
#print axioms fold_root_valid
#print axioms arithRun_nan_iff
#print axioms rootRun_nan_iff
#print axioms roundQuotient_nearest
#print axioms rootProxy_order
#print axioms FPFormat.round_units
#print axioms round_pack_half
#print axioms round_pack_single
#print axioms round_pack_double
#print axioms add_values
#print axioms mul_values
#print axioms div_values
#print axioms root_values
#print axioms FPInst.step_run
#print axioms FPSim.site₂
#print axioms FPSim.site
#print axioms FPBits.order_key
#print axioms FPBits.order_units
#print axioms FPBits.order_neg
#print axioms FPBits.order_zero
#print axioms FPBits.class_neg
#print axioms FPBits.class_abs
#print axioms FPBits.copy_same
#print axioms FPBits.copy_narrow
#print axioms FPBits.copy_wide
#print axioms FPBits.class_bfloat
#print axioms FPBits.units_bfloat

open Lean in
def shown (A : List FPInst) : Json := if h : A.all FPInst.direct = true then (function A h).json else Json.null

open Lean in
#eval IO.println (Json.mkObj (cases.map fun (n, a, b) => (n, toJson [shown a, shown b]))).compress

end RegionArithSitesTest
