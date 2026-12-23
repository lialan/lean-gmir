import GMIR
import Lean.Elab.Command
import Lean.Elab.Tactic.ElabTerm

/-!
Precision and integer conversions (Phase 2.9, 29C01 to 29C07): the theorems that the production cases use.

The production cases are in tests/convert_cases.py. tests/test_region_convert.py runs this file. The theorems here
show that each limit is exact: one more bit, or a second rounding, gives another result.

`Functions` has theorems about complete functions with precision conversions (29C01 to 29C03). Each program there is the import of one
side of a pair of convert_cases.py with the same name. Each theorem holds for each `FPEnv`, and a refutation covers each choice of
the source.
-/

namespace RegionConvertTest.Functions
open GMIR RegionCore FPConvert

open Lean in
/-- `exact` without a test of the type in the elaborator. The kernel makes the test. -/
elab "kernel_exact " t:term : tactic => Elab.Tactic.withMainContext do
  let e ← Elab.Tactic.elabTerm t none
  (← Elab.Tactic.getMainGoal).assign (← instantiateMVars e)
  Elab.Tactic.replaceMainGoal []

/-! ## Programs -/

def vgpr0 : Nat := 1048576
def vgpr0_vgpr1 : Nat := 1048577
def vgpr4 : Nat := 1048832

/-- The low 16 bits of the result are register `r`, and `t` is free. -/
def write (r t : Nat) : List Inst := [⟨32, t, .resize false (.input r : Expr 16)⟩, ⟨32, vgpr4, .input t⟩]
def det (A : List Inst) : List FPInst := A.map fun i => .base (.det i)

def read16 : List Inst := [⟨32, 0, .input vgpr0⟩, ⟨16, 1, .resize false (.input 0 : Expr 32)⟩]
def read32 : List Inst := [⟨32, 0, .input vgpr0⟩]
def keep16 : List FPInst := det (read16 ++ write 1 2)
def keep32 : List FPInst := det (read32 ++ [⟨32, vgpr4, .input 0⟩])

def trip16 : List FPInst := det read16 ++ [.cast .half .double 2 1, .cast .double .half 3 2] ++ det (write 3 4)
/-- `f32` through the format `b`. -/
def trip32 (b : FPFormat) : List FPInst :=
  det read32 ++ [.cast .single b 1 0, .cast b .single 2 1] ++ det [⟨32, vgpr4, .input 2⟩]

/-- G_FPTRUNC of the `f32` constant `x`, and the constant `y`. -/
def truncated (b : FPFormat) (x : BitVec 32) : List FPInst :=
  [.base (.det ⟨32, 0, .lit x⟩), .cast .single b 1 0] ++ det (write 1 2)
def word (y : BitVec 16) : List FPInst := det [⟨16, 0, .lit y⟩] ++ det (write 0 1)

def direct : List FPInst := det [⟨64, 0, .input vgpr0_vgpr1⟩] ++ [.cast .double .half 1 0] ++ det (write 1 2)
def twice : List FPInst := det [⟨64, 0, .input vgpr0_vgpr1⟩] ++
  [.cast .double .single 1 0, .cast .single .half 2 1] ++ det (write 2 3)

/-- G_FPTOSI of the `f32` input, and of the same value in `f16`. -/
def whole : List FPInst := det (read32 ++ [⟨32, 1, .fromFP true (.input 0 : Expr 32)⟩, ⟨32, vgpr4, .input 1⟩])
def narrowed : List FPInst :=
  det read32 ++ [.cast .single .half 1 0] ++ det [⟨32, 2, .fromFP true (.input 1 : Expr 16)⟩, ⟨32, vgpr4, .input 2⟩]

/-- tests/test_region_convert.py compares this table with the import of `CASES`. -/
def cases : List (String × List FPInst × List FPInst) :=
  [("trip_f16_f64", trip16, keep16), ("trip_f32_f64", trip32 .double, keep32),
   ("narrow_f32_f16", trip32 .half, keep32), ("narrow_f32_bf16", trip32 .bfloat, keep32),
   ("tie_f16", truncated .half 0x3f801000, word 0x3c00), ("tie_f16_up", truncated .half 0x3f801000, word 0x3c01),
   ("above_f16", truncated .half 0x3f801001, word 0x3c01), ("below_f16", truncated .half 0x3f800fff, word 0x3c00),
   ("odd_tie_f16", truncated .half 0x3f803000, word 0x3c02),
   ("tie_bf16", truncated .bfloat 0x3f808000, word 0x3f80), ("tie_bf16_up", truncated .bfloat 0x3f808000, word 0x3f81),
   ("above_bf16", truncated .bfloat 0x3f808001, word 0x3f81), ("below_bf16", truncated .bfloat 0x3f807fff, word 0x3f80),
   ("f16_point_for_bf16", truncated .bfloat 0x3f801001, word 0x3f81),
   ("round_twice_f16", direct, twice), ("round_once_f16", twice, direct),
   ("narrow_then_integer", whole, narrowed)]

/-! ## The form of a claim -/

def leave : Jump := .ret "fixture-end" [(32, vgpr4)]
def function (A : List FPInst) (direct : A.all FPInst.direct = true := by fp_direct) : FPProgram :=
  ⟨[⟨A, leave⟩], rfl, FPBlock.direct_one direct⟩

theorem proved {A B : List FPInst} {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} {D : Rel}
    {F : List OldFact} (sim : FPSim {} [] A B D F) (term : termOK (fun _ => {}) D leave leave = true) :
    (function A da).Refines (function B db) := FPProgram.refines_of_block sim term

/-- The target has one result `u` with the choices 0. Each source execution has the result `v`. -/
theorem refuted {A B : List FPInst} {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (z : Regs)
    (u v : BitVec 32) (ne : v ≠ u)
    (new : ∀ env, ∃ tn, fpRun env B [] z = some tn ∧ tn 32 vgpr4 = .val u)
    (old : ∀ env ns, ∃ to, fpRun env A ns z = some to ∧ to 32 vgpr4 = .val v) :
    (function A da).Refuted (function B db) := by
  refine FPProgram.refuted_of_block z fun env => ?_
  obtain ⟨tn, run, e⟩ := new env
  refine ⟨[], tn, _, run, rfl, fun ns => ?_⟩
  obtain ⟨to, run', e'⟩ := old env ns
  refine ⟨to, _, run', rfl, ?_⟩
  rintro ⟨_, ⟨_, _, r⟩, _⟩
  have r' : GMIR.Refines (to 32 vgpr4) (tn 32 vgpr4) := r
  rw [e, e'] at r'
  exact ne r'

theorem plain {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D') : FPSim D [] (det A) (det B) D' [] := by
  have s := (FPSim.base (F := []) (ChoicesSim.det h)).forget
  rwa [List.map_map, List.map_map] at s

/-- The same expression on both sides, with other register numbers. -/
theorem moved {D D' : Rel} {A B : List Inst} {ins : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    (same : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) []) o.1 o.2.1 =
      symExec B (initSym (ins.map fun x => (x.1, x.2.2)) []) o.1 o.2.2)
    (ok : regionOK D A B ins [] [] [o] D' = true) : FPSim D [] (det A) (det B) D' [] :=
  plain (.region (regionRule_refl same) ok)

/-! ## 29C01 -/

theorem trip_f16_f64 : (function trip16).Refines (function keep16) :=
  proved (D := { kill := 0xfc }) (.append (.append (plain (.same (D := {}) (by decide +kernel)))
    (.region (D' := { kill := 0xfc, pairs := [(16, 3, 1)] })
      (trip_region (a := .half) (b := .double) (by decide) 1 1 2 3) (by decide +kernel)))
    (moved (A := write 3 4) (B := write 1 2) (ins := [(16, 3, 1)]) (o := (32, vgpr4, vgpr4)) rfl (by decide +kernel)))
    (by decide +kernel)

theorem trip_f32_f64 : (function (trip32 .double)).Refines (function keep32) :=
  proved (D := { kill := 0xfe }) (.append (.append (plain (.same (D := {}) (by decide +kernel)))
    (.region (D' := { kill := 0xfe, pairs := [(32, 2, 0)] })
      (trip_region (a := .single) (b := .double) (by decide) 0 0 1 2) (by decide +kernel)))
    (moved (A := [⟨32, vgpr4, .input 2⟩]) (B := [⟨32, vgpr4, .input 0⟩]) (ins := [(32, 2, 0)])
      (o := (32, vgpr4, vgpr4)) rfl (by decide +kernel)))
    (by decide +kernel)

/-- One conversion of a value that is not a NaN has one result, for each choice and each target. -/
theorem step {a b : FPFormat} (env : FPEnv) (n : Nat) {x : BitVec a.width} {y : BitVec b.width}
    (h : (a.isNaN x.toNat == false && castValue a b x.toNat == y.toNat) = true) :
    siteValue b.width (castRun env a b) n (.val x) = .val y := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [siteValue, castRun_value h.1, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- 1 + 2⁻²³ becomes 1. -/
theorem narrow_f32_f16 : (function (trip32 .half)).Refuted (function keep32) :=
  refuted (entryRegs [(32, vgpr0, 0x3f800001)]) 0x3f800001 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, rfl⟩) fun env ns => ⟨_, rfl, by
      have s := step (a := .single) (b := .half) (x := 0x3f800001) (y := 0x3c00) env
        (ns.tail.headD 0 % 2 ^ FPFormat.half.coins) (by decide +kernel)
      have t := step (a := .half) (b := .single) (x := 0x3c00) (y := 0x3f800000) env
        (ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) (by decide +kernel)
      rw [← s] at t
      kernel_exact t⟩

theorem narrow_f32_bf16 : (function (trip32 .bfloat)).Refuted (function keep32) :=
  refuted (entryRegs [(32, vgpr0, 0x3f800001)]) 0x3f800001 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, rfl⟩) fun env ns => ⟨_, rfl, by
      have s := step (a := .single) (b := .bfloat) (x := 0x3f800001) (y := 0x3f80) env
        (ns.tail.headD 0 % 2 ^ FPFormat.bfloat.coins) (by decide +kernel)
      have t := step (a := .bfloat) (b := .single) (x := 0x3f80) (y := 0x3f800000) env
        (ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) (by decide +kernel)
      rw [← s] at t
      kernel_exact t⟩

/-! ## 29C02 -/

theorem truncated_half {x : BitVec 32} {y : BitVec 16}
    (h : (FPFormat.single.isNaN x.toNat == false && castValue .single .half x.toNat == y.toNat) = true) :
    (function (truncated .half x)).Refines (function (word y)) := by
  refine proved (D := { kill := 0x1f }) (.append (.region (D' := { kill := 0x1f, pairs := [(16, 1, 0)] }) (ins := [])
    (outs := [(16, 1, 0)]) (.of_coins fun env so sn _ ns => ⟨[], ?_⟩)
    (by kernel_exact Eq.refl true))
    (moved (ins := [(16, 1, 0)]) (o := (32, vgpr4, vgpr4)) rfl (by decide +kernel))) (by decide +kernel)
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  exact sameValue_of (step (a := .single) (b := .half) env _ h)
where
  sameValue_of {w : Nat} {a b : Value w} (h : a = b) : GMIR.Refines a b := h ▸ .refl _

theorem truncated_bfloat {x : BitVec 32} {y : BitVec 16}
    (h : (FPFormat.single.isNaN x.toNat == false && castValue .single .bfloat x.toNat == y.toNat) = true) :
    (function (truncated .bfloat x)).Refines (function (word y)) := by
  refine proved (D := { kill := 0x1f }) (.append (.region (D' := { kill := 0x1f, pairs := [(16, 1, 0)] }) (ins := [])
    (outs := [(16, 1, 0)]) (.of_coins fun env so sn _ ns => ⟨[], ?_⟩)
    (by kernel_exact Eq.refl true))
    (moved (ins := [(16, 1, 0)]) (o := (32, vgpr4, vgpr4)) rfl (by decide +kernel))) (by decide +kernel)
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  exact truncated_half.sameValue_of (step (a := .single) (b := .bfloat) env _ h)

theorem tie_f16 : (function (truncated .half 0x3f801000)).Refines (function (word 0x3c00)) :=
  truncated_half (by decide +kernel)
theorem above_f16 : (function (truncated .half 0x3f801001)).Refines (function (word 0x3c01)) :=
  truncated_half (by decide +kernel)
theorem below_f16 : (function (truncated .half 0x3f800fff)).Refines (function (word 0x3c00)) :=
  truncated_half (by decide +kernel)
theorem odd_tie_f16 : (function (truncated .half 0x3f803000)).Refines (function (word 0x3c02)) :=
  truncated_half (by decide +kernel)
theorem tie_bf16 : (function (truncated .bfloat 0x3f808000)).Refines (function (word 0x3f80)) :=
  truncated_bfloat (by decide +kernel)
theorem above_bf16 : (function (truncated .bfloat 0x3f808001)).Refines (function (word 0x3f81)) :=
  truncated_bfloat (by decide +kernel)
theorem below_bf16 : (function (truncated .bfloat 0x3f807fff)).Refines (function (word 0x3f80)) :=
  truncated_bfloat (by decide +kernel)

theorem zext {v : Value 16} {y : BitVec 16} (h : v = .val y) :
    resizeVal (w := 32) false v = .val (y.setWidth 32) := h ▸ rfl

theorem tie_f16_up : (function (truncated .half 0x3f801000)).Refuted (function (word 0x3c01)) :=
  refuted (entryRegs []) 0x3c01 0x3c00 (by decide) (fun _ => ⟨_, rfl, rfl⟩)
    fun env ns => ⟨_, rfl, by
      have s := zext (step (a := .single) (b := .half) (x := 0x3f801000) (y := 0x3c00) env
        (ns.tail.headD 0 % 2 ^ FPFormat.half.coins) (by decide +kernel))
      kernel_exact s⟩

theorem tie_bf16_up : (function (truncated .bfloat 0x3f808000)).Refuted (function (word 0x3f81)) :=
  refuted (entryRegs []) 0x3f81 0x3f80 (by decide) (fun _ => ⟨_, rfl, rfl⟩)
    fun env ns => ⟨_, rfl, by
      have s := zext (step (a := .single) (b := .bfloat) (x := 0x3f808000) (y := 0x3f80) env
        (ns.tail.headD 0 % 2 ^ FPFormat.bfloat.coins) (by decide +kernel))
      kernel_exact s⟩

theorem f16_point_for_bf16 : (function (truncated .bfloat 0x3f801001)).Refuted (function (word 0x3f81)) :=
  refuted (entryRegs []) 0x3f81 0x3f80 (by decide) (fun _ => ⟨_, rfl, rfl⟩)
    fun env ns => ⟨_, rfl, by
      have s := zext (step (a := .single) (b := .bfloat) (x := 0x3f801001) (y := 0x3f80) env
        (ns.tail.headD 0 % 2 ^ FPFormat.bfloat.coins) (by decide +kernel))
      kernel_exact s⟩

/-! ## 29C03: 1 + 2⁻¹¹ + 2⁻²⁵ -/

theorem once_value (env : FPEnv) (n : Nat) :
    resizeVal (w := 32) false (siteValue 16 (castRun env .double .half) n (.val 0x3ff0020000008000#64)) = .val 0x3c01 :=
  zext (step (a := .double) (b := .half) (y := 0x3c01) env n (by decide +kernel))

theorem twice_value (env : FPEnv) (n m : Nat) :
    resizeVal (w := 32) false (siteValue 16 (castRun env .single .half) m
      (siteValue 32 (castRun env .double .single) n (.val 0x3ff0020000008000#64))) = .val 0x3c00 := by
  have s := step (a := .double) (b := .single) (x := 0x3ff0020000008000) (y := 0x3f801000) env n (by decide +kernel)
  have t := zext (step (a := .single) (b := .half) (x := 0x3f801000) (y := 0x3c00) env m (by decide +kernel))
  rw [← s] at t
  exact t

def witness : Regs := entryRegs [(64, vgpr0_vgpr1, 0x3ff0020000008000)]

theorem round_twice_f16 : (function direct).Refuted (function twice) :=
  refuted witness 0x3c00 0x3c01 (by decide)
    (fun env => ⟨_, rfl, by kernel_exact twice_value env 0 0⟩)
    fun env ns => ⟨_, rfl, by kernel_exact once_value env (ns.tail.headD 0 % 2 ^ FPFormat.half.coins)⟩

theorem round_once_f16 : (function twice).Refuted (function direct) :=
  refuted witness 0x3c01 0x3c00 (by decide)
    (fun env => ⟨_, rfl, by kernel_exact once_value env 0⟩)
    fun env ns => ⟨_, rfl, by
      kernel_exact twice_value env (ns.tail.headD 0 % 2 ^ FPFormat.single.coins)
        (ns.tail.tail.headD 0 % 2 ^ FPFormat.half.coins)⟩

theorem narrowed_value (env : FPEnv) (n : Nat) :
    truncateFP (w := 32) true (siteValue 16 (castRun env .single .half) n (.val 0x3fffffff#32)) = .val 2 := by
  have s := step (a := .single) (b := .half) (x := 0x3fffffff) (y := 0x4000) env n (by decide +kernel)
  have t : truncateFP (w := 32) true (.val 0x4000#16) = .val 2 := by decide +kernel
  exact (congrArg (truncateFP (w := 32) true) s).trans t

/-- The value directly below 2: the integer is 1. The nearest `f16` value is 2. -/
theorem narrow_then_integer : (function whole).Refuted (function narrowed) :=
  refuted (entryRegs [(32, vgpr0, 0x3fffffff)]) 2 1 (by decide)
    (fun env => ⟨_, rfl, by kernel_exact narrowed_value env 0⟩)
    fun _ _ => ⟨_, rfl, by
      have s : truncateFP (w := 32) true (.val 0x3fffffff#32) = .val 1 := by decide +kernel
      kernel_exact s⟩

/-! ## Report -/

#print axioms trip_f16_f64
#print axioms trip_f32_f64
#print axioms narrow_f32_f16
#print axioms narrow_f32_bf16
#print axioms tie_f16
#print axioms tie_f16_up
#print axioms above_f16
#print axioms below_f16
#print axioms odd_tie_f16
#print axioms tie_bf16
#print axioms tie_bf16_up
#print axioms above_bf16
#print axioms below_bf16
#print axioms f16_point_for_bf16
#print axioms round_twice_f16
#print axioms round_once_f16
#print axioms narrow_then_integer
#print axioms FPRound.resize_trip
#print axioms FPRound.trip_16_32
#print axioms trip_pairs
#print axioms trip_region
#print axioms fromInteger_eq
#print axioms truncate_eq
#print axioms saturate
#print axioms exact_integer
#print axioms trip_bounded
#print axioms trip_width
#print axioms trip_masked
#print axioms bfloat_exact
#print axioms trip_bfloat_bounded
#print axioms trip_bfloat_width
#print axioms trip_bfloat_masked
#print axioms toInt_small
#print axioms fromInteger_normal
#print axioms bfloatFrom_eq
#print axioms bfloatTo_eq

open Lean in
def shown (A : List FPInst) : Json := if h : A.all FPInst.direct = true then (function A h).json else Json.null

open Lean in
#eval IO.println (Json.mkObj (cases.map fun (n, a, b) => (n, toJson [shown a, shown b]))).compress

end RegionConvertTest.Functions

namespace RegionConvertTest
open GMIR FPConvert FloatingFold

/-! ## The limits are exact -/

/-- 29C07.unbounded: 2^24 + 1 does not come back through binary32, and 2^24 does. -/
theorem single_limit : truncateFP (w := 32) false (.val (fromInteger 32 ((16777217#32).toNat : Int))) = .val 16777216#32 ∧
    truncateFP (w := 32) false (.val (fromInteger 32 ((16777216#32).toNat : Int))) = .val 16777216#32 := by
  decide +kernel

/-- 257 does not come back through bf16. -/
theorem bfloat_limit : intValue false 16 .bfloat 257 = 0x4380 ∧ intValue false 16 .bfloat 256 = 0x4380 := by decide +kernel

/-- 29C06.ties: one rounding of 2^24 + 2^16 + 1 to bf16, and two roundings through binary32. -/
theorem two_roundings : intValue true 32 .bfloat 0x1010001 = 0x4b81 ∧
    BFloat.round (fromInteger 32 (0x1010001 : Int)) = 0x4b80#16 := by decide +kernel

/-- 29C03: 1 + 2^-11 + 2^-25 to `f16`, and 1 + 2^-8 + 2^-29 and 1 + 2^-8 + 2^-25 to `bf16`: directly, and through `f32`. -/
theorem two_narrowings :
    castValue .double .half 0x3ff0020008000000 = 0x3c01 ∧
    castValue .single .half (castValue .double .single 0x3ff0020008000000) = 0x3c00 ∧
    castValue .double .bfloat 0x3ff0100000800000 = 0x3f81 ∧
    castValue .single .bfloat (castValue .double .single 0x3ff0100000800000) = 0x3f80 ∧
    castValue .double .bfloat 0x3ff0100008000000 = 0x3f81 ∧
    castValue .single .bfloat (castValue .double .single 0x3ff0100008000000) = 0x3f80 := by decide +kernel

/-- 29C05: no refinement from the saturating conversion to the ordinary one. The operand is a NaN. -/
theorem no_converse : ¬ Refines (Value.val (saturatingInteger 8 true 0x7fc00000#32))
    (truncateFP (w := 8) true (.val 0x7fc00000#32)) := by
  have p : truncateFP (w := 8) true (.val 0x7fc00000#32) = .poison := by decide +kernel
  rw [p]
  exact id

/-- The theorems of the library that carry an item. The name of the item is first. -/
def library : List (String × Lean.Name) := [
  ("29C01", ``Trip.halfDouble), ("29C01", ``Trip.bfloatDouble), ("29C01", ``Trip.singleDouble),
  ("29C04", ``truncate_eq), ("29C05", ``saturate), ("29C05", ``integer_saturating),
  -- One rounding of the exact integer. `bfloatFrom_eq` and `bfloatTo_eq` are about the sequences of `bfloat_steps`.
  ("29C06", ``fromInteger_eq), ("29C06", ``exact_integer), ("29C06", ``FPFormat.round_nearest), ("29C06", ``FPFormat.round_even),
  ("29C06", ``bfloatFrom_eq), ("29C06", ``bfloatTo_eq),
  ("29C07", ``trip_bounded), ("29C07", ``trip_width), ("29C07", ``trip_masked),
  ("29C07", ``trip_bfloat_bounded), ("29C07", ``trip_bfloat_width), ("29C07", ``trip_bfloat_masked),
  -- A denormal mode has no effect on a conversion from or to an integer.
  ("environment", ``toInt_small), ("environment", ``fromInteger_normal),
  -- A conversion is monotone in poison, so it can be in a window of a composition.
  ("composition", ``Expr.eval_mono), ("composition", ``FPOp.exact_run), ("composition", ``FPOp.fixed_run)]

end RegionConvertTest

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.foldl (fun ns n c => if n.getPrefix == `RegionConvertTest && c matches .thmInfo _ then n :: ns else ns) []
  for name in names ++ RegionConvertTest.library.map (·.2) do
    let some (.thmInfo _) := env.find? name | throwError "{name} is no theorem"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "{name}: unexpected axiom {ax}"
  IO.println s!"{names.length} theorems here, {RegionConvertTest.library.length} in the library"
