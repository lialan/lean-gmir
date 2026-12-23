import GMIR.FPMemory
import Lean.Elab.Tactic.ElabTerm

/-!
Theorems for the memory cases of tests/float_memory_cases.py (29D06 to 29D08). Each one holds for each `FPEnv`, and for
one execution context: no other agent changes or sees the memory between two steps.
tests/test_float_memory.py compares the programs with the import of the MIR text, and reads the axiom lists.
-/


namespace RegionFloatMemoryTest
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

/-! ## Programs -/

def vgpr0 : Nat := 1048576
def vgpr0_vgpr1 : Nat := 1048577
/-- `$vgpr2_vgpr3` has the address of the source, and `$vgpr4_vgpr5` the address of the result. -/
def source : Nat := 1048705
def result : Nat := 1048833

def det (A : List Inst) : List FPMemoryInst := A.map fun i => .fp (.base (.det i))
def copy (w d r : Nat) : FPMemoryInst := .fp (.base (.det ⟨w, d, .input r⟩))
def zext (d r : Nat) : FPMemoryInst := .fp (.base (.det ⟨32, d, .resize false (.input r : Expr 16)⟩))
def cast (a b : FPFormat) (d r : Nat) : FPMemoryInst := .fp (.cast a b d r)
/-- An access in address space 1. The instruction `n` of the function is its origin. -/
def access (k : MemoryKind) (addr size align reg n : Nat) : FPMemoryInst :=
  .access { kind := k, place := .space 1, aw := 64, addr, size, align, w := 8 * size, reg, origin := n }
def load := access .load
def store := access .store

/-- A load of the format `a`, and an extension to the format `b` in the register `out`. -/
def widened (a b : FPFormat) (out align : Nat) : List FPMemoryInst :=
  [copy 64 0 source, load 0 (a.width / 8) align 1 1, copy a.width 2 1, cast a b 3 2, copy b.width out 3]
/-- A load of two bytes, and an extension from the format `a`. -/
def extended (a : FPFormat) : List FPMemoryInst := widened a .single vgpr0 2
def zeroExtended : List FPMemoryInst := [copy 64 0 source, load 0 2 2 3 1, zext 1 3, copy 32 vgpr0 1]
def fourBytes : List FPMemoryInst :=
  [copy 64 0 source, load 0 4 2 1 1, copy 32 2 1, copy 32 3 2] ++ det [⟨16, 4, .resize false (.input 3 : Expr 32)⟩] ++
    [cast .half .single 5 4, copy 32 vgpr0 5]
def nextAddress : List FPMemoryInst :=
  [copy 64 0 source] ++ det [⟨64, 1, .lit 2⟩, ⟨64, 2, .bin .add (.input 0) (.input 1)⟩] ++
    [load 2 2 2 3 3, copy 16 4 3, cast .half .single 5 4, copy 32 vgpr0 5]
def loadOnce : List FPMemoryInst :=
  [copy 64 0 source, load 0 2 2 1 1, copy 16 2 1, cast .half .single 3 2, copy 32 4 3] ++
    det [⟨32, 5, .bin .xor (.input 4) (.input 4)⟩] ++ [copy 32 vgpr0 3]
def loadTwice : List FPMemoryInst :=
  [copy 64 0 source, load 0 2 2 1 1, copy 16 2 1, cast .half .single 3 2, load 0 2 2 4 4, copy 16 5 4,
   cast .half .single 6 5, copy 32 vgpr0 6]

/-- A truncation of the register `out` from the format `b` to the format `a`, and a store. -/
def shortened (b a : FPFormat) (out align : Nat) : List FPMemoryInst :=
  [copy 64 0 result, copy b.width 1 out, cast b a 2 1, copy a.width 3 2, store 0 (a.width / 8) align 3 4, copy b.width out 1]
def narrowed : List FPMemoryInst := shortened .single .half vgpr0 2
def direct : List FPMemoryInst := shortened .double .half vgpr0_vgpr1 2
/-- Truncation in the place of rounding: the upper bits of the f32 value. For f16 the exponent has another bias. -/
def cutHalf : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0, copy 32 2 1] ++ det [⟨32, 3, .lit 13⟩, ⟨32, 4, .lshr (.input 2) (.input 3 : Expr 32)⟩,
    ⟨32, 5, .lit 0xfffe4000⟩, ⟨32, 6, .bin .add (.input 4) (.input 5)⟩, ⟨16, 7, .resize false (.input 6 : Expr 32)⟩] ++
    [store 0 2 2 7 8, copy 32 vgpr0 1]
def cutBfloat : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0, copy 32 2 1] ++ det [⟨32, 3, .lit 16⟩, ⟨32, 4, .lshr (.input 2) (.input 3 : Expr 32)⟩,
    ⟨16, 5, .resize false (.input 4 : Expr 32)⟩] ++ [store 0 2 2 5 6, copy 32 vgpr0 1]
def twice : List FPMemoryInst :=
  [copy 64 0 result, copy 64 1 vgpr0_vgpr1, cast .double .single 2 1, cast .single .half 3 2, copy 16 4 3,
   store 0 2 2 4 5, copy 64 vgpr0_vgpr1 1]
def wide : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0, cast .single .half 2 1, zext 3 2, store 0 4 2 3 4, copy 32 vgpr0 1]

def reloaded : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0, cast .single .half 2 1, copy 16 3 2, store 0 2 2 3 4, load 0 2 2 5 5, copy 16 6 5,
   zext 7 6, copy 32 vgpr0 7]
def oneChoice : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0, cast .single .half 2 1, copy 16 3 2, store 0 2 2 3 4, zext 5 2, copy 32 vgpr0 5]
def twoChoices : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0, cast .single .half 2 1, copy 16 3 2, store 0 2 2 3 4, cast .single .half 5 1,
   zext 6 5, copy 32 vgpr0 6]

def negated (d : Nat) : List FPMemoryInst := det [⟨32, d, .bin .xor (.input 1) (.lit 0x80000000)⟩]
def negBoth : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0] ++ negated 2 ++ [copy 32 3 2, store 0 4 4 3 4, copy 32 vgpr0 2]
/-- `fneg x` is the register 3 and `+0 - x` the register 4. `s` goes to the memory, and `r` to `$vgpr0`. -/
def negAndSub (s r : Nat) : List FPMemoryInst :=
  [copy 64 0 result, copy 32 1 vgpr0] ++ det [⟨32, 2, .lit 0⟩] ++ negated 3 ++
    [.fp (.arith .sub .single 4 2 1), copy 32 5 s, store 0 4 4 5 6, copy 32 vgpr0 r]

def out32 : List (Nat × Nat) := [(32, vgpr0)]
def out64 : List (Nat × Nat) := [(64, vgpr0_vgpr1)]

/-- The accesses of docs/phase29/forms.json. The import gives one program for the split form and for the fused form. -/
def forms : List (String × List (Nat × Nat) × List FPMemoryInst × List FPMemoryInst) :=
  ([("load_f32_f16", out32, widened .half .single vgpr0 2), ("load_f64_f32", out64, widened .single .double vgpr0_vgpr1 4),
    ("load_f64_f16", out64, widened .half .double vgpr0_vgpr1 2), ("load_f32_bf16", out32, widened .bfloat .single vgpr0 2),
    ("load_f64_bf16", out64, widened .bfloat .double vgpr0_vgpr1 2), ("store_f32_f16", out32, shortened .single .half vgpr0 2),
    ("store_f64_f32", out64, shortened .double .single vgpr0_vgpr1 4), ("store_f64_f16", out64, shortened .double .half vgpr0_vgpr1 2),
    ("store_f32_bf16", out32, shortened .single .bfloat vgpr0 2),
    ("store_f64_bf16", out64, shortened .double .bfloat vgpr0_vgpr1 2)] : List (String × List (Nat × Nat) × List FPMemoryInst)).flatMap
      fun (n, o, a) => [("fuse_" ++ n, o, a, a), ("split_" ++ n, o, a, a)]

/-- tests/test_float_memory.py compares this table with the import of `CHOICES`. -/
def cases : List (String × List (Nat × Nat) × List FPMemoryInst × List FPMemoryInst) :=
  forms ++
  [("load_raises_align", out32, extended .half, widened .half .single vgpr0 4),
   ("store_raises_align", out32, narrowed, shortened .single .half vgpr0 4),
   ("store_truncates_f16", out32, narrowed, cutHalf),
   ("store_truncates_bf16", out32, shortened .single .bfloat vgpr0 2, cutBfloat),
   ("load_zero_extends", out32, extended .half, zeroExtended), ("load_other_format", out32, extended .half, extended .bfloat),
   ("load_reads_more", out32, extended .half, fourBytes), ("load_other_address", out32, extended .half, nextAddress),
   ("load_twice", out32, loadOnce, loadTwice),
   ("store_rounds_twice", out64, direct, twice), ("store_writes_more", out32, narrowed, wide),
   ("joint_forward", out32, reloaded, oneChoice), ("joint_two_choices", out32, oneChoice, twoChoices),
   ("joint_one_choice", out32, twoChoices, oneChoice), ("joint_zero", out32, negBoth, negAndSub 3 4),
   ("joint_zero_memory", out32, negBoth, negAndSub 4 3)]

/-! ## The form of a claim -/

/-- No frame object. Each byte of each address space is observed. -/
def contract : MemoryContract := ⟨[]⟩

abbrev function (obs : List (Nat × Nat)) (A : List FPMemoryInst) (ok : A.all FPMemoryInst.ok = true := by decide +kernel) :
    FPMemoryProgram := oneMemoryBlock "fixture-end" obs A ok

def entry (regs : List (Nat × Nat × Nat)) (rows : List (Nat × Nat × Nat × Nat)) (cells : List (Nat × Nat × Nat)) :
    Regs × MemoryState := (entryRegs regs, entryMemory contract rows cells)

/-- The probe `p` has the bits `a` in each source execution, and other bits `b` in one target execution. -/
theorem refuted {obs : List (Nat × Nat)} {A B : List FPMemoryInst} {ka : A.all FPMemoryInst.ok = true}
    {kb : B.all FPMemoryInst.ok = true} (regs : List (Nat × Nat × Nat)) (rows : List (Nat × Nat × Nat × Nat))
    (cells : List (Nat × Nat × Nat)) (p : Probe) (a b : BitVec p.width) (seen : p.seen contract obs = true) (ne : a ≠ b)
    (new : ∀ env, (fpMemoryRun env B [] ⟨(entry regs rows cells).1, (entry regs rows cells).2⟩).map p.look = some (.val b))
    (old : ∀ env ns, (fpMemoryRun env A ns ⟨(entry regs rows cells).1, (entry regs rows cells).2⟩).map p.look = some (.val a)) :
    (function obs A ka).Refuted contract (function obs B kb) :=
  memory_refuted_of_entry (entry regs rows cells) (entryMemory_entry _ _ _) [] fun env ns => by
    obtain ⟨x, h, e⟩ := Option.map_eq_some_iff.1 (old env ns)
    refine ⟨x, h, fun y g => ⟨p, seen, ?_⟩⟩
    have f := new env
    rw [g] at f
    exact not_refines_val e (Option.some.inj f) ne

/-- The target has undefined behavior, and no source execution has. -/
theorem refuted_undefined {obs : List (Nat × Nat)} {A B : List FPMemoryInst} {ka : A.all FPMemoryInst.ok = true}
    {kb : B.all FPMemoryInst.ok = true} (regs : List (Nat × Nat × Nat)) (rows : List (Nat × Nat × Nat × Nat))
    (cells : List (Nat × Nat × Nat))
    (new : ∀ env, (fpMemoryRun env B [] ⟨(entry regs rows cells).1, (entry regs rows cells).2⟩).isSome = false)
    (old : ∀ env ns, (fpMemoryRun env A ns ⟨(entry regs rows cells).1, (entry regs rows cells).2⟩).isSome = true) :
    (function obs A ka).Refuted contract (function obs B kb) :=
  memory_refuted_of_entry (entry regs rows cells) (entryMemory_entry _ _ _) [] fun env ns => by
    obtain ⟨x, h⟩ := Option.isSome_iff_exists.1 (old env ns)
    refine ⟨x, h, fun y g => ?_⟩
    have f := new env
    rw [g] at f
    cases f

theorem one {to tn : Regs} {w r : Nat} (x : GMIR.Refines (to w r) (tn w r)) : ∀ o ∈ [(w, r)], GMIR.Refines (to o.1 o.2) (tn o.1 o.2) := by
  intro o h
  obtain rfl := List.mem_singleton.1 h
  exact x

/-- The end of a proof: the two executions have the results `r` and `r'`, and these compute to states that agree. -/
theorem finish {env : FPEnv} {A B : List FPMemoryInst} {ms ns : List Nat} {z : World} {r r' : Option World} {w q : Nat}
    (h : fpMemoryRun env A ms z = r) (g : fpMemoryRun env B ns z = r')
    (e : ∃ x y, r = some x ∧ r' = some y ∧ GMIR.Refines (x.regs w q) (y.regs w q) ∧ x.mem = y.mem) :
    fpMemoryRun env A ms z = none ∨ ∃ x y, fpMemoryRun env A ms z = some x ∧ fpMemoryRun env B ns z = some y ∧
      (∀ o ∈ [(w, q)], GMIR.Refines (x.regs o.1 o.2) (y.regs o.1 o.2)) ∧
      ∀ st i, GMIR.Refines (x.mem.bytes st i) (y.mem.bytes st i) := by
  obtain ⟨x, y, a, b, c, d⟩ := e
  exact .inr ⟨x, y, h.trans a, g.trans b, one c, fun _ _ => d ▸ GMIR.Refines.refl _⟩

/-! ## 29D06 -/

theorem fuse_load_f32_f16 : (function out32 (widened .half .single vgpr0 2)).Refines contract
    (function out32 (widened .half .single vgpr0 2)) := .refl _ _
theorem split_load_f32_f16 : (function out32 (widened .half .single vgpr0 2)).Refines contract
    (function out32 (widened .half .single vgpr0 2)) := .refl _ _
theorem fuse_load_f64_f32 : (function out64 (widened .single .double vgpr0_vgpr1 4)).Refines contract
    (function out64 (widened .single .double vgpr0_vgpr1 4)) := .refl _ _
theorem split_load_f64_f32 : (function out64 (widened .single .double vgpr0_vgpr1 4)).Refines contract
    (function out64 (widened .single .double vgpr0_vgpr1 4)) := .refl _ _
theorem fuse_load_f64_f16 : (function out64 (widened .half .double vgpr0_vgpr1 2)).Refines contract
    (function out64 (widened .half .double vgpr0_vgpr1 2)) := .refl _ _
theorem split_load_f64_f16 : (function out64 (widened .half .double vgpr0_vgpr1 2)).Refines contract
    (function out64 (widened .half .double vgpr0_vgpr1 2)) := .refl _ _
theorem fuse_load_f32_bf16 : (function out32 (widened .bfloat .single vgpr0 2)).Refines contract
    (function out32 (widened .bfloat .single vgpr0 2)) := .refl _ _
theorem split_load_f32_bf16 : (function out32 (widened .bfloat .single vgpr0 2)).Refines contract
    (function out32 (widened .bfloat .single vgpr0 2)) := .refl _ _
theorem fuse_load_f64_bf16 : (function out64 (widened .bfloat .double vgpr0_vgpr1 2)).Refines contract
    (function out64 (widened .bfloat .double vgpr0_vgpr1 2)) := .refl _ _
theorem split_load_f64_bf16 : (function out64 (widened .bfloat .double vgpr0_vgpr1 2)).Refines contract
    (function out64 (widened .bfloat .double vgpr0_vgpr1 2)) := .refl _ _

/-- The address 0x1002 is a multiple of 2, and not of 4. -/
theorem load_raises_align : (function out32 (extended .half)).Refuted contract (function out32 (widened .half .single vgpr0 4)) :=
  refuted_undefined [(64, source, 0x1002)] [(0, 0x1002, 2, 1)] [] (fun _ => by kernel_rfl)
    fun _ _ => by kernel_rfl

/-- The bytes are `0x3c00`, which is 1 in `f16`. -/
theorem load_zero_extends : (function out32 (extended .half)).Refuted contract (function out32 zeroExtended) :=
  refuted [(64, source, 0x1000)] [(0, 0x1000, 2, 1)] [(0, 0x1001, 0x3c)] (.reg 32 vgpr0) 0x3f800000 0x3c00 (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-- The same bytes are 2⁻⁷ in `bf16`. -/
theorem load_other_format : (function out32 (extended .half)).Refuted contract (function out32 (extended .bfloat)) :=
  refuted [(64, source, 0x1000)] [(0, 0x1000, 2, 1)] [(0, 0x1001, 0x3c)] (.reg 32 vgpr0) 0x3f800000 0x3c000000 (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-- Only two bytes are valid. -/
theorem load_reads_more : (function out32 (extended .half)).Refuted contract (function out32 fourBytes) :=
  refuted_undefined [(64, source, 0x1000)] [(0, 0x1000, 2, 1)] []
    (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

theorem load_other_address : (function out32 (extended .half)).Refuted contract (function out32 nextAddress) :=
  refuted [(64, source, 0x1000)] [(0, 0x1000, 4, 1)] [(0, 0x1001, 0x3c)] (.reg 32 vgpr0) 0x3f800000 0 (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-- The load of `n` bytes at the address `a`. -/
def loaded (m : MemoryState) (a : Nat) : Value 16 := m.load 0 a 2 false 16

def narrowLoad (reg origin : Nat) : MemoryEffect :=
  { kind := .load, place := .space 1, aw := 64, addr := 0, size := 2, align := 2, w := 16, reg, origin }

theorem narrow_reach (r k : Nat) (v : Value 64) (m : MemoryState) :
    (narrowLoad r k).reach v m = (narrowLoad 0 0).reach v m := by cases v <;> rfl

/-- The second load reads the same bytes. Its conversion has a choice of its own, and the source can make the same choice. -/
theorem load_twice : (function out32 loadOnce).Refines contract (function out32 loadTwice) :=
  memory_refines_of_entry fun env z ns => by
    let n := ns.tail.tail.tail.tail.tail.tail.headD 0
    refine ⟨[0, 0, 0, n], ?_⟩
    have first : ∀ (r k : Nat) (s : Regs), s 64 0 = z.regs 64 source → (narrowLoad r k).run ⟨s, z.mem⟩ =
        ((narrowLoad 0 0).reach (z.regs 64 source) z.mem).map fun a => ⟨s.set 16 r (loaded z.mem a), z.mem⟩ := by
      intro r k s e
      rw [MemoryEffect.run_space_load (n := 1) rfl rfl]
      have r : (narrowLoad r k).reach (s 64 0) z.mem = (narrowLoad 0 0).reach (z.regs 64 source) z.mem := by
        rw [e]; exact narrow_reach r k _ _
      exact congrArg (Option.map _) r
    cases c : (narrowLoad 0 0).reach (z.regs 64 source) z.mem with
    | none =>
      rw [c] at first
      have h := fpMemoryRun_access (env := env) (A := loadOnce.tail.tail) (ns := [0, 0, n])
        (first 1 1 (z.regs.set 64 0 (z.regs 64 source)) (Regs.set_same _ _ _ _))
      exact .inl (by kernel_exact h)
    | some a =>
      rw [c] at first
      let s := z.regs.set 64 0 (z.regs 64 source)
      have h := fpMemoryRun_access (env := env) (A := loadOnce.tail.tail) (ns := [0, 0, n]) (first 1 1 s (Regs.set_same _ _ _ _))
      have g := fpMemoryRun_access (env := env) (A := loadTwice.tail.tail) (ns := ns.tail) (first 1 1 s (Regs.set_same _ _ _ _))
      let s' := siteRegs 16 32 (castRun env .half .single) 3 2
        ((s.set 16 1 (loaded z.mem a)).set 16 2 (loaded z.mem a)) (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.single.coins)
      have k := fpMemoryRun_access (env := env) (A := loadTwice.tail.tail.tail.tail.tail) (ns := ns.tail.tail.tail.tail)
        (first 4 4 s' (by kernel_rfl))
      have g' := g.trans ((by kernel_rfl : _ = _).trans k)
      let v : Value 32 := siteValue 32 (castRun env .half .single) (n % 2 ^ FPFormat.single.coins) (loaded z.mem a)
      refine finish (w := 32) (q := vgpr0) ((by kernel_rfl : _ = _).trans h) ((by kernel_rfl : _ = _).trans g') ⟨_, _, rfl, rfl, ?_, ?_⟩
      · kernel_exact GMIR.Refines.refl v
      · kernel_exact Eq.refl z.mem

/-! ## 29D07 -/

theorem fuse_store_f32_f16 : (function out32 (shortened .single .half vgpr0 2)).Refines contract
    (function out32 (shortened .single .half vgpr0 2)) := .refl _ _
theorem split_store_f32_f16 : (function out32 (shortened .single .half vgpr0 2)).Refines contract
    (function out32 (shortened .single .half vgpr0 2)) := .refl _ _
theorem fuse_store_f64_f32 : (function out64 (shortened .double .single vgpr0_vgpr1 4)).Refines contract
    (function out64 (shortened .double .single vgpr0_vgpr1 4)) := .refl _ _
theorem split_store_f64_f32 : (function out64 (shortened .double .single vgpr0_vgpr1 4)).Refines contract
    (function out64 (shortened .double .single vgpr0_vgpr1 4)) := .refl _ _
theorem fuse_store_f64_f16 : (function out64 (shortened .double .half vgpr0_vgpr1 2)).Refines contract
    (function out64 (shortened .double .half vgpr0_vgpr1 2)) := .refl _ _
theorem split_store_f64_f16 : (function out64 (shortened .double .half vgpr0_vgpr1 2)).Refines contract
    (function out64 (shortened .double .half vgpr0_vgpr1 2)) := .refl _ _
theorem fuse_store_f32_bf16 : (function out32 (shortened .single .bfloat vgpr0 2)).Refines contract
    (function out32 (shortened .single .bfloat vgpr0 2)) := .refl _ _
theorem split_store_f32_bf16 : (function out32 (shortened .single .bfloat vgpr0 2)).Refines contract
    (function out32 (shortened .single .bfloat vgpr0 2)) := .refl _ _
theorem fuse_store_f64_bf16 : (function out64 (shortened .double .bfloat vgpr0_vgpr1 2)).Refines contract
    (function out64 (shortened .double .bfloat vgpr0_vgpr1 2)) := .refl _ _
theorem split_store_f64_bf16 : (function out64 (shortened .double .bfloat vgpr0_vgpr1 2)).Refines contract
    (function out64 (shortened .double .bfloat vgpr0_vgpr1 2)) := .refl _ _

theorem store_raises_align : (function out32 narrowed).Refuted contract (function out32 (shortened .single .half vgpr0 4)) :=
  refuted_undefined [(64, result, 0x2002), (32, vgpr0, 0x3f800000)] [(0, 0x2002, 2, 2)] []
    (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-- 1 + 1.5 · 2⁻¹⁰ is in the middle of two `f16` values, and the even one is `0x3c02`. Truncation gives `0x3c01`.
    The register is equal, and the first byte of the memory is not. -/
theorem store_truncates_f16 : (function out32 narrowed).Refuted contract (function out32 cutHalf) :=
  refuted [(64, result, 0x2000), (32, vgpr0, 0x3f803000)] [(0, 0x2000, 2, 2)] [] (.byte 0 0x2000) 2 1
    (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl)
    fun _ _ => by kernel_rfl

/-- The nearest `bf16` value of `0x3f80c000` is `0x3f81`. Truncation gives `0x3f80`. -/
theorem store_truncates_bf16 : (function out32 (shortened .single .bfloat vgpr0 2)).Refuted contract (function out32 cutBfloat) :=
  refuted [(64, result, 0x2000), (32, vgpr0, 0x3f80c000)] [(0, 0x2000, 2, 2)] [] (.byte 0 0x2000) 0x81 0x80
    (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl)
    fun _ _ => by kernel_rfl

/-- 1 + 2⁻¹¹ + 2⁻³⁰ is above the middle of two `f16` values. In `f32` it becomes the middle, and then the even one wins.
    The register is equal, and the first byte of the memory is not. -/
theorem store_rounds_twice : (function out64 direct).Refuted contract (function out64 twice) :=
  refuted [(64, result, 0x2000), (64, vgpr0_vgpr1, 0x3FF0020000400000)] [(0, 0x2000, 2, 2)] [] (.byte 0 0x2000) 1 0
    (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl)
    fun _ _ => by kernel_rfl

/-- Four bytes are writable, and the two bytes behind the value are `0xaa`. The target is defined and changes them. The
    register and the two bytes of the value are equal. -/
theorem store_writes_more : (function out32 narrowed).Refuted contract (function out32 wide) :=
  refuted [(64, result, 0x2000), (32, vgpr0, 0x3f800000)] [(0, 0x2000, 4, 2)] [(0, 0x2002, 0xaa), (0, 0x2003, 0xaa)]
    (.byte 0 0x2002) 0xaa 0 (by decide +kernel) (by decide +kernel)
    (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-- If only two bytes are writable, the wide store has undefined behavior. -/
theorem store_writes_outside : (function out32 narrowed).Refuted contract (function out32 wide) :=
  refuted_undefined [(64, result, 0x2000), (32, vgpr0, 0x3f800000)] [(0, 0x2000, 2, 2)] []
    (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-! ## 29D08: the registers and the memory of one execution -/

def halfStore : MemoryEffect :=
  { kind := .store, place := .space 1, aw := 64, addr := 0, size := 2, align := 2, w := 16, reg := 3, origin := 4 }

/-- The value that both functions store: one conversion of `$vgpr0` with the choice `n`. -/
def half (env : FPEnv) (z : World) (n : Nat) : Value 16 :=
  siteValue 16 (castRun env .single .half) (n % 2 ^ FPFormat.half.coins) (z.regs 32 vgpr0)

theorem halfStore_run {z : World} {s : Regs} {v : Value 16} (a : s 64 0 = z.regs 64 result) (b : s 16 3 = v) :
    halfStore.run ⟨s, z.mem⟩ =
      (halfStore.reach (z.regs 64 result) z.mem).map fun p => ⟨s, z.mem.store 0 p 2 false v⟩ := by
  rw [MemoryEffect.run_space_store (n := 1) rfl rfl]
  have r : halfStore.reach (s 64 0) z.mem = halfStore.reach (z.regs 64 result) z.mem := by rw [a]
  have f : (fun p => (⟨s, z.mem.store 0 p 2 false (s 16 3)⟩ : World)) = fun p => ⟨s, z.mem.store 0 p 2 false v⟩ := by rw [b]
  exact (congrArg (Option.map _) r).trans (congrArg (fun g => Option.map g _) f)

/-- A writable range is readable after the store. -/
theorem reach_after {v : Value 64} {m : MemoryState} {p : Nat} {u : Value 16} (h : halfStore.reach v m = some p) :
    (narrowLoad 5 5).reach v (m.store 0 p 2 false u) = some p := by
  cases v with
  | poison => cases h
  | val a =>
    unfold MemoryEffect.reach at h ⊢
    by_cases c : (a.toNat % 2 = 0 ∧ a.toNat + 2 ≤ 2 ^ 64) ∧ m.allows 2 1 a.toNat 2 = true
    · have d : (m.store 0 p 2 false u).allows 1 1 a.toNat 2 = true := by
        have q := c.2
        simp only [MemoryState.allows, List.all_eq_true, decide_eq_true_eq] at q ⊢
        exact fun i hi => Nat.le_trans (by decide) (q i hi)
      exact (ite_eq_left (c := (a.toNat % 2 = 0 ∧ a.toNat + 2 ≤ 2 ^ 64) ∧ (m.store 0 p 2 false u).allows 1 1 a.toNat 2 = true)
        ⟨c.1, d⟩).trans ((ite_eq_left c).symm.trans h)
    · exact absurd ((ite_eq_right c).symm.trans h) (by simp)

/-- The registers of both functions before the store. -/
def before (env : FPEnv) (z : World) (n : Nat) : Regs :=
  let s := (z.regs.set 64 0 (z.regs 64 result)).set 32 1 (z.regs 32 vgpr0)
  let s' := siteRegs 32 16 (castRun env .single .half) 2 1 s (n % 2 ^ FPFormat.half.coins)
  s'.set 16 3 (s' 16 2)

/-- The load after the store gives the stored value, so the memory does not make a new choice. -/
theorem joint_forward : (function out32 reloaded).Refines contract (function out32 oneChoice) :=
  memory_refines_of_entry fun env z ns => by
    let n := ns.tail.tail.headD 0
    refine ⟨[0, 0, n], ?_⟩
    have old := fpMemoryRun_access (env := env) (A := reloaded.tail.tail.tail.tail.tail) (ns := [])
      (halfStore_run (z := z) (s := before env z n) (v := half env z n) (by kernel_rfl) (by kernel_rfl))
    have new := fpMemoryRun_access (env := env) (A := oneChoice.tail.tail.tail.tail.tail) (ns := ns.tail.tail.tail.tail)
      (halfStore_run (z := z) (s := before env z n) (v := half env z n) (by kernel_rfl) (by kernel_rfl))
    cases c : halfStore.reach (z.regs 64 result) z.mem with
    | none =>
      rw [c] at old
      exact .inl (by kernel_exact old)
    | some p =>
      rw [c] at old new
      let m := z.mem.store 0 p 2 false (half env z n)
      have r : (narrowLoad 5 5).reach (before env z n 64 0) m = some p := by
        have e : before env z n 64 0 = z.regs 64 result := by kernel_rfl
        rw [e]
        exact reach_after c
      have l : (narrowLoad 5 5).run ⟨before env z n, m⟩ = some ⟨(before env z n).set 16 5 (half env z n), m⟩ := by
        rw [MemoryEffect.run_space_load (n := 1) rfl rfl]
        have x : m.load 0 p 2 false 16 = half env z n := MemoryState.load_store z.mem 0 p false _ (by decide) rfl
        exact (congrArg (Option.map _) r).trans (congrArg (fun v => some (⟨(before env z n).set 16 5 v, m⟩ : World)) x)
      have k := fpMemoryRun_access (env := env) (A := reloaded.tail.tail.tail.tail.tail.tail) (ns := []) l
      have old' := old.trans ((by kernel_rfl : _ = _).trans k)
      let v : Value 32 := resizeVal false (half env z n)
      refine finish (w := 32) (q := vgpr0) ((by kernel_rfl : _ = _).trans old') ((by kernel_rfl : _ = _).trans new) ⟨_, _, rfl, rfl, ?_, ?_⟩
      · kernel_exact GMIR.Refines.refl v
      · kernel_exact Eq.refl m

/-- The source makes the same choice two times. -/
theorem joint_one_choice : (function out32 twoChoices).Refines contract (function out32 oneChoice) :=
  memory_refines_of_entry fun env z ns => by
    let n := ns.tail.tail.headD 0
    refine ⟨[0, 0, n, 0, 0, n], ?_⟩
    have old := fpMemoryRun_access (env := env) (A := twoChoices.tail.tail.tail.tail.tail) (ns := [0, n])
      (halfStore_run (z := z) (s := before env z n) (v := half env z n) (by kernel_rfl) (by kernel_rfl))
    have new := fpMemoryRun_access (env := env) (A := oneChoice.tail.tail.tail.tail.tail) (ns := ns.tail.tail.tail.tail)
      (halfStore_run (z := z) (s := before env z n) (v := half env z n) (by kernel_rfl) (by kernel_rfl))
    cases c : halfStore.reach (z.regs 64 result) z.mem with
    | none =>
      rw [c] at old
      exact .inl (by kernel_exact old)
    | some p =>
      rw [c] at old new
      let m := z.mem.store 0 p 2 false (half env z n)
      let v : Value 32 := resizeVal false (half env z n)
      refine finish (w := 32) (q := vgpr0) ((by kernel_rfl : _ = _).trans old) ((by kernel_rfl : _ = _).trans new) ⟨_, _, rfl, rfl, ?_, ?_⟩
      · kernel_exact GMIR.Refines.refl v
      · kernel_exact Eq.refl m

theorem nan : FPFormat.single.isNaN 0x7f800001 = true := by decide

/-- No 16-bit value has the second byte `0x7e` and is `0xfe00`. -/
theorem no_value (t : BitVec 16) (a : GMIR.Refines (byteOf (.val t) 1) (.val 0x7e#8))
    (b : GMIR.Refines (resizeVal false (.val t : Value 16) : Value 32) (.val 0xfe00#32)) : False := by
  have e : t.setWidth 32 = 0xfe00#32 := b
  have n : t.toNat = 0xfe00 := by
    have h := congrArg BitVec.toNat e
    have lt := t.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
    omega
  obtain rfl : t = 0xfe00#16 := BitVec.eq_of_toNat_eq n
  exact absurd (show (_ : BitVec 8) = _ from a) (by decide)

/-- The target stores +NaN and returns -NaN. In the source the two are equal for each choice. -/
theorem joint_two_choices : (function out32 oneChoice).Refuted contract (function out32 twoChoices) :=
  memory_refuted_of_entry (entry [(64, result, 0x2000), (32, vgpr0, 0x7f800001)] [(0, 0x2000, 2, 2)] [])
    (entryMemory_entry contract [(0, 0x2000, 2, 2)] []) [0, 0, 0, 0, 0, 1] fun env ns => by
      let z := entry [(64, result, 0x2000), (32, vgpr0, 0x7f800001)] [(0, 0x2000, 2, 2)] []
      let t := BitVec.ofNat 16 (castRun env .single .half 0x7f800001 (ns.tail.tail.headD 0 % 2 ^ FPFormat.half.coins))
      let seen : World → Value 8 × Value 32 := fun x => ((Probe.byte 0 0x2001).look x, (Probe.reg 32 vgpr0).look x)
      have old : (fpMemoryRun env oneChoice ns ⟨z.1, z.2⟩).map seen =
          some (byteOf (.val t) 1, resizeVal false (.val t : Value 16)) := by kernel_rfl
      have c0 : castRun env .single .half 0x7f800001 0 = 0x7e00 := by rw [castRun, nan]; rfl
      have c1 : castRun env .single .half 0x7f800001 1 = 0xfe00 := by rw [castRun, nan]; rfl
      have new : (fpMemoryRun env twoChoices [0, 0, 0, 0, 0, 1] ⟨z.1, z.2⟩).map seen =
          some (byteOf (.val (BitVec.ofNat 16 (castRun env .single .half 0x7f800001 0))) 1,
            resizeVal false (.val (BitVec.ofNat 16 (castRun env .single .half 0x7f800001 1)) : Value 16)) := by kernel_rfl
      rw [c0, c1] at new
      obtain ⟨x, h, e⟩ := Option.map_eq_some_iff.1 old
      obtain ⟨y, g, e'⟩ := Option.map_eq_some_iff.1 new
      have a : (Probe.byte 0 0x2001).look x = _ := congrArg Prod.fst e
      have b : (Probe.reg 32 vgpr0).look x = _ := congrArg Prod.snd e
      have a' : (Probe.byte 0 0x2001).look y = _ := congrArg Prod.fst e'
      have b' : (Probe.reg 32 vgpr0).look y = _ := congrArg Prod.snd e'
      refine ⟨x, h, fun y' g' => ?_⟩
      obtain rfl : y = y' := Option.some.inj (g.symm.trans g')
      by_cases p : GMIR.Refines ((Probe.byte 0 0x2001).look x) ((Probe.byte 0 0x2001).look y)
      · refine ⟨.reg 32 vgpr0, by decide +kernel, fun q => ?_⟩
        rw [a, a'] at p
        rw [b, b'] at q
        exact no_value t p q
      · exact ⟨.byte 0 0x2001, by decide +kernel, p⟩

/-- `-(+0)` is `-0` and `+0 - +0` is `+0`. The memory is equal, and the register is not. -/
theorem joint_zero : (function out32 negBoth).Refuted contract (function out32 (negAndSub 3 4)) :=
  refuted [(64, result, 0x2000), (32, vgpr0, 0)] [(0, 0x2000, 4, 2)] [] (.reg 32 vgpr0) 0x80000000 0 (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-- The register is equal, and the last byte of the memory is not. -/
theorem joint_zero_memory : (function out32 negBoth).Refuted contract (function out32 (negAndSub 4 3)) :=
  refuted [(64, result, 0x2000), (32, vgpr0, 0)] [(0, 0x2000, 4, 2)] [] (.byte 0 0x2003) 0x80 0 (by decide +kernel) (by decide +kernel) (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl

/-! ## Report -/

#print axioms GMIR.fpextLoad_run
#print axioms GMIR.fptruncStore_run
#print axioms fuse_load_f32_f16
#print axioms split_load_f32_f16
#print axioms fuse_load_f64_f32
#print axioms split_load_f64_f32
#print axioms fuse_load_f64_f16
#print axioms split_load_f64_f16
#print axioms fuse_load_f32_bf16
#print axioms split_load_f32_bf16
#print axioms fuse_load_f64_bf16
#print axioms split_load_f64_bf16
#print axioms load_raises_align
#print axioms load_zero_extends
#print axioms load_other_format
#print axioms load_reads_more
#print axioms load_other_address
#print axioms load_twice
#print axioms fuse_store_f32_f16
#print axioms split_store_f32_f16
#print axioms fuse_store_f64_f32
#print axioms split_store_f64_f32
#print axioms fuse_store_f64_f16
#print axioms split_store_f64_f16
#print axioms fuse_store_f32_bf16
#print axioms split_store_f32_bf16
#print axioms fuse_store_f64_bf16
#print axioms split_store_f64_bf16
#print axioms store_raises_align
#print axioms store_truncates_f16
#print axioms store_truncates_bf16
#print axioms store_writes_outside
#print axioms store_rounds_twice
#print axioms store_writes_more
#print axioms joint_forward
#print axioms joint_two_choices
#print axioms joint_one_choice
#print axioms joint_zero
#print axioms joint_zero_memory

open Lean in
def shown (obs : List (Nat × Nat)) (A : List FPMemoryInst) : Json :=
  if h : A.all FPMemoryInst.ok = true then (function obs A h).json else Json.null

open Lean in
#eval IO.println (Json.mkObj (cases.map fun (n, o, a, b) => (n, toJson [shown o a, shown o b]))).compress

end RegionFloatMemoryTest
