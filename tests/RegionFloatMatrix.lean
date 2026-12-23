import GMIR.FPBlock
import GMIR.FPLane
import Lean.Elab.Tactic.ElabTerm

/-!
Theorems for the matrix of 29D01 in tests/float_matrix_cases.py: addition, multiplication and conversion, for f16 and f32
with 2, 3 and 4 lanes. Each one holds for each `FPEnv`. tests/test_float_matrix.py compares the programs with the import of
the MIR text, and reads the axiom lists. Comparison with selection has no choice, so `gmir diff` decides it.
-/

namespace RegionFloatMatrixTest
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

/-! ## Registers: the lanes of the operand at `$vgpr0`, and of the result of a conversion at `$vgpr8` -/

def h2 : List Nat := [189324206541590660110646306885678685, 189324206541590660182703900923606621]
/-- Three f16 values: `$vgpr0_vgpr1_vgpr2` as `<3 x i32>`, which are also the registers of `<3 x f32>`. -/
def w3 : List Nat := [14999809003761298471112393267523959265021082968183265601866904157,
  14999809003761298471112393267523959265021082968255323195904832093,
  14999809003761298471112393267523959265021082968327380789942760029]
def h4 : List Nat := [53290026627057679573029223503161825893653513582173, 53290026627057679573029223503161897951247551510109,
  53290026627057679573029223503161970008841589438045, 53290026627057679573029223503162042066435627365981]
def s2 : List Nat := [53290026627057679573029223503161825891454490456669, 53290026627057679573029223503161897949048528384605]
def s4 : List Nat := [4222070889997999664262186914565716963472293785598756122025192830132519252996701,
  4222070889997999664262186914565716963472293785598756122025192902190113290924637,
  4222070889997999664262186914565716963472293785598756122025192974247707328852573,
  4222070889997999664262186914565716963472293785598756122025193046305301366780509]
def h2' : List Nat := [189324206541628439042509264047388253, 189324206541628439114566858085316189]
def w3' : List Nat := [3839951104963658656375205623637571680726478690958634878446777610845,
  3839951104963658656375205623637571680726478690958706936040815538781,
  3839951104963658656375205623637571680726478690958778993634853466717]
def h4' : List Nat := [53290026627068313396995502867923988213092918048349, 53290026627068313396995502867924060270686955976285,
  53290026627068313396995502867924132328280993904221, 53290026627068313396995502867924204385875031832157]
def s2' : List Nat := [53290026627068313396995502867923988210893894922845, 53290026627068313396995502867924060268487932850781]
def s4' : List Nat := [276697637846964119967861006339437734195852132470436390384834532017828708028362469981,
  276697637846964119967861006339437734195852132470436390384834532017900765622400397917,
  276697637846964119967861006339437734195852132470436390384834532017972823216438325853,
  276697637846964119967861006339437734195852132470436390384834532018044880810476253789]

/-! ## Programs -/

/-- Copies between registers of width `w`. -/
def copies (w : Nat) (dst src : List Nat) : List FPInst := List.zipWith (fun d s => .base (.det ⟨w, d, .input s⟩)) dst src
def lits (w : Nat) (dst cs : List Nat) : List FPInst := List.zipWith (fun d c => .base (.det ⟨w, d, .lit (BitVec.ofNat w c)⟩)) dst cs
def low (dst src : List Nat) : List FPInst :=
  List.zipWith (fun d s => .base (.det ⟨16, d, .resize false (.input s : Expr 32)⟩)) dst src
def wide (dst src : List Nat) : List FPInst :=
  List.zipWith (fun d s => .base (.det ⟨32, d, .resize false (.input s : Expr 16)⟩)) dst src
/-- `n` registers from `k`. -/
def up (k n : Nat) : List Nat := List.range' k n
def ops (op : FPArithOp) (f : FPFormat) (d a b n : Nat) : List FPInst := (List.range n).map fun k => .arith op f (d + k) (a + k) (b + k)
def casts (a b : FPFormat) (d x n : Nat) : List FPInst := (List.range n).map fun k => .cast a b (d + k) (x + k)

/-- The operand and the result have the same registers `rs`. -/
def same (w : Nat) (rs : List Nat) : List FPInst := copies w (up 0 rs.length) rs ++ copies w rs (up 0 rs.length)
/-- `op %0, c` with the constant `cs[k]` in the lane `k`. -/
def constant (op : FPArithOp) (f : FPFormat) (rs cs : List Nat) : List FPInst :=
  let n := rs.length
  copies f.width (up 0 n) rs ++ lits f.width (up n n) cs ++ copies f.width (up (2 * n) n) (up n n) ++
    ops op f (3 * n) 0 (2 * n) n ++ copies f.width rs (up (3 * n) n)

/-- Three registers of 32 bits, and their low halves as f16 in the registers 6 to 8. -/
def enter3 : List FPInst := copies 32 (up 0 3) w3 ++ low (up 3 3) (up 0 3) ++ copies 16 (up 6 3) (up 3 3)
def same3 : List FPInst := enter3 ++ copies 16 (up 9 3) (up 6 3) ++ wide (up 12 3) (up 9 3) ++ copies 32 w3 (up 12 3)
def constant3 (op : FPArithOp) (cs : List Nat) : List FPInst :=
  enter3 ++ lits 16 (up 9 3) cs ++ copies 16 (up 12 3) (up 9 3) ++ ops op .half 15 6 12 3 ++ copies 16 (up 18 3) (up 15 3) ++
    wide (up 21 3) (up 18 3) ++ copies 32 w3 (up 21 3)

/-- The lanes `xs` go to the registers `out`. -/
def leave (w : Nat) (out xs : List Nat) : List FPInst := copies w out xs
/-- Three f16 lanes go to three registers of 32 bits. The registers from `e` are free. -/
def leave3 (e : Nat) (out xs : List Nat) : List FPInst :=
  copies 16 (up e 3) xs ++ wide (up (e + 3) 3) (up e 3) ++ copies 32 out (up (e + 3) 3)

/-- One conversion of the vector in the registers from `x`. The result has the registers from `d`. -/
def vector (a b : FPFormat) (n x d : Nat) : List FPInst := casts a b d x n
/-- The lane `k` of the result is the conversion of the lane `ks[k]`. The result has the registers from `d + 3 * n`. -/
def byLanes (a b : FPFormat) (x d : Nat) (ks : List Nat) : List FPInst :=
  let n := ks.length
  (List.zipWith (fun i k => [.base (.det ⟨32, d + 3 * i, .lit (BitVec.ofNat 32 k)⟩),
    .base (.det ⟨a.width, d + 3 * i + 1, .input (x + k)⟩), .cast a b (d + 3 * i + 2) (d + 3 * i + 1)]) (List.range n) ks).flatten ++
    copies b.width (up (d + 3 * n) n) ((List.range n).map fun i => d + 3 * i + 2)
def enter (w : Nat) (rs : List Nat) : List FPInst := copies w (up 0 rs.length) rs

def vectorH2 := enter 32 s2 ++ vector .single .half 2 0 2 ++ leave 16 h2' (up 2 2)
def lanesH2 (ks : List Nat) := enter 32 s2 ++ byLanes .single .half 0 2 ks ++ leave 16 h2' (up 8 2)
def vectorH3 := enter 32 w3 ++ vector .single .half 3 0 3 ++ leave3 6 w3' (up 3 3)
def lanesH3 (ks : List Nat) := enter 32 w3 ++ byLanes .single .half 0 3 ks ++ leave3 15 w3' (up 12 3)
def vectorH4 := enter 32 s4 ++ vector .single .half 4 0 4 ++ leave 16 h4' (up 4 4)
def lanesH4 (ks : List Nat) := enter 32 s4 ++ byLanes .single .half 0 4 ks ++ leave 16 h4' (up 16 4)
def vectorS2 := enter 16 h2 ++ vector .half .single 2 0 2 ++ leave 32 s2' (up 2 2)
def lanesS2 (ks : List Nat) := enter 16 h2 ++ byLanes .half .single 0 2 ks ++ leave 32 s2' (up 8 2)
def vectorS3 := enter3 ++ vector .half .single 3 6 9 ++ leave 32 w3' (up 9 3)
def lanesS3 (ks : List Nat) := enter3 ++ byLanes .half .single 6 9 ks ++ leave 32 w3' (up 18 3)
def vectorS4 := enter 16 h4 ++ vector .half .single 4 0 4 ++ leave 32 s4' (up 4 4)
def lanesS4 (ks : List Nat) := enter 16 h4 ++ byLanes .half .single 0 4 ks ++ leave 32 s4' (up 16 4)

abbrev obs (w : Nat) (rs : List Nat) : List (Nat × Nat) := rs.map fun r => (w, r)
abbrev function (o : List (Nat × Nat)) (A : List FPInst) (direct : A.all FPInst.direct = true := by fp_direct) : FPProgram :=
  oneBlock "fixture-end" o A direct

/-- tests/test_float_matrix.py compares this table with the import of `CHOICES`. -/
def cases : List (String × List (Nat × Nat) × List FPInst × List FPInst) :=
  [("add_f16_2_p", obs 16 h2, (constant .add .half h2 [0x8000, 0x8000]), (same 16 h2)),
   ("add_f16_2_r", obs 16 h2, (constant .add .half h2 [0x8000, 0]), (same 16 h2)),
   ("mul_f16_2_p", obs 16 h2, (constant .mul .half h2 [0x3c00, 0x3c00]), (same 16 h2)),
   ("mul_f16_2_r", obs 16 h2, (constant .mul .half h2 [0x3c00, 0x4000]), (same 16 h2)),
   ("convert_f16_2_p", obs 16 h2', vectorH2, (lanesH2 [0, 1])),
   ("convert_f16_2_r", obs 16 h2', vectorH2, (lanesH2 [0, 0])),
   ("add_f16_3_p", obs 32 w3, (constant3 .add [0x8000, 0x8000, 0x8000]), same3),
   ("add_f16_3_r", obs 32 w3, (constant3 .add [0x8000, 0x8000, 0]), same3),
   ("mul_f16_3_p", obs 32 w3, (constant3 .mul [0x3c00, 0x3c00, 0x3c00]), same3),
   ("mul_f16_3_r", obs 32 w3, (constant3 .mul [0x3c00, 0x3c00, 0x4000]), same3),
   ("convert_f16_3_p", obs 32 w3', vectorH3, (lanesH3 [0, 1, 2])),
   ("convert_f16_3_r", obs 32 w3', vectorH3, (lanesH3 [0, 1, 0])),
   ("add_f16_4_p", obs 16 h4, (constant .add .half h4 [0x8000, 0x8000, 0x8000, 0x8000]), (same 16 h4)),
   ("add_f16_4_r", obs 16 h4, (constant .add .half h4 [0x8000, 0x8000, 0x8000, 0]), (same 16 h4)),
   ("mul_f16_4_p", obs 16 h4, (constant .mul .half h4 [0x3c00, 0x3c00, 0x3c00, 0x3c00]), (same 16 h4)),
   ("mul_f16_4_r", obs 16 h4, (constant .mul .half h4 [0x3c00, 0x3c00, 0x3c00, 0x4000]), (same 16 h4)),
   ("convert_f16_4_p", obs 16 h4', vectorH4, (lanesH4 [0, 1, 2, 3])),
   ("convert_f16_4_r", obs 16 h4', vectorH4, (lanesH4 [0, 1, 2, 0])),
   ("add_f32_2_p", obs 32 s2, (constant .add .single s2 [0x80000000, 0x80000000]), (same 32 s2)),
   ("add_f32_2_r", obs 32 s2, (constant .add .single s2 [0x80000000, 0]), (same 32 s2)),
   ("mul_f32_2_p", obs 32 s2, (constant .mul .single s2 [0x3f800000, 0x3f800000]), (same 32 s2)),
   ("mul_f32_2_r", obs 32 s2, (constant .mul .single s2 [0x3f800000, 0x40000000]), (same 32 s2)),
   ("convert_f32_2_p", obs 32 s2', vectorS2, (lanesS2 [0, 1])),
   ("convert_f32_2_r", obs 32 s2', vectorS2, (lanesS2 [0, 0])),
   ("add_f32_3_p", obs 32 w3, (constant .add .single w3 [0x80000000, 0x80000000, 0x80000000]), (same 32 w3)),
   ("add_f32_3_r", obs 32 w3, (constant .add .single w3 [0x80000000, 0x80000000, 0]), (same 32 w3)),
   ("mul_f32_3_p", obs 32 w3, (constant .mul .single w3 [0x3f800000, 0x3f800000, 0x3f800000]), (same 32 w3)),
   ("mul_f32_3_r", obs 32 w3, (constant .mul .single w3 [0x3f800000, 0x3f800000, 0x40000000]), (same 32 w3)),
   ("convert_f32_3_p", obs 32 w3', vectorS3, (lanesS3 [0, 1, 2])),
   ("convert_f32_3_r", obs 32 w3', vectorS3, (lanesS3 [0, 1, 0])),
   ("add_f32_4_p", obs 32 s4, (constant .add .single s4 [0x80000000, 0x80000000, 0x80000000, 0x80000000]), (same 32 s4)),
   ("add_f32_4_r", obs 32 s4, (constant .add .single s4 [0x80000000, 0x80000000, 0x80000000, 0]), (same 32 s4)),
   ("mul_f32_4_p", obs 32 s4, (constant .mul .single s4 [0x3f800000, 0x3f800000, 0x3f800000, 0x3f800000]), (same 32 s4)),
   ("mul_f32_4_r", obs 32 s4, (constant .mul .single s4 [0x3f800000, 0x3f800000, 0x3f800000, 0x40000000]), (same 32 s4)),
   ("convert_f32_4_p", obs 32 s4', vectorS4, (lanesS4 [0, 1, 2, 3])),
   ("convert_f32_4_r", obs 32 s4', vectorS4, (lanesS4 [0, 1, 2, 0]))]

/-! ## The form of a claim -/

theorem nil {P : Nat × Nat → Prop} : ∀ o ∈ ([] : List (Nat × Nat)), P o := fun _ h => by cases h
theorem cons {P : Nat × Nat → Prop} {a : Nat × Nat} {l : List (Nat × Nat)} (h : P a) (t : ∀ o ∈ l, P o) : ∀ o ∈ a :: l, P o :=
  List.forall_mem_cons.2 ⟨h, t⟩

open Lean in
/-- `GMIR.Refines.refl`. The kernel tests that the two sides are equal. -/
elab "kernel_same" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  let type := (← instantiateMVars (← g.getType)).headBeta
  unless type.isAppOfArity ``GMIR.Refines 3 do throwError "not a refinement"
  g.assign (mkApp2 (.const ``GMIR.Refines.refl []) (type.getArg! 0) (type.getArg! 1))
  return []

/-- The lane `o` has the bits `a` in each source execution, and other bits `b` in one target execution. -/
theorem refuted {obs : List (Nat × Nat)} {A B : List FPInst} {da : A.all FPInst.direct = true}
    {db : B.all FPInst.direct = true} (z : Regs) (o : Nat × Nat) (mem : o ∈ obs) (a b : BitVec o.1)
    (ne : a ≠ b)
    (new : ∀ env, ∃ tn, fpRun env B [] z = some tn ∧ tn o.1 o.2 = .val b)
    (old : ∀ env ns, ∃ to, fpRun env A ns z = some to ∧ to o.1 o.2 = .val a) :
    (function obs A da).Refuted (function obs B db) :=
  refuted_of_run z [] fun env => by
    obtain ⟨tn, run, e⟩ := new env
    refine ⟨tn, run, fun ns => ?_⟩
    obtain ⟨to, run', e'⟩ := old env ns
    exact ⟨to, run', fun all => not_refines_val e' e ne (all o mem)⟩

/-- The choice at the instruction `k`. -/
def nth : List Nat → Nat → Nat
  | ns, 0 => ns.headD 0
  | ns, k + 1 => nth ns.tail k

/-- `op x, c` can return each `x`, in one lane. -/
def Keeps (op : FPArithOp) (f : FPFormat) (c : Nat) : Prop := ∀ (env : FPEnv) (v : Value f.width), ∃ n,
  GMIR.Refines (siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) v (.val (BitVec.ofNat f.width c))) v

theorem resized {v w : Nat} {a b : Value v} (h : GMIR.Refines a b) : GMIR.Refines (resizeVal false a : Value w) (resizeVal false b) := by
  rcases refines_iff.1 h with p | p
  · rw [p]; exact True.intro
  · rw [p]; exact .refl _

/-! ## Addition and multiplication

`-0` is the neutral element of the addition, and 1 the one of the multiplication. One theorem for each shape. -/

theorem add_half : Keeps .add .half 0x8000 := keep_lane (by decide) (by decide) (by decide +kernel)
  fun _ lt n => FPFormat.arith_add_zero (f := .half) (by decide) lt n
theorem add_single : Keeps .add .single 0x80000000 := keep_lane (by decide) (by decide) (by decide +kernel)
  fun _ lt n => FPFormat.arith_add_zero (f := .single) (by decide) lt n
theorem mul_half : Keeps .mul .half 0x3c00 := keep_lane (by decide) (by decide) (by decide +kernel)
  fun _ lt n => FPFormat.arith_mul_one (f := .half) (by decide) lt n
theorem mul_single : Keeps .mul .single 0x3f800000 := keep_lane (by decide) (by decide) (by decide +kernel)
  fun _ lt n => FPFormat.arith_mul_one (f := .single) (by decide) lt n

theorem keep_f16_2 {op : FPArithOp} {c : Nat} (h : Keeps op .half c) :
    (function (obs 16 h2) (constant op .half h2 [c, c])).Refines (function (obs 16 h2) (same 16 h2)) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n0, a0⟩ := h env (s 16 (h2.getD 0 0))
    obtain ⟨n1, a1⟩ := h env (s 16 (h2.getD 1 0))
    refine ⟨[0, 0, 0, 0, 0, 0, n0, n1], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ nil)⟩⟩
    · kernel_exact a0
    · kernel_exact a1

theorem keep_f16_3 {op : FPArithOp} {c : Nat} (h : Keeps op .half c) :
    (function (obs 32 w3) (constant3 op [c, c, c])).Refines (function (obs 32 w3) (same3)) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n0, a0⟩ := h env (resizeVal false (s 32 (w3.getD 0 0)))
    obtain ⟨n1, a1⟩ := h env (resizeVal false (s 32 (w3.getD 1 0)))
    obtain ⟨n2, a2⟩ := h env (resizeVal false (s 32 (w3.getD 2 0)))
    refine ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, n0, n1, n2], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ nil))⟩⟩
    · kernel_exact resized (w := 32) a0
    · kernel_exact resized (w := 32) a1
    · kernel_exact resized (w := 32) a2

theorem keep_f16_4 {op : FPArithOp} {c : Nat} (h : Keeps op .half c) :
    (function (obs 16 h4) (constant op .half h4 [c, c, c, c])).Refines (function (obs 16 h4) (same 16 h4)) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n0, a0⟩ := h env (s 16 (h4.getD 0 0))
    obtain ⟨n1, a1⟩ := h env (s 16 (h4.getD 1 0))
    obtain ⟨n2, a2⟩ := h env (s 16 (h4.getD 2 0))
    obtain ⟨n3, a3⟩ := h env (s 16 (h4.getD 3 0))
    refine ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, n0, n1, n2, n3], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ (cons ?_ nil)))⟩⟩
    · kernel_exact a0
    · kernel_exact a1
    · kernel_exact a2
    · kernel_exact a3

theorem keep_f32_2 {op : FPArithOp} {c : Nat} (h : Keeps op .single c) :
    (function (obs 32 s2) (constant op .single s2 [c, c])).Refines (function (obs 32 s2) (same 32 s2)) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n0, a0⟩ := h env (s 32 (s2.getD 0 0))
    obtain ⟨n1, a1⟩ := h env (s 32 (s2.getD 1 0))
    refine ⟨[0, 0, 0, 0, 0, 0, n0, n1], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ nil)⟩⟩
    · kernel_exact a0
    · kernel_exact a1

theorem keep_f32_3 {op : FPArithOp} {c : Nat} (h : Keeps op .single c) :
    (function (obs 32 w3) (constant op .single w3 [c, c, c])).Refines (function (obs 32 w3) (same 32 w3)) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n0, a0⟩ := h env (s 32 (w3.getD 0 0))
    obtain ⟨n1, a1⟩ := h env (s 32 (w3.getD 1 0))
    obtain ⟨n2, a2⟩ := h env (s 32 (w3.getD 2 0))
    refine ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, n0, n1, n2], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ nil))⟩⟩
    · kernel_exact a0
    · kernel_exact a1
    · kernel_exact a2

theorem keep_f32_4 {op : FPArithOp} {c : Nat} (h : Keeps op .single c) :
    (function (obs 32 s4) (constant op .single s4 [c, c, c, c])).Refines (function (obs 32 s4) (same 32 s4)) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n0, a0⟩ := h env (s 32 (s4.getD 0 0))
    obtain ⟨n1, a1⟩ := h env (s 32 (s4.getD 1 0))
    obtain ⟨n2, a2⟩ := h env (s 32 (s4.getD 2 0))
    obtain ⟨n3, a3⟩ := h env (s 32 (s4.getD 3 0))
    refine ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, n0, n1, n2, n3], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ (cons ?_ nil)))⟩⟩
    · kernel_exact a0
    · kernel_exact a1
    · kernel_exact a2
    · kernel_exact a3

/-! The last constant is +0 or 2, so only the last lane is wrong. -/

theorem add_f16_2_p : (function (obs 16 h2) (constant .add .half h2 [0x8000, 0x8000])).Refines
    (function (obs 16 h2) (same 16 h2)) := keep_f16_2 add_half
theorem add_f16_2_r : (function (obs 16 h2) (constant .add .half h2 [0x8000, 0])).Refuted
    (function (obs 16 h2) (same 16 h2)) :=
  refuted (entryRegs (h2.map fun r => (16, r, 0x8000))) (16, h2.getD 1 0)
    (.tail _ (.head _)) 0x0 0x8000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem add_f16_3_p : (function (obs 32 w3) (constant3 .add [0x8000, 0x8000, 0x8000])).Refines
    (function (obs 32 w3) same3) := keep_f16_3 add_half
theorem add_f16_3_r : (function (obs 32 w3) (constant3 .add [0x8000, 0x8000, 0])).Refuted
    (function (obs 32 w3) same3) :=
  refuted (entryRegs (w3.map fun r => (32, r, 0x8000))) (32, w3.getD 2 0)
    (.tail _ (.tail _ (.head _))) 0x0 0x8000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem add_f16_4_p : (function (obs 16 h4) (constant .add .half h4 [0x8000, 0x8000, 0x8000, 0x8000])).Refines
    (function (obs 16 h4) (same 16 h4)) := keep_f16_4 add_half
theorem add_f16_4_r : (function (obs 16 h4) (constant .add .half h4 [0x8000, 0x8000, 0x8000, 0])).Refuted
    (function (obs 16 h4) (same 16 h4)) :=
  refuted (entryRegs (h4.map fun r => (16, r, 0x8000))) (16, h4.getD 3 0)
    (.tail _ (.tail _ (.tail _ (.head _)))) 0x0 0x8000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem add_f32_2_p : (function (obs 32 s2) (constant .add .single s2 [0x80000000, 0x80000000])).Refines
    (function (obs 32 s2) (same 32 s2)) := keep_f32_2 add_single
theorem add_f32_2_r : (function (obs 32 s2) (constant .add .single s2 [0x80000000, 0])).Refuted
    (function (obs 32 s2) (same 32 s2)) :=
  refuted (entryRegs (s2.map fun r => (32, r, 0x80000000))) (32, s2.getD 1 0)
    (.tail _ (.head _)) 0x0 0x80000000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem add_f32_3_p : (function (obs 32 w3) (constant .add .single w3 [0x80000000, 0x80000000, 0x80000000])).Refines
    (function (obs 32 w3) (same 32 w3)) := keep_f32_3 add_single
theorem add_f32_3_r : (function (obs 32 w3) (constant .add .single w3 [0x80000000, 0x80000000, 0])).Refuted
    (function (obs 32 w3) (same 32 w3)) :=
  refuted (entryRegs (w3.map fun r => (32, r, 0x80000000))) (32, w3.getD 2 0)
    (.tail _ (.tail _ (.head _))) 0x0 0x80000000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem add_f32_4_p : (function (obs 32 s4) (constant .add .single s4 [0x80000000, 0x80000000, 0x80000000, 0x80000000])).Refines
    (function (obs 32 s4) (same 32 s4)) := keep_f32_4 add_single
theorem add_f32_4_r : (function (obs 32 s4) (constant .add .single s4 [0x80000000, 0x80000000, 0x80000000, 0])).Refuted
    (function (obs 32 s4) (same 32 s4)) :=
  refuted (entryRegs (s4.map fun r => (32, r, 0x80000000))) (32, s4.getD 3 0)
    (.tail _ (.tail _ (.tail _ (.head _)))) 0x0 0x80000000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem mul_f16_2_p : (function (obs 16 h2) (constant .mul .half h2 [0x3c00, 0x3c00])).Refines
    (function (obs 16 h2) (same 16 h2)) := keep_f16_2 mul_half
theorem mul_f16_2_r : (function (obs 16 h2) (constant .mul .half h2 [0x3c00, 0x4000])).Refuted
    (function (obs 16 h2) (same 16 h2)) :=
  refuted (entryRegs (h2.map fun r => (16, r, 0x3c00))) (16, h2.getD 1 0)
    (.tail _ (.head _)) 0x4000 0x3c00 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem mul_f16_3_p : (function (obs 32 w3) (constant3 .mul [0x3c00, 0x3c00, 0x3c00])).Refines
    (function (obs 32 w3) same3) := keep_f16_3 mul_half
theorem mul_f16_3_r : (function (obs 32 w3) (constant3 .mul [0x3c00, 0x3c00, 0x4000])).Refuted
    (function (obs 32 w3) same3) :=
  refuted (entryRegs (w3.map fun r => (32, r, 0x3c00))) (32, w3.getD 2 0)
    (.tail _ (.tail _ (.head _))) 0x4000 0x3c00 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem mul_f16_4_p : (function (obs 16 h4) (constant .mul .half h4 [0x3c00, 0x3c00, 0x3c00, 0x3c00])).Refines
    (function (obs 16 h4) (same 16 h4)) := keep_f16_4 mul_half
theorem mul_f16_4_r : (function (obs 16 h4) (constant .mul .half h4 [0x3c00, 0x3c00, 0x3c00, 0x4000])).Refuted
    (function (obs 16 h4) (same 16 h4)) :=
  refuted (entryRegs (h4.map fun r => (16, r, 0x3c00))) (16, h4.getD 3 0)
    (.tail _ (.tail _ (.tail _ (.head _)))) 0x4000 0x3c00 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem mul_f32_2_p : (function (obs 32 s2) (constant .mul .single s2 [0x3f800000, 0x3f800000])).Refines
    (function (obs 32 s2) (same 32 s2)) := keep_f32_2 mul_single
theorem mul_f32_2_r : (function (obs 32 s2) (constant .mul .single s2 [0x3f800000, 0x40000000])).Refuted
    (function (obs 32 s2) (same 32 s2)) :=
  refuted (entryRegs (s2.map fun r => (32, r, 0x3f800000))) (32, s2.getD 1 0)
    (.tail _ (.head _)) 0x40000000 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem mul_f32_3_p : (function (obs 32 w3) (constant .mul .single w3 [0x3f800000, 0x3f800000, 0x3f800000])).Refines
    (function (obs 32 w3) (same 32 w3)) := keep_f32_3 mul_single
theorem mul_f32_3_r : (function (obs 32 w3) (constant .mul .single w3 [0x3f800000, 0x3f800000, 0x40000000])).Refuted
    (function (obs 32 w3) (same 32 w3)) :=
  refuted (entryRegs (w3.map fun r => (32, r, 0x3f800000))) (32, w3.getD 2 0)
    (.tail _ (.tail _ (.head _))) 0x40000000 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩
theorem mul_f32_4_p : (function (obs 32 s4) (constant .mul .single s4 [0x3f800000, 0x3f800000, 0x3f800000, 0x3f800000])).Refines
    (function (obs 32 s4) (same 32 s4)) := keep_f32_4 mul_single
theorem mul_f32_4_r : (function (obs 32 s4) (constant .mul .single s4 [0x3f800000, 0x3f800000, 0x3f800000, 0x40000000])).Refuted
    (function (obs 32 s4) (same 32 s4)) :=
  refuted (entryRegs (s4.map fun r => (32, r, 0x3f800000))) (32, s4.getD 3 0)
    (.tail _ (.tail _ (.tail _ (.head _)))) 0x40000000 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

/-! ## Conversion

The source makes in each lane the choice of the target. In a wrong pair the last lane of the target is the conversion of the
lane 0. The lanes of the operand are 1, and the last one is -0. -/

theorem convert_f16_2_p : (function (obs 16 h2') vectorH2).Refines
    (function (obs 16 h2') (lanesH2 [0, 1])) :=
  refines_of_entry fun env s ns => by
    refine ⟨[0, 0, nth ns 4, nth ns 7], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ nil)⟩⟩ <;> kernel_same
theorem convert_f16_2_r : (function (obs 16 h2') vectorH2).Refuted
    (function (obs 16 h2') (lanesH2 [0, 0])) :=
  refuted (entryRegs (List.zipWith (fun r x => (32, r, x)) s2 [0x3f800000, 0x80000000])) (16, h2'.getD 1 0)
    (.tail _ (.head _)) 0x8000 0x3c00 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem convert_f16_3_p : (function (obs 32 w3') vectorH3).Refines
    (function (obs 32 w3') (lanesH3 [0, 1, 2])) :=
  refines_of_entry fun env s ns => by
    refine ⟨[0, 0, 0, nth ns 5, nth ns 8, nth ns 11], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ nil))⟩⟩ <;> kernel_same
theorem convert_f16_3_r : (function (obs 32 w3') vectorH3).Refuted
    (function (obs 32 w3') (lanesH3 [0, 1, 0])) :=
  refuted (entryRegs (List.zipWith (fun r x => (32, r, x)) w3 [0x3f800000, 0x3f800000, 0x80000000])) (32, w3'.getD 2 0)
    (.tail _ (.tail _ (.head _))) 0x8000 0x3c00 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem convert_f16_4_p : (function (obs 16 h4') vectorH4).Refines
    (function (obs 16 h4') (lanesH4 [0, 1, 2, 3])) :=
  refines_of_entry fun env s ns => by
    refine ⟨[0, 0, 0, 0, nth ns 6, nth ns 9, nth ns 12, nth ns 15], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ (cons ?_ nil)))⟩⟩ <;> kernel_same
theorem convert_f16_4_r : (function (obs 16 h4') vectorH4).Refuted
    (function (obs 16 h4') (lanesH4 [0, 1, 2, 0])) :=
  refuted (entryRegs (List.zipWith (fun r x => (32, r, x)) s4 [0x3f800000, 0x3f800000, 0x3f800000, 0x80000000])) (16, h4'.getD 3 0)
    (.tail _ (.tail _ (.tail _ (.head _)))) 0x8000 0x3c00 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem convert_f32_2_p : (function (obs 32 s2') vectorS2).Refines
    (function (obs 32 s2') (lanesS2 [0, 1])) :=
  refines_of_entry fun env s ns => by
    refine ⟨[0, 0, nth ns 4, nth ns 7], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ nil)⟩⟩ <;> kernel_same
theorem convert_f32_2_r : (function (obs 32 s2') vectorS2).Refuted
    (function (obs 32 s2') (lanesS2 [0, 0])) :=
  refuted (entryRegs (List.zipWith (fun r x => (16, r, x)) h2 [0x3c00, 0x8000])) (32, s2'.getD 1 0)
    (.tail _ (.head _)) 0x80000000 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem convert_f32_3_p : (function (obs 32 w3') vectorS3).Refines
    (function (obs 32 w3') (lanesS3 [0, 1, 2])) :=
  refines_of_entry fun env s ns => by
    refine ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, nth ns 11, nth ns 14, nth ns 17], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ nil))⟩⟩ <;> kernel_same
theorem convert_f32_3_r : (function (obs 32 w3') vectorS3).Refuted
    (function (obs 32 w3') (lanesS3 [0, 1, 0])) :=
  refuted (entryRegs (List.zipWith (fun r x => (32, r, x)) w3 [0x3c00, 0x3c00, 0x8000])) (32, w3'.getD 2 0)
    (.tail _ (.tail _ (.head _))) 0x80000000 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem convert_f32_4_p : (function (obs 32 s4') vectorS4).Refines
    (function (obs 32 s4') (lanesS4 [0, 1, 2, 3])) :=
  refines_of_entry fun env s ns => by
    refine ⟨[0, 0, 0, 0, nth ns 6, nth ns 9, nth ns 12, nth ns 15], .inr ⟨_, _, rfl, rfl, cons ?_ (cons ?_ (cons ?_ (cons ?_ nil)))⟩⟩ <;> kernel_same
theorem convert_f32_4_r : (function (obs 32 s4') vectorS4).Refuted
    (function (obs 32 s4') (lanesS4 [0, 1, 2, 0])) :=
  refuted (entryRegs (List.zipWith (fun r x => (16, r, x)) h4 [0x3c00, 0x3c00, 0x3c00, 0x8000])) (32, s4'.getD 3 0)
    (.tail _ (.tail _ (.tail _ (.head _)))) 0x80000000 0x3f800000 (by decide)
    (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

/-! ## Report -/

#print axioms keep_lane
#print axioms add_f16_2_p
#print axioms add_f16_2_r
#print axioms mul_f16_2_p
#print axioms mul_f16_2_r
#print axioms convert_f16_2_p
#print axioms convert_f16_2_r
#print axioms add_f16_3_p
#print axioms add_f16_3_r
#print axioms mul_f16_3_p
#print axioms mul_f16_3_r
#print axioms convert_f16_3_p
#print axioms convert_f16_3_r
#print axioms add_f16_4_p
#print axioms add_f16_4_r
#print axioms mul_f16_4_p
#print axioms mul_f16_4_r
#print axioms convert_f16_4_p
#print axioms convert_f16_4_r
#print axioms add_f32_2_p
#print axioms add_f32_2_r
#print axioms mul_f32_2_p
#print axioms mul_f32_2_r
#print axioms convert_f32_2_p
#print axioms convert_f32_2_r
#print axioms add_f32_3_p
#print axioms add_f32_3_r
#print axioms mul_f32_3_p
#print axioms mul_f32_3_r
#print axioms convert_f32_3_p
#print axioms convert_f32_3_r
#print axioms add_f32_4_p
#print axioms add_f32_4_r
#print axioms mul_f32_4_p
#print axioms mul_f32_4_r
#print axioms convert_f32_4_p
#print axioms convert_f32_4_r

open Lean in
def shown (o : List (Nat × Nat)) (A : List FPInst) : Json :=
  if h : A.all FPInst.direct = true then (function o A h).json else Json.null

open Lean in
#eval IO.println (Json.mkObj (cases.map fun (n, o, a, b) => (n, toJson [shown o a, shown o b]))).compress

end RegionFloatMatrixTest
