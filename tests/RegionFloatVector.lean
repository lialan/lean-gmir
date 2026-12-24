import GMIR.FPBlock
import GMIR.FPConvert
import GMIR.FPLane
import Lean.Elab.Tactic.ElabTerm

/-!
Theorems for the vector cases of tests/float_vector_cases.py (29D01 to 29D04). Each one holds for each `FPEnv`.
tests/test_float_vectors.py compares the programs with the import of the MIR text, and reads the axiom lists.
-/

namespace RegionFloatVectorTest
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

/-- The lanes of `$vgpr0` as `<2 x i16>`. -/
def h0 : Nat := 189324206541590660110646306885678685
def h1 : Nat := 189324206541590660182703900923606621
/-- The lanes of `$vgpr0_vgpr1` as `<2 x i32>`. -/
def f0 : Nat := 53290026627057679573029223503161825891454490456669
def f1 : Nat := 53290026627057679573029223503161897949048528384605
/-- The lanes of `$vgpr0_vgpr1_vgpr2_vgpr3` as `<4 x i32>`. -/
def q0 : Nat := 4222070889997999664262186914565716963472293785598756122025192830132519252996701
def q1 : Nat := 4222070889997999664262186914565716963472293785598756122025192902190113290924637
def q2 : Nat := 4222070889997999664262186914565716963472293785598756122025192974247707328852573
def q3 : Nat := 4222070889997999664262186914565716963472293785598756122025193046305301366780509
def vgpr0 : Nat := 1048576

def det (A : List Inst) : List FPInst := A.map fun i => .base (.det i)
/-- Copies between registers of width `w`: (destination, source). -/
def copies (w : Nat) (l : List (Nat × Nat)) : List FPInst := l.map fun x => .base (.det ⟨w, x.1, .input x.2⟩)

def half2 : List (Nat × Nat) := [(16, h0), (16, h1)]
def single2 : List (Nat × Nat) := [(32, f0), (32, f1)]
def single4 : List (Nat × Nat) := [(32, q0), (32, q1), (32, q2), (32, q3)]

def same2 : List FPInst := copies 16 [(0, h0), (1, h1), (h0, 0), (h1, 1)]
def same4 : List FPInst := copies 32 [(0, q0), (1, q1), (2, q2), (3, q3), (q0, 0), (q1, 1), (q2, 2), (q3, 3)]

/-- `fmul %0, <x, y>`. -/
def scaled (x y : BitVec 16) : List FPInst :=
  copies 16 [(0, h0), (1, h1)] ++ det [⟨16, 2, .lit x⟩, ⟨16, 3, .lit y⟩] ++ det [⟨16, 4, .lit x⟩, ⟨16, 5, .lit y⟩] ++
    [.arith .mul .half 6 0 4, .arith .mul .half 7 1 5] ++ copies 16 [(h0, 6), (h1, 7)]

/-- `fadd %0, <-0, -0, z, -0>`. -/
def added (z : BitVec 32) : List FPInst :=
  copies 32 [(0, q0), (1, q1), (2, q2), (3, q3)] ++
    det [⟨32, 4, .lit 0x80000000⟩, ⟨32, 5, .lit 0x80000000⟩, ⟨32, 6, .lit z⟩, ⟨32, 7, .lit 0x80000000⟩] ++
    det [⟨32, 8, .lit 0x80000000⟩, ⟨32, 9, .lit 0x80000000⟩, ⟨32, 10, .lit z⟩, ⟨32, 11, .lit 0x80000000⟩] ++
    [.arith .add .single 12 0 8, .arith .add .single 13 1 9, .arith .add .single 14 2 10,
     .arith .add .single 15 3 11] ++ copies 32 [(q0, 12), (q1, 13), (q2, 14), (q3, 15)]

def read16 : List FPInst := det [⟨32, 0, .input vgpr0⟩, ⟨16, 1, .resize false (.input 0 : Expr 32)⟩]
/-- One conversion for two lanes. -/
def splat : List FPInst := read16 ++ [.cast .half .single 2 1] ++ copies 32 [(3, 2), (4, 2), (f0, 3), (f1, 4)]
/-- A conversion for each lane. -/
def split : List FPInst :=
  read16 ++ [.cast .half .single 2 1, .cast .half .single 3 1] ++ copies 32 [(4, 2), (5, 3), (f0, 4), (f1, 5)]
/-- The fold of 29A08 is before the one conversion. -/
def splatTrip : List FPInst :=
  read16 ++ [.cast .half .single 2 1, .cast .single .half 3 2, .cast .half .single 4 3] ++
    copies 32 [(5, 4), (6, 4), (f0, 5), (f1, 6)]

/-- Two sign changes behind the copy, so the region that reads the value changes too. -/
def splatTurned : List FPInst :=
  read16 ++ [.cast .half .single 2 1, .cast .single .half 3 2, .cast .half .single 4 3] ++ copies 32 [(5, 4), (6, 4)] ++
    det [⟨32, 7, .bin .xor (.input 5) (.lit 0x80000000)⟩, ⟨32, 8, .bin .xor (.input 6) (.lit 0x80000000)⟩,
      ⟨32, 9, .bin .xor (.input 7) (.lit 0x80000000)⟩, ⟨32, 10, .bin .xor (.input 8) (.lit 0x80000000)⟩] ++ copies 32 [(f0, 9), (f1, 10)]

/-- 29D04: `fptrunc (fpext %0)` on two lanes. -/
def trip (a : FPFormat) : List FPInst :=
  copies 16 [(0, h0), (1, h1)] ++ [.cast a .single 2 0, .cast a .single 3 1, .cast .single a 4 2, .cast .single a 5 3] ++
    copies 16 [(h0, 4), (h1, 5)]

/-- tests/test_float_vectors.py compares this table with the import of `CHOICES`. -/
def cases : List (String × List (Nat × Nat) × List FPInst × List FPInst) :=
  [("mul_one_v2f16", half2, scaled 0x3c00 0x3c00, same2), ("mul_one_lane_two", half2, scaled 0x3c00 0x4000, same2),
   ("add_zero_v4f32", single4, added 0x80000000, same4), ("add_zero_lane_two", single4, added 0, same4),
   ("splat_split", single2, splat, split), ("splat_merge", single2, split, splat),
   ("splat_after_trip", single2, splatTrip, splat), ("splat_split_after_trip", single2, splatTrip, split),
   ("splat_two_regions", single2, splatTurned, splat), ("splat_two_regions_split", single2, splatTurned, split),
   ("history_f16", half2, trip .half, same2), ("history_f16_reverse", half2, same2, trip .half),
   ("history_bf16", half2, trip .bfloat, same2), ("history_bf16_reverse", half2, same2, trip .bfloat)]

/-! ## The form of a claim -/

abbrev function (obs : List (Nat × Nat)) (A : List FPInst) (direct : A.all FPInst.direct = true := by fp_direct) : FPProgram :=
  oneBlock "fixture-end" obs A direct

/-- One lane `o` has the bits `a` in each source execution, and other bits `b` in one target execution. -/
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

/-- Two lanes have one value in each source execution, and two values in one target execution. -/
theorem refuted_joint {w p q : Nat} {A B : List FPInst} {da : A.all FPInst.direct = true}
    {db : B.all FPInst.direct = true} (z : Regs) (ms : List Nat) (a b : BitVec w) (ne : a ≠ b)
    (new : ∀ env, ∃ tn, fpRun env B ms z = some tn ∧ tn w p = .val a ∧ tn w q = .val b)
    (old : ∀ env ns, ∃ to x, fpRun env A ns z = some to ∧ to w p = .val x ∧ to w q = .val x) :
    (function [(w, p), (w, q)] A da).Refuted (function [(w, p), (w, q)] B db) :=
  refuted_of_run z ms fun env => by
    obtain ⟨tn, run, e, f⟩ := new env
    refine ⟨tn, run, fun ns => ?_⟩
    obtain ⟨to, x, run', e', f'⟩ := old env ns
    refine ⟨to, run', fun all => ?_⟩
    have g : GMIR.Refines (to w p) (tn w p) := all (w, p) (.head _)
    have h : GMIR.Refines (to w q) (tn w q) := all (w, q) (.tail _ (.head _))
    rw [e, e'] at g
    rw [f, f'] at h
    exact ne ((show x = a from g).symm.trans h)

theorem lanes2 {to tn : Regs} {w p q : Nat} (x : GMIR.Refines (to w p) (tn w p)) (y : GMIR.Refines (to w q) (tn w q)) :
    ∀ o ∈ [(w, p), (w, q)], GMIR.Refines (to o.1 o.2) (tn o.1 o.2) := by
  intro o h
  rcases List.mem_cons.1 h with rfl | h
  · exact x
  · obtain rfl := List.mem_singleton.1 h
    exact y

theorem lanes4 {to tn : Regs} {w p q r t : Nat} (x : GMIR.Refines (to w p) (tn w p)) (y : GMIR.Refines (to w q) (tn w q))
    (z : GMIR.Refines (to w r) (tn w r)) (u : GMIR.Refines (to w t) (tn w t)) :
    ∀ o ∈ [(w, p), (w, q), (w, r), (w, t)], GMIR.Refines (to o.1 o.2) (tn o.1 o.2) := by
  intro o h
  rcases List.mem_cons.1 h with rfl | h
  · exact x
  rcases List.mem_cons.1 h with rfl | h
  · exact y
  · exact lanes2 z u o h

/-! ## 29D01: arithmetic on two and four lanes -/

theorem mul_one (env : FPEnv) (v : Value 16) : ∃ n, GMIR.Refines
    (siteValue₂ 16 (arithRun env .mul .half) (n % 2 ^ FPFormat.half.coins) v (.val 0x3c00#16)) v :=
  keep_lane (op := .mul) (f := .half) (c := 0x3c00) (by decide) (by decide) (by decide +kernel)
    (fun _ lt n => FPFormat.arith_mul_one (by decide) lt n) env v

theorem mul_one_v2f16 : (function half2 (scaled 0x3c00 0x3c00)).Refines (function half2 same2) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n, a⟩ := mul_one env (s 16 h0)
    obtain ⟨m, b⟩ := mul_one env (s 16 h1)
    refine ⟨[0, 0, 0, 0, 0, 0, n, m], .inr ⟨_, _, rfl, rfl, lanes2 ?_ ?_⟩⟩
    · kernel_exact a
    · kernel_exact b

/-- The lane 1 of the source is 2, and the one of the target is 1. The lane 0 is equal. -/
theorem mul_one_lane_two : (function half2 (scaled 0x3c00 0x4000)).Refuted (function half2 same2) :=
  refuted (entryRegs [(16, h0, 0x3c00), (16, h1, 0x3c00)]) (16, h1) (.tail _ (.head _)) 0x4000 0x3c00 (by decide) (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem add_zero (env : FPEnv) (v : Value 32) : ∃ n, GMIR.Refines
    (siteValue₂ 32 (arithRun env .add .single) (n % 2 ^ FPFormat.single.coins) v (.val 0x80000000#32)) v :=
  keep_lane (op := .add) (f := .single) (c := FPFormat.single.zero 1) (by decide) (by decide) (by decide +kernel)
    (fun _ lt n => FPFormat.arith_add_zero (by decide) lt n) env v

theorem add_zero_v4f32 : (function single4 (added 0x80000000)).Refines (function single4 same4) :=
  refines_of_entry fun env s _ => by
    obtain ⟨n, a⟩ := add_zero env (s 32 q0)
    obtain ⟨m, b⟩ := add_zero env (s 32 q1)
    obtain ⟨k, c⟩ := add_zero env (s 32 q2)
    obtain ⟨l, d⟩ := add_zero env (s 32 q3)
    refine ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, n, m, k, l], .inr ⟨_, _, rfl, rfl, lanes4 ?_ ?_ ?_ ?_⟩⟩
    · kernel_exact a
    · kernel_exact b
    · kernel_exact c
    · kernel_exact d

/-- `-0 + +0` is `+0`: only the lane 2 is wrong. -/
theorem add_zero_lane_two : (function single4 (added 0)).Refuted (function single4 same4) :=
  refuted (entryRegs [(32, q0, 0x80000000), (32, q1, 0x80000000), (32, q2, 0x80000000), (32, q3, 0x80000000)]) (32, q2)
    (.tail _ (.tail _ (.head _))) 0 0x80000000 (by decide) (fun _ => ⟨_, rfl, by kernel_rfl⟩)
    fun _ _ => ⟨_, rfl, by kernel_rfl⟩

/-! ## 29D03: one choice in two lanes -/

/-- The bits of `$vgpr0` as a 16-bit value. -/
def operand (s : Regs) : Value 16 := resizeVal false (s 32 vgpr0)

theorem splat_merge : (function single2 split).Refines (function single2 splat) :=
  refines_of_entry fun env s ns => by
    let v := siteValue 32 (castRun env .half .single) (ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) (operand s)
    refine ⟨[0, 0, ns.tail.tail.headD 0, ns.tail.tail.headD 0], .inr ⟨_, _, rfl, rfl, lanes2 ?_ ?_⟩⟩
    · kernel_exact GMIR.Refines.refl v
    · kernel_exact GMIR.Refines.refl v

/-- The value of both lanes for a signaling NaN and the choice `n`. -/
theorem nan_value (env : FPEnv) (n : Nat) : siteValue 32 (castRun env .half .single) n (.val 0x7c01#16) =
    .val (BitVec.ofNat 32 (castRun env .half .single 0x7c01 n)) := rfl

theorem choice (env : FPEnv) {n : Nat} {x : BitVec 32} (h : castRun env .half .single 0x7c01 n = x.toNat) :
    siteValue 32 (castRun env .half .single) n (.val 0x7c01#16) = .val x := by
  rw [nan_value, h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem nan : FPFormat.half.isNaN 0x7c01 = true := by decide
theorem first_choice (env : FPEnv) : siteValue 32 (castRun env .half .single) 0 (.val 0x7c01#16) = .val 0x7fc00000#32 :=
  choice env (by rw [castRun, nan]; rfl)
theorem second_choice (env : FPEnv) : siteValue 32 (castRun env .half .single) 1 (.val 0x7c01#16) = .val 0xffc00000#32 :=
  choice env (by rw [castRun, nan]; rfl)

theorem split_new (env : FPEnv) : ∃ tn, fpRun env split [0, 0, 0, 1] (entryRegs [(32, vgpr0, 0x7c01)]) = some tn ∧
    tn 32 f0 = .val 0x7fc00000 ∧ tn 32 f1 = .val 0xffc00000 :=
  ⟨_, rfl, by kernel_exact first_choice env, by kernel_exact second_choice env⟩

/-- The target gives +NaN and -NaN to the two lanes. In the source the lanes are equal for each choice. -/
theorem splat_split : (function single2 splat).Refuted (function single2 split) :=
  refuted_joint (entryRegs [(32, vgpr0, 0x7c01)]) [0, 0, 0, 1] 0x7fc00000 0xffc00000 (by decide) split_new
    fun env ns => by
      let n := ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins
      exact ⟨_, BitVec.ofNat 32 (castRun env .half .single 0x7c01 n), rfl, by kernel_exact nan_value env n,
        by kernel_exact nan_value env n⟩

/-! ### Two regions

The first region makes the NaN: `fpext (fptrunc (fpext x))` becomes `fpext x`. The second region reads it in both lanes. Each
region has a proof of its own, with the rules of GMIR/FPProgram.lean. `made` is all that the second proof knows about the
first region: ONE register of the old side is related to ONE register of the new side. So the choice of the first region is
made before the second one starts, and the second region cannot choose again for a lane. -/

/-- After the first region. `d` is the register of the converted value of the old side. The registers from 2 to 15 have other
    meanings on the two sides. -/
def made (d : Nat) : Rel := { kill := 0xfffc, pairs := [(32, d, 2)] }

/-- The first region. -/
def producer : List FPInst := read16 ++ ([.cast .half .single 2 1, .cast .single .half 3 2] ++ [.cast .half .single 4 3])
def producer' : List FPInst := read16 ++ ([] ++ [.cast .half .single 2 1])

theorem read16_same : FPSim {} [] read16 read16 {} [] :=
  .base (A := [.det ⟨32, 0, .input vgpr0⟩, .det ⟨16, 1, .resize false (.input 0 : Expr 32)⟩])
    (.det (A := [⟨32, 0, .input vgpr0⟩, ⟨16, 1, .resize false (.input 0 : Expr 32)⟩]) (.same (by decide +kernel)))

/-- `splatTrip` and `splatTurned` have the same first region. -/
theorem producer_trip : FPSim {} [] producer producer' (made 4) [] :=
  FPSim.forget (.append read16_same (.append (.region (D' := { kill := 0xfffc, pairs := [(16, 3, 1)] })
    (FPConvert.trip_region (a := .half) (b := .single) (by decide) 1 1 2 3) (by decide +kernel))
    (.site (.cast .half .single) (by decide +kernel) (by decide +kernel))))

/-- The second region of the new side. -/
def consumer' : List FPInst := copies 32 [(3, 2), (4, 2), (f0, 3), (f1, 4)]
def consumerCopies : List FPInst := copies 32 [(5, 4), (6, 4), (f0, 5), (f1, 6)]
def consumerTurned : List FPInst := splatTurned.drop 5

/-- Both lanes of the old side have the value `g x`, where `x` is the one value of the register 4. -/
theorem consumer_valid {A : List FPInst} (g : Value 32 → Value 32) (id : ∀ v, g v = v)
    (run : ∀ env s, ∃ t, fpRun env A [] s = some t ∧ t 32 f0 = g (s 32 4) ∧ t 32 f1 = g (s 32 4)) :
    FPValid A consumer' [(32, 4, 2)] [(32, f0, f0), (32, f1, f1)] := by
  refine FPValid.of_coins fun env so sn hin ns => ⟨[], ?_⟩
  have r : GMIR.Refines (so 32 4) (sn 32 2) := hin (32, 4, 2) (List.mem_singleton.2 rfl)
  obtain ⟨t, e, a, b⟩ := run env so
  rw [e]
  refine ⟨_, rfl, fun o ho => ?_⟩
  rcases List.mem_cons.1 ho with rfl | ho
  · show GMIR.Refines (t 32 f0) _
    rw [a, id]
    kernel_exact r
  · obtain rfl := List.mem_singleton.1 ho
    show GMIR.Refines (t 32 f1) _
    rw [b, id]
    kernel_exact r

theorem consumer_copies : FPSim (made 4) [] consumerCopies consumer' (afterBlock single2) [] :=
  .region (consumer_valid id (fun _ => rfl) fun _ _ => ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩) (by decide +kernel)

/-- Two sign changes give the same bits. -/
def turned (v : Value 32) : Value 32 := Op.xor.eval (Op.xor.eval v (.val 0x80000000)) (.val 0x80000000)
theorem turned_id (v : Value 32) : turned v = v := by
  cases v with
  | poison => rfl
  | val x => exact congrArg Value.val (show x ^^^ 0x80000000#32 ^^^ 0x80000000#32 = x by rw [BitVec.xor_assoc]; simp)

theorem consumer_turned : FPSim (made 4) [] consumerTurned consumer' (afterBlock single2) [] :=
  .region (consumer_valid turned turned_id fun _ _ => ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩) (by decide +kernel)

/-- The complete functions are the two regions in sequence. -/
theorem in_regions : splatTrip = producer ++ consumerCopies ∧ splatTurned = producer ++ consumerTurned ∧
    splat = producer' ++ consumer' := ⟨rfl, rfl, rfl⟩

/-- The composition of a proof for the first region and a proof for the second one. -/
theorem two_regions {A B : List FPInst} (first : FPSim {} [] A producer' (made 4) [])
    (last : FPSim (made 4) [] B consumer' (afterBlock single2) [])
    (direct : (A ++ B).all FPInst.direct = true := by fp_direct) :
    (function single2 (A ++ B) direct).Refines (function single2 (producer' ++ consumer')) :=
  FPProgram.refines_of_block (first.append last) (by decide +kernel)

/-- Equal instructions give equal claims. `in_regions` has the equations. -/
theorem same_claim {A A' B B' : List FPInst} (a : A' = A) (b : B' = B) {da : A.all FPInst.direct = true}
    {db : B.all FPInst.direct = true} {da' : A'.all FPInst.direct = true} {db' : B'.all FPInst.direct = true}
    (h : (function single2 A da).Refines (function single2 B db)) : (function single2 A' da').Refines (function single2 B' db') := by
  subst a b; exact h

theorem splat_after_trip : (function single2 splatTrip).Refines (function single2 splat) :=
  same_claim in_regions.1 in_regions.2.2 (two_regions producer_trip consumer_copies)
theorem splat_two_regions : (function single2 splatTurned).Refines (function single2 splat) :=
  same_claim in_regions.2.1 in_regions.2.2 (two_regions producer_trip consumer_turned)

/-- A site of a value has a value. -/
theorem site_val {v w : Nat} (run : Nat → Nat → Nat) (n : Nat) (x : BitVec v) : ∃ y : BitVec w, siteValue w run n (.val x) = .val y :=
  ⟨_, rfl⟩

theorem splat_split_after_trip : (function single2 splatTrip).Refuted (function single2 split) :=
  refuted_joint (entryRegs [(32, vgpr0, 0x7c01)]) [0, 0, 0, 1] 0x7fc00000 0xffc00000 (by decide) split_new
    fun env ns => by
      obtain ⟨y, a⟩ := site_val (w := 32) (castRun env .half .single) (ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) 0x7c01#16
      obtain ⟨z, b⟩ := site_val (w := 16) (castRun env .single .half) (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.half.coins) y
      obtain ⟨u, c⟩ := site_val (w := 32) (castRun env .half .single) (ns.tail.tail.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) z
      rw [← b, ← a] at c
      exact ⟨_, u, rfl, by kernel_exact c, by kernel_exact c⟩

/-- The correlation is lost if the target converts two times. The source has two changed regions and one choice. -/
theorem splat_two_regions_split : (function single2 splatTurned).Refuted (function single2 split) :=
  refuted_joint (entryRegs [(32, vgpr0, 0x7c01)]) [0, 0, 0, 1] 0x7fc00000 0xffc00000 (by decide) split_new
    fun env ns => by
      obtain ⟨y, a⟩ := site_val (w := 32) (castRun env .half .single) (ns.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) 0x7c01#16
      obtain ⟨z, b⟩ := site_val (w := 16) (castRun env .single .half) (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.half.coins) y
      obtain ⟨u, c⟩ := site_val (w := 32) (castRun env .half .single) (ns.tail.tail.tail.tail.headD 0 % 2 ^ FPFormat.single.coins) z
      rw [← b, ← a] at c
      have d := (congrArg turned c).trans (turned_id _)
      exact ⟨_, u, rfl, by kernel_exact d, by kernel_exact d⟩

/-! ## 29D04: the historical fold -/

theorem history {a : FPFormat} (h : a = .half ∨ a = .bfloat) : (function half2 (trip a)).Refines (function half2 same2) := by
  rcases h with rfl | rfl <;> refine refines_of_entry fun env s _ => ?_
  · obtain ⟨n, m, x⟩ := trip_lane (a := .half) (.inl rfl) env (s 16 h0)
    obtain ⟨k, l, y⟩ := trip_lane (a := .half) (.inl rfl) env (s 16 h1)
    refine ⟨[0, 0, n, k, m, l], .inr ⟨_, _, rfl, rfl, lanes2 ?_ ?_⟩⟩
    · kernel_exact x
    · kernel_exact y
  · obtain ⟨n, m, x⟩ := trip_lane (a := .bfloat) (.inr rfl) env (s 16 h0)
    obtain ⟨k, l, y⟩ := trip_lane (a := .bfloat) (.inr rfl) env (s 16 h1)
    refine ⟨[0, 0, n, k, m, l], .inr ⟨_, _, rfl, rfl, lanes2 ?_ ?_⟩⟩
    · kernel_exact x
    · kernel_exact y

theorem history_f16 : (function half2 (trip .half)).Refines (function half2 same2) := history (.inl rfl)
theorem history_bf16 : (function half2 (trip .bfloat)).Refines (function half2 same2) := history (.inr rfl)

/-- The source keeps a signaling NaN in the lane 1. The target can return the preferred NaN. -/
theorem history_f16_reverse : (function half2 same2).Refuted (function half2 (trip .half)) :=
  refuted (entryRegs [(16, h0, 0x3c00), (16, h1, 0x7c01)]) (16, h1) (.tail _ (.head _)) 0x7c01 0x7e00 (by decide) (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

theorem history_bf16_reverse : (function half2 same2).Refuted (function half2 (trip .bfloat)) :=
  refuted (entryRegs [(16, h0, 0x3f80), (16, h1, 0x7f81)]) (16, h1) (.tail _ (.head _)) 0x7f81 0x7fc0 (by decide) (fun _ => ⟨_, rfl, by kernel_rfl⟩) fun _ _ => ⟨_, rfl, by kernel_rfl⟩

/-! ## Report -/

#print axioms keep_lane
#print axioms trip_lane
#print axioms mul_one_v2f16
#print axioms mul_one_lane_two
#print axioms add_zero_v4f32
#print axioms add_zero_lane_two
#print axioms splat_split
#print axioms splat_merge
#print axioms splat_after_trip
#print axioms splat_split_after_trip
#print axioms producer_trip
#print axioms consumer_copies
#print axioms consumer_turned
#print axioms two_regions
#print axioms splat_two_regions
#print axioms splat_two_regions_split
#print axioms history_f16
#print axioms history_f16_reverse
#print axioms history_bf16
#print axioms history_bf16_reverse

open Lean in
def shown (obs : List (Nat × Nat)) (A : List FPInst) : Json :=
  if h : A.all FPInst.direct = true then (function obs A h).json else Json.null

open Lean in
#eval IO.println (Json.mkObj (cases.map fun (n, o, a, b) => (n, toJson [shown o a, shown o b]))).compress

end RegionFloatVectorTest
