import GMIR.FPProgram

/-!
The operands of a commutative floating-point operation can be exchanged, with each NaN result.

The operations are `G_FADD`, `G_FMUL` and the eight minimum and maximum operations, and the two factors of `G_FMA`, in each format
and in each denormal mode. `G_FMAD` is `G_FMUL` and `G_FADD`. The numbers of the two orders are equal. A NaN result can have the
payload of each operand that is a NaN, so the order has no effect on the set. The extra payloads of the target do not depend on the order: this is an assumption (`FPEnv.payloads`).
-/

namespace GMIR
open RegionCore

namespace FPFormat
variable {f : FPFormat}

theorem sum_comm (h : f ∈ all) {x y : Nat} (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width) :
    f.sum x (f.sign y) y = f.sum y (f.sign x) x := by
  unfold sum
  cases ix : f.isInf x <;> cases iy : f.isInf y <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false]
  · by_cases s : f.sign x = f.sign y
    · rw [ite_eq_left s, ite_eq_left s.symm, s, Nat.add_comm]
    · rw [ite_eq_right s, ite_eq_right (Ne.symm s)]
      by_cases e : f.units x = f.units y
      · rw [ite_eq_left e, ite_eq_left e.symm]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
        by_cases l : f.units y < f.units x
        · rw [ite_eq_left l, ite_eq_right (by omega)]
        · rw [ite_eq_right l, ite_eq_left (by omega)]
  · rw [inf_fields h hy iy]
  · rw [inf_fields h hx ix]
  · by_cases s : f.sign x = f.sign y
    · have e : x = y := by rw [← inf_fields h hx ix, ← inf_fields h hy iy, s]
      subst e; rfl
    · have a : (f.sign x != f.sign y) = true := by simpa using s
      have b : (f.sign y != f.sign x) = true := by simpa using Ne.symm s
      rw [ite_eq_left a, ite_eq_left b]

theorem mul_comm (x y : Nat) : f.arith .mul x y = f.arith .mul y x := by
  simp only [arith, Nat.add_comm (f.sign y) (f.sign x), Nat.mul_comm (f.units y) (f.units x)]
  cases f.isInf x <;> cases f.isInf y <;> cases f.isZero x <;> cases f.isZero y <;> rfl

theorem place_inj {x y : Nat} (w : 0 < f.width) (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width)
    (e : f.place x = f.place y) : x = y := by
  have p : 2 ^ f.width = 2 * 2 ^ (f.width - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have pos : 0 < 2 ^ (f.width - 1) := Nat.two_pow_pos _
  have parts : ∀ z, z < 2 ^ f.width → z = 2 ^ (f.width - 1) * f.sign z + z % 2 ^ (f.width - 1) ∧ f.sign z < 2 := by
    intro z lt
    have d : z / 2 ^ (f.width - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    have s : f.sign z = z / 2 ^ (f.width - 1) := by simp only [sign]; exact Nat.mod_eq_of_lt d
    rw [s]
    exact ⟨(Nat.div_add_mod _ _).symm, d⟩
  obtain ⟨a, sa⟩ := parts x hx
  obtain ⟨b, sb⟩ := parts y hy
  simp only [place] at e
  rcases (by omega : f.sign x = 0 ∨ f.sign x = 1) with u | u <;> rcases (by omega : f.sign y = 0 ∨ f.sign y = 1) with v | v <;>
    rw [u] at a e <;> rw [v] at b e <;>
    simp only [Nat.zero_ne_one, ite_true, ite_false, Nat.mul_zero, Nat.mul_one, Nat.zero_add] at a b e <;> omega

theorem pick_comm {x y : Nat} (w : 0 < f.width) (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width) (max : Bool) :
    f.pick max x y = f.pick max y x := by
  by_cases e : f.place x = f.place y
  · rw [place_inj w hx hy e]
  · simp only [pick]
    cases max <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      (by_cases l : f.place x ≤ f.place y
       · rw [ite_eq_left l, ite_eq_right (by omega)]
       · rw [ite_eq_right l, ite_eq_left (by omega)])

theorem nans_exchange (x y : Nat) {i : Nat × Nat} (m : i ∈ f.nans [x, y]) : i ∈ f.nans [y, x] := by
  simp only [nans, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
  obtain ⟨z, ⟨e, n⟩, q⟩ := m
  exact ⟨z, ⟨e.symm, n⟩, q⟩

end FPFormat

theorem NaNAllowed.mono {f : FPFormat} {e e' : Nat → Bool} {xs ys : List (Nat × Nat)} {z : Nat} (he : ∀ p, e p = e' p)
    (hi : ∀ i ∈ xs, i ∈ ys) (h : NaNAllowed f e xs z) : NaNAllowed f e' ys z := by
  cases h with
  | preferred s => exact .preferred s
  | quieting s m => exact .quieting s (hi _ m)
  | unchanged s m q => exact .unchanged s (hi _ m) q
  | extra s l p => exact .extra s l ((he _).symm.trans p)

private theorem sizes {f : FPFormat} (h : f ∈ FPFormat.all) :
    2 ^ f.coins = 2 ^ (f.frac - 1) * 8 ∧ 3 ≤ 2 ^ (f.frac - 1) ∧ 0 < f.width := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- A list with the same operands and the same extra payloads has each NaN result. -/
theorem nanResult_exchange {f : FPFormat} (h : f ∈ FPFormat.all) {e e' : Nat → Bool} {xs ys : List (Nat × Nat)}
    (he : ∀ p, e p = e' p) (hi : ∀ i ∈ xs, i ∈ ys) (short : ys.length ≤ 3) (n : Nat) :
    ∃ m, m < 2 ^ f.coins ∧ nanResult f e' ys m = nanResult f e xs n := by
  rw [(sizes h).1]
  exact (nanAllowed_iff (Nat.le_trans short (sizes h).2.1)).1 ((nanResult_allowed f e xs n).mono he hi)

def FPArithOp.commutes : FPArithOp → Bool
  | .add | .mul => true
  | _ => false

theorem arith_comm {f : FPFormat} (h : f ∈ FPFormat.all) {op : FPArithOp} (c : op.commutes = true) {x y : Nat}
    (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width) : f.arith op x y = f.arith op y x := by
  cases op with
  | add => exact FPFormat.sum_comm h hx hy
  | mul => exact FPFormat.mul_comm x y
  | _ => cases c

theorem arithKey_commuted {f : FPFormat} (h : f ∈ FPFormat.all) {op : FPArithOp} (c : op.commutes = true) :
    arithKey op f ∈ commutedKeys := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  cases op with
  | add => rcases h with rfl | rfl | rfl | rfl <;> decide
  | mul => rcases h with rfl | rfl | rfl | rfl <;> decide
  | _ => cases c

/-- **`G_FADD` and `G_FMUL`.** Each result of `y op x` is a result of `x op y`. -/
theorem arithRun_exchange (env : FPEnv) {f : FPFormat} (h : f ∈ FPFormat.all) {op : FPArithOp} (c : op.commutes = true)
    {x y : Nat} (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width) (n : Nat) :
    ∃ m, m < 2 ^ f.coins ∧ arithRun env op f x y m = arithRun env op f y x n := by
  have e : (if f.isNaN x || f.isNaN y then none else f.arith op x y) = if f.isNaN y || f.isNaN x then none else f.arith op y x := by
    rw [Bool.or_comm, arith_comm h c hx hy]
  simp only [arithRun, e]
  split
  · exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · exact nanResult_exchange h (fun p => by simp only [FPEnv.payloads, commuted_comm (arithKey_commuted h c) y x])
      (fun _ => FPFormat.nans_exchange y x) (Nat.le_succ_of_le (f.nans_le x y)) n

namespace FPFormat
variable {f : FPFormat}

theorem fused_comm (x y z : Nat) : f.fused x y z = f.fused y x z := by
  simp only [fused, Nat.add_comm (f.sign y) (f.sign x), Nat.mul_comm (f.units y) (f.units x)]
  cases f.isInf x <;> cases f.isInf y <;> cases f.isZero x <;> cases f.isZero y <;> rfl

theorem factors_exchange (x y z : Nat) {i : Nat × Nat} (m : i ∈ f.nans [x, y, z]) : i ∈ f.nans [y, x, z] := by
  simp only [nans, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
  obtain ⟨v, ⟨e, n⟩, q⟩ := m
  exact ⟨v, ⟨or_left_comm.1 e, n⟩, q⟩

theorem nans_three (x y z : Nat) : (f.nans [x, y, z]).length ≤ 3 := by
  rw [nans, List.length_map]
  exact List.length_filter_le _ _

end FPFormat

theorem fmaValue_comm (twice : Bool) (f : FPFormat) (x y z : Nat) : fmaValue twice f x y z = fmaValue twice f y x z := by
  simp only [fmaValue, FPFormat.fused_comm x y, FPFormat.fused_comm (x * 65536) (y * 65536)]

theorem fmaKey_factor {f : FPFormat} (h : f ∈ FPFormat.all) : "G_FMA:" ++ f.name ∈ factorKeys := List.mem_map.2 ⟨f, h, rfl⟩

/-- **The factors of `G_FMA`.** Each result of `y * x + z` is a result of `x * y + z`. -/
theorem fmaRun_exchange (env : FPEnv) {f : FPFormat} (h : f ∈ FPFormat.all) (x y z n : Nat) :
    ∃ m, m < 2 ^ f.coins ∧ fmaRun env f x y z m = fmaRun env f y x z n := by
  have e : (if f.isNaN x || f.isNaN y || f.isNaN z then none else fmaValue env.doubled f x y z) =
      if f.isNaN y || f.isNaN x || f.isNaN z then none else fmaValue env.doubled f y x z := by
    rw [Bool.or_comm (f.isNaN x), fmaValue_comm]
  simp only [fmaRun, e]
  split
  · exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · exact nanResult_exchange h (fun p => by simp only [FPEnv.payloads, factors_comm (fmaKey_factor h) y x])
      (fun _ => FPFormat.factors_exchange y x z) (FPFormat.nans_three x y z) n

theorem extremeKey_commuted {f : FPFormat} (h : f ∈ FPFormat.all) (op : FPExtreme) : op.key ++ ":" ++ f.name ∈ commutedKeys := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  cases op <;> rcases h with rfl | rfl | rfl | rfl <;> decide

/-- **The minimum and maximum operations.** Each result of `op y x` is a result of `op x y`. -/
theorem extremeRun_exchange (env : FPEnv) {f : FPFormat} (h : f ∈ FPFormat.all) (op : FPExtreme) {x y : Nat}
    (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width) (n : Nat) :
    ∃ m, m < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x y m = extremeRun env op f y x n := by
  have ex : ∀ p, op.extra env f [y, x] p = op.extra env f [x, y] p := fun p => by
    simp only [FPExtreme.extra, FPEnv.payloads, commuted_comm (extremeKey_commuted h op) y x, commuted_comm (extremeKey_commuted h op.wider) y x]
  let ins := fun a b => if op.rule = .ieee then (f.nans [a, b]).map fun i => (1, i.2) else f.nans [a, b]
  have mem : ∀ i ∈ ins y x, i ∈ ins x y := by
    intro i m
    simp only [ins] at m ⊢
    split at m
    · next r =>
      rw [ite_eq_left r]
      obtain ⟨j, mj, e⟩ := List.mem_map.1 m
      exact List.mem_map.2 ⟨j, FPFormat.nans_exchange y x mj, e⟩
    · next r => rw [ite_eq_right r]; exact FPFormat.nans_exchange y x m
  have short : (ins x y).length ≤ 3 := by
    simp only [ins]
    split
    · rw [List.length_map]; exact Nat.le_succ_of_le (f.nans_le x y)
    · exact Nat.le_succ_of_le (f.nans_le x y)
  -- The bits of a NaN result, with the bit that selects a number.
  obtain ⟨k, lt, nan⟩ := nanResult_exchange h ex mem short (n % 2 ^ f.coins)
  have pos : 0 < 2 ^ f.coins := Nat.two_pow_pos _
  have pick := fun b => FPFormat.pick_comm (sizes h).2.2 hx hy b
  have size : 2 ^ FPExtreme.coins f = 2 ^ f.coins * 2 := Nat.pow_succ ..
  let m := k + 2 ^ f.coins * (n / 2 ^ f.coins % 2)
  have low : m % 2 ^ f.coins = k := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have high : m / 2 ^ f.coins % 2 = n / 2 ^ f.coins % 2 := by
    rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, Nat.zero_add, Nat.mod_mod]
  have bound : m < 2 ^ FPExtreme.coins f := by
    have : n / 2 ^ f.coins % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [size]
    rcases (by omega : n / 2 ^ f.coins % 2 = 0 ∨ n / 2 ^ f.coins % 2 = 1) with e | e <;> simp only [m, e] <;> omega
  by_cases nan2 : f.isNaN x = false ∧ f.isNaN y = false
  · -- The same bit selects the number.
    refine ⟨n % 2, ?_, ?_⟩
    · have : n % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [size]; omega
    · simp only [extremeRun, nan2.1, nan2.2, Bool.false_eq_true, ite_false, pick, Nat.mod_mod, Bool.and_comm (f.isZero y) (f.isZero x)]
  · refine ⟨m, bound, ?_⟩
    have nan : nanResult f (op.extra env f [x, y]) (ins x y) (m % 2 ^ f.coins) =
        nanResult f (op.extra env f [y, x]) (ins y x) (n % 2 ^ f.coins) := by rw [low]; exact nan
    simp only [ins] at nan
    cases nx : f.isNaN x <;> cases ny : f.isNaN y <;> simp only [nx, ny, not_true_eq_false, and_self] at nan2 <;>
      simp only [extremeRun, nx, ny, Bool.false_eq_true, ite_true, ite_false, nan, high]

theorem Flush.input_lt (m : Flush) {f : FPFormat} (h : f ∈ FPFormat.all) {x : Nat} (lt : x < 2 ^ f.width) :
    m.input f x < 2 ^ f.width := by
  cases s : f.subnormal x with
  | false => rw [Flush.input_other s]; exact lt
  | true =>
    by_cases on : m = .ieee
    · rw [on, Flush.input_ieee]; exact lt
    · rw [Flush.input_subnormal on s, Flush.zero]
      have z : ∀ f ∈ FPFormat.all, 0 < 2 ^ f.width ∧ 1 * 2 ^ (f.width - 1) < 2 ^ f.width := by decide
      have b : f.sign x < 2 := Nat.mod_lt _ (by decide)
      split
      · rcases (by omega : f.sign x = 0 ∨ f.sign x = 1) with e | e <;> rw [e]
        · rw [Nat.zero_mul]; exact (z f h).1
        · exact (z f h).2
      · exact (z f h).1

theorem extremeIn_exchange (env : FPEnv) (i o : Flush) {f : FPFormat} (h : f ∈ FPFormat.all) (op : FPExtreme) {x y : Nat}
    (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width) (n : Nat) :
    ∃ m, m < 2 ^ FPExtreme.coinsIn f ∧ extremeIn env i o op f x y m = extremeIn env i o op f y x n := by
  have pos : 0 < 2 ^ FPExtreme.coins f := Nat.two_pow_pos _
  have size : 2 ^ FPExtreme.coinsIn f = 2 ^ FPExtreme.coins f * 2 := Nat.pow_succ ..
  -- Join the bits of the operation and the bit of the output mode.
  have join : ∀ k, k < 2 ^ FPExtreme.coins f → ∃ m, m < 2 ^ FPExtreme.coinsIn f ∧ m % 2 ^ FPExtreme.coins f = k ∧
      m / 2 ^ FPExtreme.coins f % 2 = n / 2 ^ FPExtreme.coins f % 2 := by
    intro k lt
    have b : n / 2 ^ FPExtreme.coins f % 2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨k + 2 ^ FPExtreme.coins f * (n / 2 ^ FPExtreme.coins f % 2), ?_, ?_, ?_⟩
    · rw [size]
      rcases (by omega : n / 2 ^ FPExtreme.coins f % 2 = 0 ∨ n / 2 ^ FPExtreme.coins f % 2 = 1) with e | e <;> rw [e] <;> omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    · rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, Nat.zero_add, Nat.mod_mod]
  cases fl : env.flushed with
  | false =>
    obtain ⟨k, lt, e⟩ := extremeRun_exchange env h op hx hy n
    exact ⟨k, by rw [size]; omega, by simp only [extremeIn, fl, Bool.false_eq_true, ite_false, e]⟩
  | true =>
    obtain ⟨k, lt, e⟩ := extremeRun_exchange env h op (Flush.input_lt i h hx) (Flush.input_lt i h hy) n
    obtain ⟨m, lm, a, b⟩ := join k lt
    refine ⟨m, lm, ?_⟩
    simp only [extremeIn, fl, ite_true]
    rw [← extremeRun_mod env op f _ _ m, a, e, o.output_mod f _ (m / _), b, ← o.output_mod]

/-- `G_FADD` and `G_FMUL` in a denormal mode. -/
theorem modedRun_exchange (env : FPEnv) (i o : Flush) {f : FPFormat} (h : f ∈ FPFormat.all) {op : FPArithOp}
    (c : op.commutes = true) {x y : Nat} (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width) (z z' : Nat) {n : Nat}
    (hn : n < 2 ^ FPExtreme.coinsIn f) :
    ∃ m, m < 2 ^ FPExtreme.coinsIn f ∧ (FPModed.arith op).run env i o f x y z m = (FPModed.arith op).run env i o f y x z' n := by
  have lt : ∀ v, v < 2 ^ f.width → (if env.flushed then i.input f v else v) < 2 ^ f.width := by
    intro v l; split
    · exact i.input_lt h l
    · exact l
  have e : (FPModed.arith op).value f (if env.flushed then i.input f x else x) (if env.flushed then i.input f y else y)
      (if env.flushed then i.input f z else z) =
      (FPModed.arith op).value f (if env.flushed then i.input f y else y) (if env.flushed then i.input f x else x)
      (if env.flushed then i.input f z' else z') := by
    simp only [FPModed.value, FPModed.ins, FPModed.number, List.any_cons, List.any_nil, Bool.or_false]
    rw [Bool.or_comm, arith_comm h c (lt x hx) (lt y hy)]
  simp only [FPModed.run, e]
  split
  · exact ⟨n, hn, rfl⟩
  · obtain ⟨k, l, r⟩ := nanResult_exchange h (e := env.payloads (arithKey op f) [y, x]) (e' := env.payloads (arithKey op f) [x, y])
      (fun p => by simp only [FPEnv.payloads, commuted_comm (arithKey_commuted h c) y x])
      (fun _ => FPFormat.nans_exchange y x) (Nat.le_succ_of_le (f.nans_le x y)) (n % 2 ^ f.coins)
    refine ⟨k, Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by simp only [FPExtreme.coinsIn, FPExtreme.coins]; omega)), ?_⟩
    rw [Nat.mod_eq_of_lt l]
    exact r

/-- The factors of `G_FMA` in a denormal mode. -/
theorem modedFactors_exchange (env : FPEnv) (i o : Flush) {f : FPFormat} (h : f ∈ FPFormat.all) (x y z : Nat) {n : Nat}
    (hn : n < 2 ^ FPExtreme.coinsIn f) :
    ∃ m, m < 2 ^ FPExtreme.coinsIn f ∧ FPModed.fma.run env i o f x y z m = FPModed.fma.run env i o f y x z n := by
  have e : ∀ a b c, FPModed.fma.value f a b c = FPModed.fma.value f b a c := by
    intro a b c
    simp only [FPModed.value, FPModed.ins, FPModed.number, List.any_cons, List.any_nil, Bool.or_false]
    rw [Bool.or_left_comm, FPFormat.fused_comm]
  simp only [FPModed.run, e (if env.flushed then i.input f x else x)]
  split
  · exact ⟨n, hn, rfl⟩
  · obtain ⟨k, l, r⟩ := nanResult_exchange h (e := env.payloads ("G_FMA:" ++ f.name) [y, x, z])
      (e' := env.payloads ("G_FMA:" ++ f.name) [x, y, z])
      (fun p => by simp only [FPEnv.payloads, factors_comm (fmaKey_factor h) y x])
      (fun _ => FPFormat.factors_exchange y x z) (FPFormat.nans_three x y z) (n % 2 ^ f.coins)
    refine ⟨k, Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by simp only [FPExtreme.coinsIn, FPExtreme.coins]; omega)), ?_⟩
    rw [Nat.mod_eq_of_lt l]
    exact r

/-! ## One instruction -/

/-- The first two tests of `nnan` and `ninf` in the other order. -/
def exchangeTests : Expr w → Expr w
  | .requireBit a (.requireBit b e) => .requireBit b (.requireBit a e)
  | e => e

theorem exchangeTests_eval (e : Expr w) (s : Env) : (exchangeTests e).eval s = e.eval s := by
  unfold exchangeTests
  split
  · next a b e =>
    simp only [Expr.eval, requireBit]
    generalize a.eval s = p
    generalize b.eval s = q
    cases p <;> cases q <;> simp only [choose] <;> repeat' split
    all_goals first | rfl | contradiction
  · rfl

theorem exchangeTests_traps (e : Expr w) (s : Env) : (exchangeTests e).traps s = e.traps s := by
  unfold exchangeTests
  split
  · simp only [Expr.traps]
  · rfl

/-- The operands of a commutative operation, or the factors of `G_FMA`, in the other order. The third operand of an operation with
two operands is the first one again (`operationOf`). For the tests of the flags, the order of the first two tests. Other instructions
do not change. -/
def FPInst.exchange : FPInst → FPInst
  | .arith op f d a b => if op.commutes ∧ f ∈ FPFormat.all then .arith op f d b a else .arith op f d a b
  | .wide (.extreme op f) d a b c =>
    if c = a ∧ f ∈ FPFormat.all then .wide (.extreme op f) d b a b else .wide (.extreme op f) d a b c
  | .wide (.extremeIn i o op f) d a b c =>
    if c = a ∧ f ∈ FPFormat.all then .wide (.extremeIn i o op f) d b a b else .wide (.extremeIn i o op f) d a b c
  | .wide (.moded i o (.arith op) f) d a b c =>
    if c = a ∧ op.commutes ∧ f ∈ FPFormat.all then .wide (.moded i o (.arith op) f) d b a b
    else .wide (.moded i o (.arith op) f) d a b c
  | .wide (.fma f) d a b c => if f ∈ FPFormat.all then .wide (.fma f) d b a c else .wide (.fma f) d a b c
  | .wide (.moded i o .fma f) d a b c =>
    if f ∈ FPFormat.all then .wide (.moded i o .fma f) d b a c else .wide (.moded i o .fma f) d a b c
  | .base (.det ⟨w, d, e⟩) => .base (.det ⟨w, d, exchangeTests e⟩)
  | i => i

private theorem site₂ {w c : Nat} {run : Nat → Nat → Nat → Nat} {x y : Value w} (n : Nat)
    (h : ∀ a b : Nat, a < 2 ^ w → b < 2 ^ w → ∃ m, m < 2 ^ c ∧ run a b m = run b a (n % 2 ^ c)) :
    ∃ m, siteValue₂ w run (m % 2 ^ c) x y = siteValue₂ w run (n % 2 ^ c) y x := by
  cases x <;> cases y <;> try exact ⟨0, rfl⟩
  next a b =>
    obtain ⟨m, l, e⟩ := h a.toNat b.toNat a.isLt b.isLt
    exact ⟨m, by simp only [siteValue₂, Nat.mod_eq_of_lt l, e]⟩

private theorem site₃ {w c : Nat} {run : Nat → Nat → Nat → Nat → Nat} {x y : Value w} (n : Nat)
    (h : ∀ a b : Nat, a < 2 ^ w → b < 2 ^ w → ∃ m, m < 2 ^ c ∧ run a b a m = run b a b (n % 2 ^ c)) :
    ∃ m, siteValue₃ w run (m % 2 ^ c) x y x = siteValue₃ w run (n % 2 ^ c) y x y := by
  cases x <;> cases y <;> try exact ⟨0, rfl⟩
  next a b =>
    obtain ⟨m, l, e⟩ := h a.toNat b.toNat a.isLt b.isLt
    exact ⟨m, by simp only [siteValue₃, Nat.mod_eq_of_lt l, e]⟩

private theorem factors₃ {w c : Nat} {run : Nat → Nat → Nat → Nat → Nat} {x y z : Value w} (n : Nat)
    (h : ∀ a b d : Nat, ∃ m, m < 2 ^ c ∧ run a b d m = run b a d (n % 2 ^ c)) :
    ∃ m, siteValue₃ w run (m % 2 ^ c) x y z = siteValue₃ w run (n % 2 ^ c) y x z := by
  cases x <;> cases y <;> cases z <;> try exact ⟨0, rfl⟩
  next a b d =>
    obtain ⟨m, l, e⟩ := h a.toNat b.toNat d.toNat
    exact ⟨m, by simp only [siteValue₃, Nat.mod_eq_of_lt l, e]⟩

/-- **Exchange.** The instruction has each result of the instruction with exchanged operands, in each environment. No rewrite flag
is necessary. -/
theorem FPInst.exchange_run (env : FPEnv) (i : FPInst) (s : Regs) (n : Nat) :
    ∃ m, (i.compile env).run s m = (i.exchange.compile env).run s n := by
  have same : ∀ j : FPInst, ∃ m, (j.compile env).run s m = (j.compile env).run s n := fun _ => ⟨n, rfl⟩
  unfold FPInst.exchange
  split
  · next op f d a b =>
    split
    · next h =>
      obtain ⟨m, e⟩ := site₂ (x := s f.width a) (y := s f.width b) n fun x y hx hy =>
        arithRun_exchange env h.2 h.1 hx hy _
      exact ⟨m, congrArg (fun v => some (s.set f.width d v)) e⟩
    · exact same _
  · next op f d a b c =>
    split
    · next h =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨m, e⟩ := site₃ (run := (FPWide.extreme op f).run env) (x := s f.width c) (y := s f.width b) n fun x y hx hy =>
        extremeRun_exchange env h op hx hy _
      exact ⟨m, congrArg (fun v => some (s.set f.width d v)) e⟩
    · exact same _
  · next i o op f d a b c =>
    split
    · next h =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨m, e⟩ := site₃ (run := (FPWide.extremeIn i o op f).run env) (x := s f.width c) (y := s f.width b) n
        fun x y hx hy => extremeIn_exchange env i o h op hx hy _
      exact ⟨m, congrArg (fun v => some (s.set f.width d v)) e⟩
    · exact same _
  · next i o op f d a b c =>
    split
    · next h =>
      obtain ⟨rfl, k, h⟩ := h
      obtain ⟨m, e⟩ := site₃ (run := (FPWide.moded i o (.arith op) f).run env) (x := s f.width c) (y := s f.width b) n
        fun x y hx hy => modedRun_exchange env i o h k hx hy _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
      exact ⟨m, congrArg (fun v => some (s.set f.width d v)) e⟩
    · exact same _
  · next f d a b c =>
    split
    · next h =>
      obtain ⟨m, e⟩ := factors₃ (run := (FPWide.fma f).run env) (x := s f.width a) (y := s f.width b) (z := s f.width c) n
        fun x y z => fmaRun_exchange env h x y z _
      exact ⟨m, congrArg (fun v => some (s.set f.width d v)) e⟩
    · exact same _
  · next i o f d a b c =>
    split
    · next h =>
      obtain ⟨m, e⟩ := factors₃ (run := (FPWide.moded i o .fma f).run env) (x := s f.width a) (y := s f.width b) (z := s f.width c) n
        fun x y z => modedFactors_exchange env i o h x y z (Nat.mod_lt _ (Nat.two_pow_pos _))
      exact ⟨m, congrArg (fun v => some (s.set f.width d v)) e⟩
    · exact same _
  · next w d e =>
    refine ⟨n, ?_⟩
    simp only [FPInst.compile, ChoiceInst.run, Inst.exec, exchangeTests_eval, exchangeTests_traps]
  · exact same _

/-! ## The median -/

/-- The order of two operands has no effect on the minimum if one of them is a number. -/
theorem minimum_exchange {f : FPFormat} (h : f ∈ FPFormat.all) {x y : Nat} (hx : x < 2 ^ f.width) (hy : y < 2 ^ f.width)
    (one : f.isNaN x = false ∨ f.isNaN y = false) (p : Bool) :
    FPIntegral.minimum p f x y = FPIntegral.minimum p f y x := by
  have w : ∀ g ∈ FPFormat.all, 0 < g.width := by decide
  have c := FPFormat.pick_comm (w f h) hx hy false
  cases a : f.isNaN x <;> cases b : f.isNaN y <;> cases p <;> simp_all [FPIntegral.minimum]

/-- The first two operands of `G_AMDGPU_FMED3` can be exchanged if one of them is a number. If all three operands are NaNs, the
result has the payload of the first one, so this is false without the condition. -/
theorem median_exchange {f : FPFormat} (h : f ∈ FPFormat.all) (env : FPEnv) (i o : Flush) (m : AMDGPUFPMode) (n : Nat)
    {a b c : Value f.width}
    (one : (∃ v, a = .val v ∧ f.isNaN (i.input f v.toNat) = false) ∨ ∃ v, b = .val v ∧ f.isNaN (i.input f v.toNat) = false) :
    siteValue₃ f.width ((FPWide.integral i o (.med3 m) f).run env) n a b c =
      siteValue₃ f.width ((FPWide.integral i o (.med3 m) f).run env) n b a c := by
  have w : ∀ g ∈ FPFormat.all, 0 < g.width := by decide
  cases a <;> cases b <;> cases c <;> try rfl
  next x y z =>
    have hx := i.input_lt h x.isLt
    have hy := i.input_lt h y.isLt
    have one : f.isNaN (i.input f x.toNat) = false ∨ f.isNaN (i.input f y.toNat) = false := one.imp
      (fun ⟨_, e, k⟩ => by cases e; exact k) (fun ⟨_, e, k⟩ => by cases e; exact k)
    refine congrArg (fun v => Value.val (BitVec.ofNat f.width v))
      (?_ : FPIntegral.median m env.med3Number f _ _ _ = FPIntegral.median m env.med3Number f _ _ _)
    simp only [FPIntegral.median, Bool.or_comm (f.isNaN (i.input f x.toNat)) (f.isNaN (i.input f y.toNat)),
      minimum_exchange h hx hy one, FPFormat.pick_comm (w f h) hx hy]

end GMIR
