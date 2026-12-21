import GMIR

/-!
Division and remainder in complete programs (I04).

GMIR/Traps.lean says when a division is immediate undefined behavior. This file
gives the values of the four operations in integers, with the words of LangRef,
the limits of each condition, and whole programs. The theorems about values hold
for each width.
-/

namespace RegionDivisions
open GMIR Flags

variable {w : Nat}

def quotient (signed : Bool) (a b : Expr w) : Expr w := .division signed false false a b
def remainder (signed : Bool) (a b : Expr w) : Expr w := .division signed false true a b

/-! ## Values -/

section
variable (e : Env) {a b : Expr w} {x y : BitVec w} (ha : a.eval e = .val x) (hb : b.eval e = .val y)
include ha hb

/-- `G_UDIV` and `G_UREM`: the unsigned quotient is rounded down, and the remainder belongs to it. -/
theorem unsigned_values : ∃ q r, (quotient false a b).eval e = .val q ∧ (remainder false a b).eval e = .val r ∧
    q.toNat = x.toNat / y.toNat ∧ r.toNat = x.toNat % y.toNat :=
  ⟨x / y, x % y, by simp [quotient, Expr.eval, ha, hb, strict, divRem],
    by simp [remainder, Expr.eval, ha, hb, strict, divRem], BitVec.toNat_udiv, BitVec.toNat_umod⟩

/-- `G_SDIV` and `G_SREM`: if the instruction does not trap, the quotient is rounded toward zero (`Int.tdiv`),
    and the remainder has the sign of the dividend (`Int.tmod`). -/
theorem signed_values (run : (quotient true a b).traps e = false) :
    ∃ q r, (quotient true a b).eval e = .val q ∧ (remainder true a b).eval e = .val r ∧
      q.toInt = x.toInt.tdiv y.toInt ∧ r.toInt = x.toInt.tmod y.toInt := by
  refine ⟨x.sdiv y, x.srem y, by simp [quotient, Expr.eval, ha, hb, strict, divRem],
    by simp [remainder, Expr.eval, ha, hb, strict, divRem], ?_, BitVec.toInt_srem x y⟩
  apply BitVec.toInt_sdiv_of_ne_or_ne
  by_cases i : x = BitVec.intMin w
  · refine .inr fun ones => ?_
    rw [BitVec.neg_one_eq_allOnes] at ones
    have t := (sdiv_traps_iff e (a := a) (b := b) false false).2
      (.inr ⟨y, hb, .inr ⟨ones, .inr (by rw [ha, i])⟩⟩)
    rw [quotient] at run
    rw [t] at run
    exact absurd run (by decide)
  · exact .inl i

end

/-- The rule of `Int.tdiv` and `Int.tmod` for each sign: the remainder is less than the divisor, and it is zero or
    has the sign of the dividend. -/
theorem toward_zero (x y : Int) (h : y ≠ 0) :
    y * x.tdiv y + x.tmod y = x ∧ (x.tmod y).natAbs < y.natAbs ∧ (0 ≤ x → 0 ≤ x.tmod y) ∧ (x ≤ 0 → x.tmod y ≤ 0) := by
  refine ⟨Int.mul_tdiv_add_tmod x y, ?_, fun p => Int.tmod_nonneg y p, fun n => ?_⟩
  · rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.2 h)
  · have := Int.tmod_nonneg y (show 0 ≤ -x by omega)
    rw [Int.neg_tmod] at this
    omega

/-- A poison dividend alone gives a poison result and no trap. A poison divisor always traps. -/
theorem poison_operands (e : Env) (a b : Expr w) (signed rem : Bool) :
    (a.eval e = .poison → (Expr.division signed false rem a b).eval e = .poison) ∧
    (b.eval e = .poison → (Expr.division signed false rem a b).traps e = true) := by
  constructor
  · intro h; simp [Expr.eval, h, strict]
  · intro h; simp [Expr.traps, h]

/-- The division in the condition of `exact` traps only if the instruction does. No trap is hidden in it. -/
theorem exact_hides_no_trap (e : Env) (a b : Expr w) (signed : Bool) :
    (remainder signed a b).traps e = (quotient signed a b).traps e := rem_traps e signed _ _ _ _

/-! ## The limits of each condition -/

inductive Outcome | undefined | poison | value (n : Nat)
  deriving DecidableEq

def outcome (rem signed : Bool) (x y : Value w) : Outcome :=
  let e : Env := Regs.env (Regs.set (Regs.set (fun _ _ => .poison) w 0 x) w 1 y)
  let d : Expr w := .division signed false rem (.input 0) (.input 1)
  if d.traps e then .undefined else match d.eval e with
    | .poison => .poison
    | .val z => .value z.toNat

/-- B15 at 32 bits. Each of the four operations has the same exceptional operands for its sign. -/
theorem classification (rem : Bool) :
    outcome rem false (.val 5#32) (.val 0) = .undefined ∧ outcome rem true (.val 5#32) (.val 0) = .undefined ∧
    outcome rem false (.val 0#32) (.val 0) = .undefined ∧ outcome rem true (.val 0#32) (.val 0) = .undefined ∧
    outcome rem true (.val 0x80000000#32) (.val 0xffffffff) = .undefined ∧
    outcome rem false (.val 0x80000000#32) (.val 0xffffffff) = .value (if rem then 0x80000000 else 0) ∧
    outcome rem true (.val 0x80000001#32) (.val 0xffffffff) = .value (if rem then 0 else 0x7fffffff) ∧
    outcome rem false (.val 5#32) .poison = .undefined ∧ outcome rem true (.val 5#32) .poison = .undefined ∧
    outcome rem false (.poison : Value 32) (.val 3) = .poison ∧ outcome rem true (.poison : Value 32) (.val 3) = .poison ∧
    outcome rem false (.poison : Value 32) (.val 0xffffffff) = .poison ∧
    outcome rem true (.poison : Value 32) (.val 0xffffffff) = .undefined ∧
    outcome rem true (.poison : Value 32) (.val 0) = .undefined := by cases rem <;> decide +kernel

/-- At width one, 1 is the signed minimum and also minus one. Thus the only defined signed dividend is 0. -/
theorem one_bit (rem : Bool) :
    outcome rem true (.val 1#1) (.val 1) = .undefined ∧ outcome rem true (.val 0#1) (.val 1) = .value 0 ∧
    outcome rem false (.val 1#1) (.val 1) = .value (if rem then 0 else 1) := by cases rem <;> decide +kernel

/-- Signed rounding for each combination of signs: 7 and 2. The quotient is 3 or -3, never 4 or -4. -/
theorem rounding :
    [(7#8, 2#8), (-7#8, 2#8), (7#8, -2#8), (-7#8, -2#8)].map (fun p => outcome false true (.val p.1) (.val p.2)) =
      [.value 3, .value 253, .value 253, .value 3] ∧
    [(7#8, 2#8), (-7#8, 2#8), (7#8, -2#8), (-7#8, -2#8)].map (fun p => outcome true true (.val p.1) (.val p.2)) =
      [.value 1, .value 255, .value 1, .value 255] := by decide +kernel

/-! ## Whole programs -/

def inputs : List Inst := [⟨32, 0, .input firstLocation⟩, ⟨32, 1, .input (firstLocation + 1)⟩]
def program (rest : List Inst) (r : Nat) : Program := ⟨[⟨inputs ++ rest, .ret "ret" [(32, r)]⟩], rfl⟩
def entry (x y : Nat) : Regs := entryRegs [(32, firstLocation, x), (32, firstLocation + 1, y)]
def x : Expr 32 := .input 0
def y : Expr 32 := .input 1

/-- B16: a division that the source does not run. The result has no use, and the division can still be undefined. -/
theorem introduce_unused (signed rem : Bool) :
    ¬ (program [] 0).Refines (program [⟨32, 2, .division signed false rem x y⟩] 0) := by
  cases signed <;> cases rem <;>
    exact Program.not_refines_of_refutes (z := entry 5 0) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-- B16: signed overflow is the only reason here. The unsigned remainder is defined on this input. -/
theorem introduce_signed : ¬ (program [⟨32, 2, remainder false x y⟩] 2).Refines (program [⟨32, 2, remainder true x y⟩] 2) :=
  Program.not_refines_of_refutes (z := entry 0x80000000 0xffffffff) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-- B18: `exact` adds a condition, also if the division does not trap. -/
theorem introduce_exact : ¬ (program [⟨32, 2, quotient true x y⟩] 2).Refines (program [⟨32, 2, sdivExact x y⟩] 2) :=
  Program.not_refines_of_refutes (z := entry 5 3) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-- B20: an arithmetic shift rounds down, and a signed division rounds toward zero. -/
theorem shift_is_no_division :
    ¬ (program [⟨32, 2, quotient true x (.lit 4)⟩] 2).Refines (program [⟨32, 2, .ashr x (.lit 2 : Expr 32)⟩] 2) :=
  Program.not_refines_of_refutes (z := entry 0xffffffff 0) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-- B20: a mask is the unsigned remainder and not the signed one. -/
theorem mask_is_no_remainder :
    ¬ (program [⟨32, 2, remainder true x (.lit 4)⟩] 2).Refines (program [⟨32, 2, .bin .and x (.lit 3)⟩] 2) :=
  Program.not_refines_of_refutes (z := entry 0xffffffff 0) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-! ## The local form -/

/-- A plain statement about a division that can trap says something about inputs where nothing is defined:
    `x / 0` is 0 in `Expr.eval`, so 0 would "refine" it. `guardRule` says nothing there, and it forbids a new trap. -/
theorem guard_forbids_a_new_trap :
    ¬ (guardRule [] [.cmp .ne (.input 1) (.lit (0 : BitVec 32))] ⟨[32, 32], .always, []⟩).Valid := by
  rw [guardRule_valid]
  intro v
  have t := (v (entryRegs []).env (entryRegs []).env_sound rfl (fun _ m => by cases m)).1 _ (.head _)
  revert t
  decide +kernel

end RegionDivisions

#print axioms GMIR.udiv_traps_iff
#print axioms GMIR.sdiv_traps_iff
#print axioms GMIR.rem_traps
#print axioms GMIR.Expr.runs_iff
#print axioms GMIR.execInsts_conds
#print axioms GMIR.guardRule_valid
#print axioms GMIR.InstsSim.traps
#print axioms GMIR.InstsSim.safeOnly
#print axioms RegionDivisions.unsigned_values
#print axioms RegionDivisions.signed_values
#print axioms RegionDivisions.toward_zero
#print axioms RegionDivisions.poison_operands
#print axioms RegionDivisions.exact_hides_no_trap
#print axioms RegionDivisions.classification
#print axioms RegionDivisions.one_bit
#print axioms RegionDivisions.rounding
#print axioms RegionDivisions.introduce_unused
#print axioms RegionDivisions.introduce_signed
#print axioms RegionDivisions.introduce_exact
#print axioms RegionDivisions.shift_is_no_division
#print axioms RegionDivisions.mask_is_no_remainder
#print axioms RegionDivisions.guard_forbids_a_new_trap
