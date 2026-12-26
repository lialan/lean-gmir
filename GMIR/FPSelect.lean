import GMIR.FPProgram
import GMIR.FPExact

/-! A lane of a binary32 comparison against a constant in the default environment.
The comparison precedes the select. Flipping either zero operand of the select
or flipping its zero result gives exactly the same choices at this boundary.
No flag is transferred to the comparison, the maximum or the observer. -/
namespace GMIR.FPSelect
open FPFormat

inductive Lane where
  | maximum (c : BitVec 32)
  | select (c : BitVec 32) (mask : Nat) (nsz : Bool)

def run (env : FPEnv) (x : BitVec 32) (n : Nat) : Lane → Nat
  | .maximum c => extremeRun env .maximum single x.toNat c.toNat n
  | .select c p loose =>
    let v := if FPBits.orderBit x c &&& p != 0 then c.toNat else x.toNat
    if loose then flipRun single v n else v

/-- Both operations propagate a poison input through the comparison or maximum.
Each output lane depends on just its own input and has independent choice bits. -/
def eval (env : FPEnv) (x : Value 32) (n : Nat) (op : Lane) : Value 32 :=
  match x with
  | .poison => .poison
  | .val v => .val (BitVec.ofNat 32 (run env v n op))

def Refines (a b : Lane) : Prop :=
  ∀ env x n, ∃ m, eval env x m a = eval env x n b

theorem refl (a : Lane) : Refines a a := fun _ _ n => ⟨n, rfl⟩

theorem mismatch {a b : Lane} (x : BitVec 32) (n : Nat)
    (h : ∀ m, eval .none (.val x) m a ≠ eval .none (.val x) n b) : ¬ Refines a b := by
  intro claim
  obtain ⟨m, e⟩ := claim .none (.val x) n
  exact h m e

private theorem numbers (x c : BitVec 32) (p : Nat)
    (hp : p = 4 ∧ c.toNat ≠ 0 ∨ p = 5 ∧ c.toNat ≠ 2147483648)
    (nx : 2 < FPBits.classBit x) (nc : 2 < FPBits.classBit c) :
    single.pick true x.toNat c.toNat =
      if FPBits.orderBit x c &&& p != 0 then c.toNat else x.toNat := by
  rw [FPBits.order_key (by decide) _ _ nx nc]
  have hx := x.isLt
  have hc := c.isLt
  split <;> try split
  all_goals rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩
  all_goals
    simp only [FPFormat.pick, FPFormat.place, FPFormat.sign, single, FPBits.key, FPBits.magnitude,
      BitVec.msb_eq_decide, decide_eq_true_eq, Nat.reduceSub, Nat.reducePow, ite_true, Nat.reduceAnd,
      bne_iff_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, not_true_eq_false, ite_false] at *
    all_goals grind

theorem keep (c : BitVec 32) (p : Nat) (nc : single.isNaN c.toNat = false)
    (hp : p = 4 ∧ c.toNat ≠ 0 ∨ p = 5 ∧ c.toNat ≠ 2147483648) :
    Refines (.maximum c) (.select c p false) := by
  intro env v n
  cases v with
  | poison => exact ⟨0, rfl⟩
  | val x =>
    suffices ∃ m, run env x m (.maximum c) = run env x n (.select c p false) by
      obtain ⟨m, e⟩ := this
      exact ⟨m, by simp only [eval, e]⟩
    have cn := nc
    rw [isNaN_class, ← classBit_single, decide_eq_false_iff_not] at cn
    cases hx : single.isNaN x.toNat with
    | false =>
      have xn := hx
      rw [isNaN_class, ← classBit_single, decide_eq_false_iff_not] at xn
      exact ⟨0, (extremeRun_numbers env .maximum _ hx nc (by intro h; contradiction) 0).trans
        (numbers x c p hp (by omega) (by omega))⟩
    | true =>
      have xn := hx
      rw [isNaN_class, ← classBit_single, decide_eq_true_eq] at xn
      have nan : FPExtreme.maximum.toNaN single x.toNat c.toNat :=
        Or.inr (Or.inl ⟨hx, nc, Or.inl rfl⟩)
      have allowed : NaNAllowed single (FPExtreme.maximum.extra env single [x.toNat, c.toNat])
          (single.nans [x.toNat, c.toNat]) x.toNat := by
        have mem : (single.quietBit x.toNat, single.payload x.toNat) ∈ single.nans [x.toNat, c.toNat] :=
          by simp [nans, hx]
        have a := NaNAllowed.unchanged (extra := FPExtreme.maximum.extra env single [x.toNat, c.toNat])
          (f := single) (show single.sign x.toNat < 2 from Nat.mod_lt _ (by decide)) mem fun q r => by
            have d := Nat.div_add_mod (single.fraction x.toNat) (2 ^ (single.frac - 1))
            change _ * single.quietBit x.toNat + single.payload x.toNat = _ at d
            rw [q, r, Nat.mul_zero, Nat.zero_add] at d
            simp [isNaN, ← d] at hx
        rwa [nan_fields (f := single) (by decide) x.isLt hx] at a
      obtain ⟨m, _, e⟩ := (extremeRun_nan_iff (env := env) (by decide) nan).2 allowed
      refine ⟨m, ?_⟩
      rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [run, e, FPBits.orderBit, xn]

end GMIR.FPSelect
