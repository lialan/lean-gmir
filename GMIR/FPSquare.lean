import GMIR.FPProgram
import GMIR.FPRound

/-!
Bounds for a rounded square plus the same operand. The two instructions share
one input reading. The product and the sum round and may flush independently.
-/

namespace GMIR.FPSquare
open FPFormat
local notation "U" => (2 ^ 149 : Nat)
local notation "S" => (2 ^ 31 : Nat)
local notation "I" => 0x7f800000

private theorem member : single ∈ all := by decide

-- (x - 1/2)^2 ≥ 0, in units of the least subnormal.
private theorem square (x : Nat) : 2 * (x * U) ≤ 2 * (x * x) + U * (U / 2) := by
  by_cases h : x ≤ U / 2
  · have a := Nat.mul_le_mul_right (U / 2 - x) h
    rw [Nat.mul_sub, Nat.mul_sub] at a
    have b := Nat.mul_le_mul_left x h
    have c := Nat.mul_le_mul_right (U / 2) h
    omega
  · have a := Nat.mul_le_mul_right (x - U / 2) (Nat.le_of_not_le h)
    rw [Nat.mul_sub, Nat.mul_sub] at a
    have b := Nat.mul_le_mul_left x (Nat.le_of_not_le h)
    have c := Nat.mul_le_mul_right (U / 2) (Nat.le_of_not_le h)
    omega

-- Compare the rounded product with the representable magnitude of x itself.
private theorem nearest (x : Nat) :
    single.units x ≤ single.magUnits (single.roundBits false (single.units x * single.units x) single.one) + U / 2 := by
  have h := single.round_nearest false (a := single.units x * single.units x) (b := single.one)
    (by decide) (x % 2 ^ (single.width - 1))
  rw [← units_mag member x] at h
  unfold dist at h
  have := square (single.units x)
  generalize single.magUnits (single.roundBits false (single.units x * single.units x) single.one) = y at *
  change y * U - _ + (_ - y * U) ≤ single.units x * U - _ + (_ - single.units x * U) at h
  omega

private theorem magnitude {p : Nat} (hp : p < S) : single.units p = single.magUnits p := by
  rw [units_mag member, Nat.mod_eq_of_lt (show p < 2 ^ (single.width - 1) from hp)]

private theorem tiny {p : Nat} (h : single.subnormal p) : single.units p < (2 ^ 23 : Nat) := by
  simp only [subnormal, Bool.and_eq_true, beq_iff_eq] at h
  have e := h.1
  rw [units, ite_eq_left e]
  exact Nat.mod_lt _ (by decide)

private def read (env : FPEnv) (i : Flush) (x : Nat) :=
  if env.flushed then i.input single x else x

private theorem read_nan (env : FPEnv) (i : Flush) (x : Nat) :
    single.isNaN (read env i x) = single.isNaN x := by
  unfold read
  split
  · exact (i.input_nan member x).1
  · rfl

private theorem flush_nonneg (env : FPEnv) (i o : Flush) (n : Nat) {p : Nat} (hp : p < S) :
    o.output single p n < S ∧ (read env i (o.output single p n) = p ∨
      read env i (o.output single p n) = 0 ∧ single.units p < (2 ^ 23 : Nat)) := by
  have s : single.sign p = 0 := by rw [sign, Nat.div_eq_of_lt (show p < 2 ^ (single.width - 1) from hp)]
  have zero : ∀ m : Flush, m.zero single p = 0 := by intro m; simp [Flush.zero, s]
  unfold Flush.output
  split
  · next h =>
    rw [zero]
    exact ⟨by decide, .inr ⟨by simp [read, Flush.input, show single.subnormal 0 = false by decide], tiny h.2.1⟩⟩
  · refine ⟨hp, ?_⟩
    unfold read Flush.input
    split
    · split
      · next h => exact .inr ⟨zero _, tiny h.2⟩
      · exact .inl rfl
    · exact .inl rfl

private def Bound (x p : Nat) : Prop :=
  p = I ∨ p < I ∧ single.units x ≤ single.units p + U / 2 + (2 ^ 23 : Nat)

private theorem product (env : FPEnv) (i o : Flush) (x n : Nat) :
    let p := FPModed.run env i o (.arith .mul) single x x x n
    p < 2 ^ 32 ∧ (single.isNaN p = true ∨ Bound (read env i x) (read env i p)) := by
  simp only [FPModed.run]
  have eq : (if env.flushed then i.input single x else x) = read env i x := rfl
  rw [eq]
  generalize he : FPModed.value (.arith .mul) single (read env i x) (read env i x) (read env i x) = v
  cases v with
  | none =>
    have h := nanResult_isNaN member (env.payloads (arithKey .mul single) [x, x]) [x, x] (n % 2 ^ single.coins)
    exact ⟨h.2, .inl h.1⟩
  | some v =>
    dsimp only
    have cases' : v = I ∨ (v < I ∧ single.units (read env i x) ≤ single.units v + U / 2) := by
      generalize read env i x = a at *
      simp only [FPModed.value, FPModed.number, arith] at he
      have s : (single.sign a + single.sign a) % 2 = 0 := by omega
      rw [s] at he
      split at he
      · cases he
      split at he
      · cases he
      split at he
      · cases he; exact .inl rfl
      cases he
      rw [roundSign_eq single (by decide), round_eq]
      change let y := single.roundBits false (single.units a * single.units a) single.one
             0 + min y I = I ∨ 0 + min y I < I ∧ single.units a ≤ single.units (0 + min y I) + U / 2
      simp only [Nat.zero_add]
      have hn := nearest a
      generalize single.roundBits false (single.units a * single.units a) single.one = y at *
      by_cases h : y < I
      · rw [Nat.min_eq_left (by omega), magnitude (p := y) (by omega)]
        exact .inr ⟨h, hn⟩
      · exact .inl (Nat.min_eq_right (by omega))
    obtain ⟨lt, r⟩ := flush_nonneg env i o (n / 2 ^ FPExtreme.coins single) (p := v) (by omega)
    refine ⟨by omega, .inr ?_⟩
    unfold Bound
    rcases r with e | ⟨e, t⟩
    · rw [e]; omega
    · rw [e]
      have : single.units I ≥ (2 ^ 23 : Nat) := by decide
      rcases cases' with rfl | h
      · omega
      · exact .inr ⟨by decide, by omega⟩

/-- A negative finite value with magnitude at least one. -/
def excluded (k : Nat) : Prop :=
  S ≤ k ∧ k < S + I ∧ U ≤ single.magUnits (k - S)

instance (k : Nat) : Decidable (excluded k) := by unfold excluded; infer_instance

private theorem sum_round (s a k : Nat) (hs : s < 2) (h : s ≠ 0 → a ≤ U / 2 + (2 ^ 23 : Nat))
    (hk : excluded k) : single.roundSign s a 1 < 2 ^ 32 ∧ single.roundSign s a 1 ≠ k := by
  obtain ⟨lo, hi, mag⟩ := hk
  rw [roundSign_eq single hs, round_eq]
  have n := single.round_nearest (s == 1) (a := a) (b := 1) (by decide) 0x3f000000
  rw [show single.magUnits 0x3f000000 = U / 2 by decide] at n
  generalize single.roundBits (s == 1) a 1 = r at *
  change (if (s == 1) then S else 0) + min r I < 2 ^ 32 ∧ (if (s == 1) then S else 0) + min r I ≠ k
  split
  · next eq =>
    refine ⟨by omega, fun e => ?_⟩
    simp only [beq_iff_eq] at eq
    have ha := h (by omega)
    rw [show k - S = r by omega] at mag
    unfold dist at n
    omega
  · omega

private theorem sum_bound (x p v k : Nat) (b : Bound x p) (hk : excluded k)
    (e : single.sum p (single.sign x) x = some v) : v < 2 ^ 32 ∧ v ≠ k := by
  have hs : single.sign x < 2 := Nat.mod_lt _ (by decide)
  have hp : single.sign p = 0 := by
    rw [sign, Nat.div_eq_of_lt (show p < 2 ^ (single.width - 1) by unfold Bound at b; change p < S; omega)]
  unfold sum at e
  split at e
  · split at e
    · cases e
    · cases e; unfold Bound at b; unfold excluded at hk; omega
  split at e
  · cases e
    change single.sign x * S + I < 2 ^ 32 ∧ single.sign x * S + I ≠ k
    unfold excluded at hk; omega
  rcases b with rfl | ⟨_, b⟩
  · contradiction
  rw [hp] at e
  split at e
  · next h =>
    cases e
    exact sum_round _ _ _ hs (by omega) hk
  split at e
  · cases e; unfold excluded at hk; omega
  split at e
  · cases e; exact sum_round _ _ _ (by decide) (by omega) hk
  · cases e; exact sum_round _ _ _ hs (by omega) hk

private theorem nan_ne {v k : Nat} (n : single.isNaN v = true) (hk : excluded k) : v ≠ k := by
  simp only [isNaN, Bool.and_eq_true, beq_iff_eq, exponent, FPFormat.top, single, Nat.reduceSub, Nat.reducePow] at n
  unfold excluded at hk
  omega

theorem moded (env : FPEnv) (i o : Flush) (x n m k : Nat) (hk : excluded k) :
    let p := BitVec.ofNat 32 (FPModed.run env i o (.arith .mul) single x x x n)
    (BitVec.ofNat 32 (FPModed.run env i o (.arith .add) single p.toNat x x m)).toNat ≠ k := by
  have hp := product env i o x n
  generalize FPModed.run env i o (.arith .mul) single x x x n = p at *
  dsimp only at hp ⊢
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.1]
  unfold FPModed.run
  dsimp only
  have eq : ∀ y, (if env.flushed then i.input single y else y) = read env i y := fun _ => rfl
  rw [eq, eq]
  split
  · next v e =>
    simp only [FPModed.value, FPModed.ins, FPModed.number, List.any_cons, List.any_nil, Bool.or_false] at e
    split at e
    · cases e
    next no =>
      have b := hp.2.resolve_left (fun h => no (by simp [read_nan, h]))
      obtain ⟨lt, ne⟩ := sum_bound _ _ _ _ b hk e
      unfold Flush.output
      split
      · unfold Flush.zero
        have : single.sign v < 2 := Nat.mod_lt _ (by decide)
        have hn : single.magUnits 0 = 0 := by decide
        unfold excluded at hk
        change ((if o = .preserveSign then single.sign v * S else 0) % 2 ^ 32) ≠ k
        split <;> intro h <;> have : k = S := by omega
        all_goals rw [this, Nat.sub_self, hn] at hk; omega
      · rw [Nat.mod_eq_of_lt lt]; exact ne
  · have h := nanResult_isNaN member (env.payloads (arithKey .add single) [p, x]) [p, x] (m % 2 ^ single.coins)
    apply nan_ne _ hk
    exact (congrArg single.isNaN (Nat.mod_eq_of_lt h.2)).trans h.1

theorem gradual (env : FPEnv) (x n m k : Nat) (hk : excluded k) :
    let p := BitVec.ofNat 32 (arithRun env .mul single x x (n % 2 ^ single.coins))
    (BitVec.ofNat 32 (arithRun env .add single p.toNat x (m % 2 ^ single.coins))).toNat ≠ k := by
  have h := moded env .ieee .ieee x n m k hk
  simp only [FPModed.run_arith] at h
  exact h

open RegionCore

/-- A separating observation at position k. Both executions must return a defined value there. -/
def separates (k : Nat) (a b : Step Config Obs) : Prop :=
  match a, b with
  | .done o, .done t => match o.values[k]?, t.values[k]? with
    | some ⟨_, _, .val x⟩, some ⟨_, _, .val y⟩ => x.toNat ≠ y.toNat
    | _, _ => False
  | _, _ => False

private theorem separated {a b : Obs} {k : Nat} (h : separates k (.done a) (.done b)) : ¬ ObsRefines a b := by
  rintro ⟨_, all⟩
  unfold separates at h
  dsimp only at h
  generalize a.values = xs, b.values = ys at *
  induction k generalizing xs ys with
  | zero =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases ys with
      | nil => cases all
      | cons y ys =>
        obtain ⟨⟨_, e, r⟩, _⟩ := all
        obtain ⟨w, l, v⟩ := x
        obtain ⟨w', l', v'⟩ := y
        cases e
        cases v <;> cases v' <;> try cases h
        cases (show _ = _ from r)
        exact h rfl
  | succ k ih =>
    cases xs <;> cases ys <;> try cases h
    all_goals try contradiction
    exact ih _ _ h all.2

/-- Check one actual target execution against every source choice list.
    Definitional reduction of both programs ties the bound to the returned register. -/
theorem refutedOn {old new : FPProgram} (z : Regs) (coins : List (List Nat)) (k : Nat)
    {A : Regs → Prop} (legal : A z)
    (h : ∀ env ns, separates k ((old.at env).next ns (Program.init z))
                              ((new.at env).follow coins (Program.init z))) : old.RefutedOn new A := by
  intro env _
  generalize ht : (new.at env).follow coins (Program.init z) = t
  have sep := h env
  simp only [ht] at sep
  cases t with
  | undef | next =>
    have bad := sep []
    cases e : (old.at env).next [] (Program.init z) <;> rw [e] at bad <;> cases bad
  | done o =>
    refine ChoiceProgram.not_refinesOn_of_allDone (z := z) (n := 1) (t := .ret [] o) legal ?_
      (ChoiceProgram.follow_done ht)
    have each : ∀ r, (old.at env).StepTo (Program.init z) r → separates k r (.done o) := by
      rintro r (⟨_, rfl⟩ | ⟨b, m, get, run, rfl⟩)
      · rename_i get
        have no := sep []
        rw [ChoiceProgram.next, get] at no
        cases no
      · obtain ⟨ns, rfl⟩ := runs_iff.mp run
        have yes := sep ns
        rw [ChoiceProgram.next, get] at yes
        exact yes
    exact ⟨each _, fun _ run allow => separated (each _ run) allow.2, fun _ run => (each _ run).elim⟩

theorem refuted {old new : FPProgram} (z : Regs) (coins : List (List Nat)) (k : Nat)
    (h : ∀ env ns, separates k ((old.at env).next ns (Program.init z))
                              ((new.at env).follow coins (Program.init z))) : old.Refuted new :=
  refutedOn z coins k (A := fun _ => True) trivial h

end GMIR.FPSquare
