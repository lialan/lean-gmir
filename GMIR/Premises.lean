import GMIR.Quote

/-!
The premises of a claim can contradict each other. The claim is then true and says nothing. This file states that an
input with defined values satisfies the premises of a rule, and it has the two proofs: one assignment, or a contradiction
of some facts. A fact usually permits poison, so poison inputs are not an answer.
-/

namespace GMIR

/-- An input with defined values satisfies all facts. -/
def Rule.Possible (r : Rule) : Prop :=
  ∃ e : Env, e.Sound ∧ r.guard.holds e = true ∧ ∀ p ∈ r.inputs.zipIdx, e.read p.1 p.2 ≠ .poison

/-- The inputs have these values, and each bit is known. -/
def exactEnv (xs : List Nat) : Env :=
  ⟨fun w i => .val (BitVec.ofNat w (xs.getD i 0)),
   fun w i => ⟨~~~(BitVec.ofNat w (xs.getD i 0)), BitVec.ofNat w (xs.getD i 0)⟩⟩

theorem Rule.possible_of_values (r : Rule) (xs : List Nat) (h : r.guard.holds (exactEnv xs) = true) : r.Possible :=
  ⟨exactEnv xs, fun w i => by simp [exactEnv, Facts.Contains], h, fun _ _ => by simp [exactEnv]⟩

/-! ## Facts as bounds of natural numbers -/

def Env.num (e : Env) (w i : Nat) : Nat :=
  match e.read w i with
  | .val x => x.toNat
  | .poison => 0

def signedOf (w n : Nat) : Int := if 2 * n < 2 ^ w then n else n - 2 ^ w

/-- A consequence of the fact for the number of a defined value. -/
def ValueFact.bounds (n : Nat) : ValueFact w → Prop
  | .signBits c => -(2 ^ (w - c) : Nat) ≤ signedOf w n ∧ signedOf w n < (2 ^ (w - c) : Nat)
  | .nonzero => n ≠ 0
  | .signBit negative => if negative then 2 ^ w ≤ 2 * n else 2 * n < 2 ^ w
  | .fpClasses mask =>
    let f := if w == 16 then 10 else if w == 32 then 23 else 52
    let inf := 2 ^ (w - 1) - 2 ^ f
    let m := n % 2 ^ (w - 1)
    let plus := 2 * n < 2 ^ w
    (mask % 4 ≠ 0 ∧ inf < m) ∨ (mask &&& 4 ≠ 0 ∧ m = inf ∧ ¬plus) ∨ (mask &&& 512 ≠ 0 ∧ m = inf ∧ plus) ∨
    (mask &&& 32 ≠ 0 ∧ m = 0 ∧ ¬plus) ∨ (mask &&& 64 ≠ 0 ∧ m = 0 ∧ plus) ∨
    (mask &&& 16 ≠ 0 ∧ 0 < m ∧ m < 2 ^ f ∧ ¬plus) ∨ (mask &&& 128 ≠ 0 ∧ 0 < m ∧ m < 2 ^ f ∧ plus) ∨
    (mask &&& 8 ≠ 0 ∧ 2 ^ f ≤ m ∧ m < inf ∧ ¬plus) ∨ (mask &&& 256 ≠ 0 ∧ 2 ^ f ≤ m ∧ m < inf ∧ plus)
  | .range signed lo hi =>
    if signed then lo.toInt ≤ signedOf w n ∧ signedOf w n ≤ hi.toInt else lo.toNat ≤ n ∧ n ≤ hi.toNat
  | .intervals pairs => pairs.foldr (fun p rest =>
      (if p.1.toNat < p.2.toNat then p.1.toNat ≤ n ∧ n < p.2.toNat else p.1.toNat ≤ n ∨ n < p.2.toNat) ∨ rest) False
  | .powerOfTwo => n ≠ 0
  | .aligned mask => 2 ^ (mask.toNat.log2 + 1) = mask.toNat + 1 → n % (mask.toNat + 1) = 0

theorem toInt_signed (x : BitVec w) : x.toInt = signedOf w x.toNat := by
  simp only [BitVec.toInt_eq_toNat_cond, signedOf]
  split <;> simp

theorem signBits_bounds (x : BitVec w) (c : Nat) (h : (x.setWidth (w + 1 - c)).signExtend w = x) :
    -(2 ^ (w - c) : Nat) ≤ x.toInt ∧ x.toInt < (2 ^ (w - c) : Nat) := by
  have low := BitVec.le_toInt x
  have high := BitVec.toInt_lt (x := x)
  by_cases hc : c = 0
  · subst hc
    have : ((2 ^ (w - 1) : Nat) : Int) ≤ ((2 ^ (w - 0) : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    push_cast at *
    omega
  · have e : x.toInt = (x.setWidth (w + 1 - c)).toInt := by
      conv => lhs; rw [← h]
      exact BitVec.toInt_signExtend_of_le (by omega)
    have low := BitVec.le_toInt (x.setWidth (w + 1 - c))
    have high := BitVec.toInt_lt (x := x.setWidth (w + 1 - c))
    rw [show w + 1 - c - 1 = w - c by omega] at low high
    rw [e]
    push_cast at *
    omega

theorem ValueFact.bounds_of_test (f : ValueFact w) (x : BitVec w) (h : f.test x = true) : f.bounds x.toNat := by
  cases f with
  | signBits c =>
    simp only [ValueFact.test, beq_iff_eq] at h
    simp only [ValueFact.bounds, ← toInt_signed]
    exact signBits_bounds x c h
  | nonzero =>
    simp only [ValueFact.test, bne_iff_ne, ne_eq] at h
    simpa [ValueFact.bounds, ← BitVec.toNat_inj] using h
  | signBit negative =>
    simp only [ValueFact.test, beq_iff_eq] at h
    subst h
    have := x.isLt
    simp only [ValueFact.bounds, BitVec.msb_eq_decide, decide_eq_true_eq]
    cases w with
    | zero => simp at this; simp [this]
    | succ w => simp only [Nat.add_sub_cancel, Nat.pow_succ] at *; split <;> omega
  | fpClasses mask =>
    simp only [ValueFact.test, bne_iff_ne, ne_eq, FPBits.classBit, FPBits.magnitude, BitVec.msb_eq_decide,
      decide_eq_true_eq] at h
    simp only [ValueFact.bounds]
    have key : ∀ b k : Nat, b = 2 ^ k → ¬(b &&& mask) = 0 → mask &&& b ≠ 0 := fun b _ _ h => by
      rwa [Nat.and_comm] at h
    have low : ∀ b : Nat, b = 1 ∨ b = 2 → ¬(b &&& mask) = 0 → mask % 4 ≠ 0 := by
      intro b hb h hm
      apply h
      have : b &&& mask = b &&& (mask % 4) := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_assoc, Nat.and_comm b mask,
          Nat.and_assoc]
        rcases hb with rfl | rfl <;> rfl
      rw [this, hm, Nat.and_zero]
    have sign : 2 ^ (w - 1) ≤ x.toNat ↔ ¬2 * x.toNat < 2 ^ w := by
      have := x.isLt
      clear h key low
      cases w with
      | zero => simp at this; simp [this]
      | succ w => rw [Nat.add_sub_cancel, Nat.pow_succ]; omega
    simp only [sign] at h
    generalize 2 ^ (w - 1) - 2 ^ (if (w == 16) = true then 10 else if (w == 32) = true then 23 else 52) = inf at *
    generalize 2 ^ (if (w == 16) = true then 10 else if (w == 32) = true then 23 else 52) = unit at *
    clear sign
    generalize 2 ^ (w - 1) = half at *
    generalize x.getLsbD _ = quiet at h
    split at h
    · left
      rename_i big
      refine ⟨?_, by omega⟩
      split at h
      · exact low 2 (.inr rfl) h
      · exact low 1 (.inl rfl) h
    · repeat' split at h
      all_goals simp only [beq_iff_eq, Classical.not_not] at *
      all_goals first
        | exact .inr (.inl ⟨key 4 2 rfl h, by omega, by omega⟩)
        | exact .inr (.inr (.inl ⟨key 512 9 rfl h, by omega, by omega⟩))
        | exact .inr (.inr (.inr (.inl ⟨key 32 5 rfl h, by omega, by omega⟩)))
        | exact .inr (.inr (.inr (.inr (.inl ⟨key 64 6 rfl h, by omega, by omega⟩))))
        | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨key 16 4 rfl h, by omega, by omega, by omega⟩)))))
        | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨key 128 7 rfl h, by omega, by omega, by omega⟩))))))
        | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨key 8 3 rfl h, by omega, by omega, by omega⟩)))))))
        | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨key 256 8 rfl h, by omega, by omega, by omega⟩)))))))
  | range signed lo hi =>
    cases signed <;>
      simpa [ValueFact.test, ValueFact.bounds, BitVec.sle_iff_toInt_le, BitVec.ule_iff_toNat_le, ← toInt_signed] using h
  | intervals pairs =>
    simp only [ValueFact.test, List.any_eq_true] at h
    obtain ⟨p, hp, h⟩ := h
    simp only [ValueFact.bounds]
    induction pairs with
    | nil => cases hp
    | cons q qs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hp
      · left
        simp only [BitVec.ult, BitVec.ule] at h
        split at h <;> rename_i lt <;> simp only [decide_eq_true_eq] at lt <;> simp_all
        omega
      · exact .inr (ih hp)
  | powerOfTwo =>
    simp only [ValueFact.test, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simpa [ValueFact.bounds, ← BitVec.toNat_inj] using h.1
  | aligned mask =>
    simp only [ValueFact.test, beq_iff_eq] at h
    intro hm
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (0 : BitVec w).toNat = 0 by simp] at h
    have e : mask.toNat = 2 ^ (mask.toNat.log2 + 1) - 1 := by omega
    rw [← hm, ← Nat.and_two_pow_sub_one_eq_mod, ← e, h]

/-- The bits that a fact fixes: zeros and ones. -/
def Guard.fixed : Guard → Option (Nat × Nat × Nat × Nat)
  | .knownBits w i z o => some (w, i, z.toNat, o.toNat)
  | .required w i m => some (w, i, m.toNat, 0)
  | .zero w i => some (w, i, 2 ^ w - 1, 0)
  | .ones w i => some (w, i, 0, 2 ^ w - 1)
  | .fact w i (.aligned m) => some (w, i, m.toNat, 0)
  | _ => none

/-- The facts of one input. `none` for a fact of two inputs, which has no bounds here except `ult`. -/
def Guard.reads : Guard → List (Nat × Nat)
  | .fact w i _ | .knownBits w i _ _ | .required w i _ | .zero w i | .ones w i => [(w, i)]
  | .ult w i j => [(w, i), (w, j)]
  | _ => []

def Guard.bounds (n : Nat → Nat → Nat) : Guard → Prop
  | .fact w i f => f.bounds (n w i)
  | .knownBits w i z o => o.toNat ≤ n w i ∧ n w i + z.toNat < 2 ^ w
  | .required w i m => n w i + m.toNat < 2 ^ w
  | .zero w i => n w i = 0
  | .ones w i => n w i + 1 = 2 ^ w
  | .ult w i j => n w i < n w j
  | _ => True

def Guard.atoms : Guard → List Guard
  | .conj l r => l.atoms ++ r.atoms
  | g => [g]

theorem Guard.holds_atoms {e : Env} : {g : Guard} → g.holds e = true → ∀ a ∈ g.atoms, a.holds e = true := by
  intro g
  induction g with
  | conj l r hl hr =>
    intro h a ha
    simp only [Guard.holds, Bool.and_eq_true] at h
    rcases List.mem_append.mp ha with ha | ha
    · exact hl h.1 a ha
    · exact hr h.2 a ha
  | _ => intro h a ha; simp only [Guard.atoms, List.mem_singleton] at ha; exact ha ▸ h

theorem zeros_of {x z f : BitVec w} (h : x &&& f = 0) (hz : f &&& z = z) : x &&& z = 0 := by
  rw [← hz, ← BitVec.and_assoc, h]; simp

theorem ones_of {x o f : BitVec w} (h : x &&& f = f) (ho : f &&& o = o) : x &&& o = o := by
  rw [← ho, ← BitVec.and_assoc, h]

theorem ones_le {x o : BitVec w} (h : x &&& o = o) : o.toNat ≤ x.toNat := by
  rw [← h, BitVec.toNat_and]; exact Nat.and_le_left

theorem zeros_lt {x z : BitVec w} (h : x &&& z = 0) : x.toNat + z.toNat < 2 ^ w := by
  have : z &&& ~~~x = z := by
    ext i hi
    have t : (x &&& z)[i] = (0 : BitVec w)[i] := by rw [h]
    simp only [BitVec.getElem_and, BitVec.getElem_not] at t ⊢
    cases hx : x[i] <;> simp_all
  have := ones_le (x := ~~~x) (o := z) (by rw [BitVec.and_comm]; exact this)
  rw [BitVec.toNat_not] at this
  have := x.isLt
  omega

/-- The bounds of a fact hold if its inputs have defined values. -/
theorem Guard.bounds_of_holds {e : Env} (he : e.Sound) (g : Guard) (hd : ∀ p ∈ g.reads, e.read p.1 p.2 ≠ .poison)
    (h : g.holds e = true) : g.bounds e.num := by
  have value : ∀ w i, e.read w i ≠ .poison → ∃ x : BitVec w, e.read w i = .val x ∧ e.num w i = x.toNat ∧
      x &&& (e.facts w i).zero = 0 ∧ x &&& (e.facts w i).one = (e.facts w i).one := by
    intro w i hp
    have hs := he w i
    cases hx : e.read w i with
    | poison => exact absurd hx hp
    | val x => rw [hx] at hs; exact ⟨x, rfl, by simp [Env.num, hx], hs.2⟩
  cases g with
  | fact w i f =>
    obtain ⟨x, hx, hn, -⟩ := value w i (hd (w, i) (by simp [Guard.reads]))
    simp only [Guard.holds, hx, ValueFact.holds] at h
    simp only [Guard.bounds, hn]
    exact f.bounds_of_test x h
  | knownBits w i z o =>
    obtain ⟨x, hx, hn, hz, ho⟩ := value w i (hd (w, i) (by simp [Guard.reads]))
    simp only [Guard.holds, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Guard.bounds, hn]
    exact ⟨ones_le (ones_of ho h.2), zeros_lt (zeros_of hz h.1)⟩
  | required w i m =>
    obtain ⟨x, hx, hn, hz, -⟩ := value w i (hd (w, i) (by simp [Guard.reads]))
    simp only [Guard.holds, beq_iff_eq] at h
    simp only [Guard.bounds, hn]
    exact zeros_lt (zeros_of hz h)
  | zero w i =>
    obtain ⟨x, hx, hn, hz, -⟩ := value w i (hd (w, i) (by simp [Guard.reads]))
    simp only [Guard.holds, beq_iff_eq] at h
    rw [h, BitVec.and_allOnes] at hz
    simp [Guard.bounds, hn, hz]
  | ones w i =>
    obtain ⟨x, hx, hn, -, ho⟩ := value w i (hd (w, i) (by simp [Guard.reads]))
    simp only [Guard.holds, beq_iff_eq] at h
    rw [h, BitVec.and_allOnes] at ho
    have := Nat.two_pow_pos w
    simp only [Guard.bounds, hn, ho, BitVec.toNat_allOnes]
    omega
  | ult w i j =>
    obtain ⟨x, hx, hn, hz, -⟩ := value w i (hd (w, i) (by simp [Guard.reads]))
    obtain ⟨y, hy, hm, -, ho⟩ := value w j (hd (w, j) (by simp [Guard.reads]))
    have h := of_decide_eq_true h
    simp only [Facts.max, Facts.min] at h
    have a := zeros_lt hz
    have b := ones_le ho
    simp only [BitVec.toNat_not] at h
    simp only [Guard.bounds, hn, hm]
    omega
  | _ => trivial

/-- Two facts fix one bit to different values. -/
def Guard.clash (a b : Guard) : Bool :=
  match a.fixed, b.fixed with
  | some (w, i, z, _), some (v, j, _, o) => w == v && i == j && z &&& o != 0
  | _, _ => false

theorem Guard.fixed_of_holds {e : Env} (he : e.Sound) {g : Guard} {w i z o : Nat} (hf : g.fixed = some (w, i, z, o))
    (hd : e.read w i ≠ .poison) (h : g.holds e = true) : e.num w i &&& z = 0 ∧ e.num w i &&& o = o := by
  have hs := he w i
  cases hx : e.read w i with
  | poison => exact absurd hx hd
  | val x =>
    rw [hx] at hs
    obtain ⟨-, hz, ho⟩ := hs
    have zeros : ∀ m : BitVec w, x &&& m = 0 → x.toNat &&& m.toNat = 0 := fun m h => by
      rw [← BitVec.toNat_and, h]; simp
    have ones : ∀ m : BitVec w, x &&& m = m → x.toNat &&& m.toNat = m.toNat := fun m h => by
      rw [← BitVec.toNat_and, h]
    simp only [Env.num, hx]
    cases g with
    | knownBits v j a b =>
      simp only [Guard.fixed, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      simp only [Guard.holds, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨zeros _ (zeros_of hz h.1), ones _ (ones_of ho h.2)⟩
    | required v j a =>
      simp only [Guard.fixed, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      simp only [Guard.holds, beq_iff_eq] at h
      exact ⟨zeros _ (zeros_of hz h), Nat.and_zero _⟩
    | zero v j =>
      simp only [Guard.fixed, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      simp only [Guard.holds, beq_iff_eq] at h
      exact ⟨by have := zeros _ (h ▸ hz); rwa [BitVec.toNat_allOnes] at this, Nat.and_zero _⟩
    | ones v j =>
      simp only [Guard.fixed, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      simp only [Guard.holds, beq_iff_eq] at h
      exact ⟨Nat.and_zero _, by have := ones _ (h ▸ ho); rwa [BitVec.toNat_allOnes] at this⟩
    | fact v j f =>
      cases f with
      | aligned m =>
        simp only [Guard.fixed, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
        simp only [Guard.holds, hx, ValueFact.holds, ValueFact.test, beq_iff_eq] at h
        exact ⟨zeros _ h, Nat.and_zero _⟩
      | _ => simp [Guard.fixed] at hf
    | _ => simp [Guard.fixed] at hf

theorem Guard.clash_false {e : Env} (he : e.Sound) {a b : Guard} (hd : ∀ p ∈ a.reads, e.read p.1 p.2 ≠ .poison)
    (ha : a.holds e = true) (hb : b.holds e = true) : a.clash b = false := by
  unfold Guard.clash
  split
  · rename_i w i z _ v j _ o fa fb
    cases hc : (w == v && i == j && z &&& o != 0) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
      have hp : e.read w i ≠ .poison := by
        apply hd (w, i)
        cases a <;> simp_all [Guard.fixed, Guard.reads]
        split at fa <;> simp_all
      have hz := (Guard.fixed_of_holds he fa hp ha).1
      have ho := (Guard.fixed_of_holds he fb hp hb).2
      exact absurd (by rw [← ho, ← Nat.and_assoc, Nat.and_comm z, hz, Nat.zero_and]) hc
  · rfl

/-! ## The two contradictions -/

/-- The facts at these positions. -/
def Guard.pick (g : Guard) (core : List Nat) : List Guard := core.filterMap (g.atoms[·]?)

/-- Each input of these facts is an input of the rule. -/
def Rule.covers (r : Rule) (gs : List Guard) : Bool :=
  gs.all fun g => g.reads.all fun p => r.inputs.zipIdx.contains p

def allBounds (n : Nat → Nat → Nat) : List Guard → Prop
  | [] => True
  | g :: gs => (g.bounds n ∧ ∀ p ∈ g.reads, n p.1 p.2 < 2 ^ p.1) ∧ allBounds n gs

theorem Rule.picked {r : Rule} {core : List Nat} (hc : r.covers (r.guard.pick core) = true) {e : Env}
    (hg : r.guard.holds e = true) (hd : ∀ p ∈ r.inputs.zipIdx, e.read p.1 p.2 ≠ .poison) :
    ∀ g ∈ r.guard.pick core, g.holds e = true ∧ ∀ p ∈ g.reads, e.read p.1 p.2 ≠ .poison := by
  intro g hm
  refine ⟨?_, fun p hp => hd p ?_⟩
  · obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hm
    exact Guard.holds_atoms hg g (List.mem_of_getElem? hk)
  · simp only [Rule.covers, List.all_eq_true] at hc
    simpa using hc g hm p hp

/-- The bounds of these facts contradict each other. -/
theorem Rule.not_possible_of_bounds (r : Rule) (core : List Nat) (hc : r.covers (r.guard.pick core) = true)
    (h : ∀ n, ¬allBounds n (r.guard.pick core)) : ¬r.Possible := by
  rintro ⟨e, he, hg, hd⟩
  apply h e.num
  have := Rule.picked hc hg hd
  generalize r.guard.pick core = gs at this
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨hh, hp⟩ := this g (by simp)
    refine ⟨⟨g.bounds_of_holds he hp hh, fun p _ => ?_⟩, ih fun a ha => this a (by simp [ha])⟩
    unfold Env.num
    split
    · exact BitVec.isLt _
    · exact Nat.two_pow_pos _

/-- Two of these facts fix one bit to different values. -/
theorem Rule.not_possible_of_clash (r : Rule) (core : List Nat) (hc : r.covers (r.guard.pick core) = true)
    (h : ((r.guard.pick core).any fun a => (r.guard.pick core).any a.clash) = true) : ¬r.Possible := by
  rintro ⟨e, he, hg, hd⟩
  have := Rule.picked hc hg hd
  simp only [List.any_eq_true] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  rw [Guard.clash_false he (this a ha).2 (this a ha).1 (this b hb).1] at h
  cases h

end GMIR
