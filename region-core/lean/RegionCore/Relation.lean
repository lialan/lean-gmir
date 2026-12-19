import RegionCore.Simulation

/-!
A closed, typed relation language for cut points.

A relation talks about two abstract states through readers. A reader maps a
width and a slot number to a bit vector of that width. The language does not
know registers, lanes or a fixed state type: each instance gives its own
readers. Every atom states its domain:

* `eq w a b`        bit-vector equality in `bv(w)` (modular arithmetic);
* `natSum w a b c`  `toNat a + toNat b = toNat c` in `Nat` (no wrap);
* `natLe w a b`     `toNat a ≤ toNat b` in `Nat`;
* `guarded g body`  a conditional relation: if `g` holds then `body` holds.

A relation is a list of atoms; it holds when every atom holds. `Atom.test`
decides an atom on concrete readers, so a concrete counterexample is a
kernel-checked computation.
-/

namespace RegionCore

/-- A state reader: width, slot, value. -/
abbrev Reader := (w slot : Nat) → BitVec w

/-- A typed term of width `w` over the old and the new reader. -/
inductive Term (w : Nat) where
  | oldRead (slot : Nat)
  | newRead (slot : Nat)
  | const (x : BitVec w)
  | add (a b : Term w)
  | sub (a b : Term w)
  | and (a b : Term w)

def Term.eval {w : Nat} (ro rn : Reader) : Term w → BitVec w
  | .oldRead s => ro w s
  | .newRead s => rn w s
  | .const x => x
  | .add a b => a.eval ro rn + b.eval ro rn
  | .sub a b => a.eval ro rn - b.eval ro rn
  | .and a b => a.eval ro rn &&& b.eval ro rn

/-- One relation atom. The constructor fixes the domain. -/
inductive Atom where
  | eq (w : Nat) (a b : Term w)
  | natSum (w : Nat) (a b c : Term w)
  | natLe (w : Nat) (a b : Term w)
  | guarded (g body : Atom)

def Atom.holds (ro rn : Reader) : Atom → Prop
  | .eq _ a b => a.eval ro rn = b.eval ro rn
  | .natSum _ a b c => (a.eval ro rn).toNat + (b.eval ro rn).toNat = (c.eval ro rn).toNat
  | .natLe _ a b => (a.eval ro rn).toNat ≤ (b.eval ro rn).toNat
  | .guarded g body => g.holds ro rn → body.holds ro rn

/-- The Boolean evaluation of an atom on concrete readers. -/
def Atom.test (ro rn : Reader) : Atom → Bool
  | .eq _ a b => a.eval ro rn == b.eval ro rn
  | .natSum _ a b c => (a.eval ro rn).toNat + (b.eval ro rn).toNat == (c.eval ro rn).toNat
  | .natLe _ a b => decide ((a.eval ro rn).toNat ≤ (b.eval ro rn).toNat)
  | .guarded g body => !g.test ro rn || body.test ro rn

theorem Atom.test_iff (ro rn : Reader) : ∀ a : Atom, a.test ro rn = true ↔ a.holds ro rn
  | .eq _ a b => by simp [test, holds]
  | .natSum _ a b c => by simp [test, holds]
  | .natLe _ a b => by simp [test, holds]
  | .guarded g body => by
    have hg := Atom.test_iff ro rn g
    have hb := Atom.test_iff ro rn body
    simp only [test, holds, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro (h | h) hg'
      · rw [← hg] at hg'; rw [h] at hg'; cases hg'
      · exact hb.mp h
    · intro h
      cases e : g.test ro rn
      · exact .inl rfl
      · exact .inr (hb.mpr (h (hg.mp e)))

instance (ro rn : Reader) (a : Atom) : Decidable (a.holds ro rn) :=
  decidable_of_iff _ (Atom.test_iff ro rn a)

/-- A relation is a conjunction of atoms. -/
abbrev Relation := List Atom

def Relation.holds (R : Relation) (ro rn : Reader) : Prop := ∀ a ∈ R, a.holds ro rn

def Relation.test (R : Relation) (ro rn : Reader) : Bool := R.all (·.test ro rn)

theorem Relation.test_iff (R : Relation) (ro rn : Reader) :
    R.test ro rn = true ↔ R.holds ro rn := by
  simp [Relation.test, Relation.holds, Atom.test_iff]

instance (R : Relation) (ro rn : Reader) : Decidable (R.holds ro rn) :=
  decidable_of_iff _ (Relation.test_iff R ro rn)

/-! Conjunction rules. -/

@[simp] theorem Relation.holds_nil (ro rn : Reader) : Relation.holds [] ro rn := by
  simp [Relation.holds]

@[simp] theorem Relation.holds_cons (a : Atom) (R : Relation) (ro rn : Reader) :
    Relation.holds (a :: R) ro rn ↔ a.holds ro rn ∧ R.holds ro rn := by
  simp [Relation.holds]

theorem Relation.holds_append (R S : Relation) (ro rn : Reader) :
    Relation.holds (R ++ S) ro rn ↔ R.holds ro rn ∧ S.holds ro rn := by
  simp only [Relation.holds, List.mem_append]
  constructor
  · intro h; exact ⟨fun a m => h a (.inl m), fun a m => h a (.inr m)⟩
  · rintro ⟨h, g⟩ a (m | m)
    · exact h a m
    · exact g a m

/-- Elimination of one atom. -/
theorem Relation.holds.atom {R : Relation} {ro rn : Reader} (h : R.holds ro rn)
    {a : Atom} (m : a ∈ R) : a.holds ro rn := h a m

/-- Weakening: a relation with fewer atoms follows. -/
theorem Relation.holds.weaken {R S : Relation} {ro rn : Reader} (h : R.holds ro rn)
    (sub : ∀ a ∈ S, a ∈ R) : S.holds ro rn := fun a m => h a (sub a m)

/-- Use of a conditional atom. -/
theorem Atom.holds_guarded {g body : Atom} {ro rn : Reader} :
    (Atom.guarded g body).holds ro rn ↔ (g.holds ro rn → body.holds ro rn) := Iff.rfl

/-! The derived facts of the decrement and increment loop (plan 3.4 and 3.7).
    `k` is the old down counter, `i` the new up counter and `n` the bound. -/

/-- `bv(w)`: from `k + i = n` the two exit tests agree. -/
theorem bv_sum_exit {w : Nat} {k i n : BitVec w} (h : k + i = n) : k = 0 ↔ i = n := by
  subst h
  constructor
  · intro hk; subst hk; simp
  · intro hi
    have := congrArg (· - i) hi
    simp only [BitVec.sub_self, BitVec.add_sub_cancel] at this
    exact this.symm

section Counters
variable {k i n : BitVec 32}

/-- `bv(32)`: `k + i = n` is preserved by `k - 1` and `i + 1`, with no range fact. -/
theorem bv_sum_step (h : k + i = n) : (k - 1) + (i + 1) = n := by
  subst h; bv_omega

/-- The Nat form implies the bit-vector form. -/
theorem bv_sum_of_nat_sum (h : k.toNat + i.toNat = n.toNat) : k + i = n := by
  bv_omega

/-- The Nat form also gives the exit agreement. -/
theorem nat_sum_exit (h : k.toNat + i.toNat = n.toNat) : k = 0 ↔ i = n :=
  bv_sum_exit (bv_sum_of_nat_sum h)

/-- The Nat form gives the range `toNat i ≤ toNat n`. -/
theorem nat_sum_range (h : k.toNat + i.toNat = n.toNat) : i.toNat ≤ n.toNat := by
  omega

/-- On the loop edge (`i ≠ n`) the increment of `i` does not wrap. -/
theorem nat_sum_inc (h : k.toNat + i.toNat = n.toNat) (hi : i ≠ n) :
    (i + 1).toNat = i.toNat + 1 := by
  bv_omega

/-- On the loop edge the decrement of `k` does not underflow. -/
theorem nat_sum_dec (h : k.toNat + i.toNat = n.toNat) (hi : i ≠ n) :
    (k - 1).toNat = k.toNat - 1 ∧ 0 < k.toNat := by
  bv_omega

/-- On the loop edge the Nat relation is preserved by `k - 1` and `i + 1`. -/
theorem nat_sum_step (h : k.toNat + i.toNat = n.toNat) (hi : i ≠ n) :
    (k - 1).toNat + (i + 1).toNat = n.toNat := by
  bv_omega

/-- The same rule driven by the old exit test `k ≠ 0`. -/
theorem nat_sum_step_of_ne_zero (h : k.toNat + i.toNat = n.toNat) (hk : k ≠ 0) :
    (k - 1).toNat + (i + 1).toNat = n.toNat :=
  nat_sum_step h (fun e => hk ((nat_sum_exit h).mpr e))

end Counters

/-! The same facts stated on atoms of the relation language. -/

/-- The atom `old k + new i = new n` in `bv(w)`. -/
def Atom.sumEq (w ko ii nn : Nat) : Atom :=
  .eq w (.add (.oldRead ko) (.newRead ii)) (.newRead nn)

/-- The atom `toNat (old k) + toNat (new i) = toNat (new n)`. -/
def Atom.natSumEq (w ko ii nn : Nat) : Atom :=
  .natSum w (.oldRead ko) (.newRead ii) (.newRead nn)

theorem Atom.sumEq_exit {w ko ii nn : Nat} {ro rn : Reader}
    (h : (Atom.sumEq w ko ii nn).holds ro rn) : ro w ko = 0 ↔ rn w ii = rn w nn :=
  bv_sum_exit h

theorem Atom.natSumEq_sumEq {ko ii nn : Nat} {ro rn : Reader}
    (h : (Atom.natSumEq 32 ko ii nn).holds ro rn) : (Atom.sumEq 32 ko ii nn).holds ro rn :=
  bv_sum_of_nat_sum (k := ro 32 ko) (i := rn 32 ii) (n := rn 32 nn) h

end RegionCore
