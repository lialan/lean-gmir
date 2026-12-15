import Lean

open Lean

abbrev FactBit := (Nat × Nat) × Bool
abbrev Facts := List FactBit

def consistent (f : Facts) : Bool :=
  f.all fun l => !f.contains (l.1, !l.2)

theorem consistentSubset {p f : Facts} (sub : p ⊆ f) (ok : consistent f) :
    consistent p := by
  simp [consistent] at *
  intro i b
  exact ⟨fun h k => (ok i b).1 (sub h) (sub k), fun h k => (ok i b).2 (sub h) (sub k)⟩

theorem consistentCons {f : Facts} (ok : consistent f) (b : FactBit) :
    consistent (b :: f) ↔ (b.1, !b.2) ∉ f := by
  obtain ⟨i,_|_⟩ := b <;> simp [consistent] at * <;> grind

inductive Formula where
  | atom (bit : FactBit)
  | both (left right : Formula)
  | either (left right : Formula)
  | yes
  | no
  deriving DecidableEq

namespace Formula

def holds : Formula → Facts → Bool
  | atom b, f => f.contains b
  | both p q, f => p.holds f && q.holds f
  | either p q, f => p.holds f || q.holds f
  | yes, _ => true
  | no, _ => false

theorem mono (p : Formula) {f g : Facts} (h : f ⊆ g) : p.holds f → p.holds g := by
  induction p <;> simp [holds] at * <;> grind

/-- Enumerate only extensions required by the premise, stopping at the first
    counterexample. Failure of the continuation is upward closed. -/
def seek (stop : Formula) : Formula → Facts → (Facts → Option Facts) → Option Facts
  | yes, f, k => k f
  | no, _, _ => none
  | atom b, f, k => if (b.1, !b.2) ∈ f then none else k (b :: f)
  | either p q, f, k => seek stop p f k <|> seek stop q f k
  | both p q, f, k => seek stop p f (fun g => if stop.holds g then none else seek stop q g k)

def Closed (k : Facts → Option Facts) : Prop :=
  ∀ f g : Facts, f ⊆ g → consistent g → k f = none → k g = none

theorem seek_none (p stop : Formula) (f : Facts) (ok : consistent f)
    (k : Facts → Option Facts) (up : Closed k)
    (cut : ∀ g, stop.holds g → k g = none) :
    seek stop p f k = none ↔ ∀ g : Facts, f ⊆ g → consistent g → p.holds g → k g = none := by
  induction p generalizing f k with
  | yes =>
    simp only [seek, holds, forall_const]
    exact ⟨fun h g s c => up f g s c h, fun h => h f (by simp) ok⟩
  | no => simp [seek, holds]
  | atom b =>
    simp only [seek, holds, List.contains_iff_mem]
    constructor
    · intro h g s c m
      have sub : b :: f ⊆ g := List.cons_subset.mpr ⟨m,s⟩
      rw [ite_eq_right ((consistentCons ok b).mp (consistentSubset sub c))] at h
      exact up _ _ sub c h
    · intro h
      split
      · rfl
      · exact h _ (by simp) ((consistentCons ok b).mpr (by assumption)) (by simp)
  | either p q ip iq =>
    have alt (a b : Option Facts) : (a <|> b) = none ↔ a = none ∧ b = none := by cases a <;> simp
    simp only [seek, alt, ip f ok k up cut, iq f ok k up cut, holds, Bool.or_eq_true]
    grind
  | both p q ip iq =>
    let next := fun g => if stop.holds g then none else seek stop q g k
    have spec (a : Facts) (c : consistent a) :
        next a = none ↔ ∀ g : Facts, a ⊆ g → consistent g → q.holds g → k g = none := by
      unfold next
      split
      · rename_i done
        exact iff_of_true rfl fun g t _ _ => cut g (stop.mono t done)
      · exact iq a c k up cut
    have step : Closed next := by
      intro a b s c h
      rw [spec a (consistentSubset s c)] at h
      rw [spec b c]
      exact fun g t => h g (List.Subset.trans s t)
    have halt : ∀ g, stop.holds g → next g = none := by
      intro g h
      simp [next, h]
    rw [seek, ip f ok next step halt]
    constructor
    · intro h g s c pq
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp pq
      exact (spec g c).mp (h g s c a) g (by simp) c b
    · intro h g s c a
      apply (spec g c).mpr
      intro u t d b
      exact h u (List.Subset.trans s t) d (by simp [holds,p.mono t a,b])

/-- Reusing an entire conjunct avoids enumerating all choices of an
    already established wide bitwise union. -/
def containsConjunct (goal : Formula) : Formula → Bool
  | both p q => decide (goal = both p q) || containsConjunct goal p || containsConjunct goal q
  | p => decide (goal = p)

theorem conjunct_sound (goal p : Formula) (f : Facts) :
    containsConjunct goal p → p.holds f → goal.holds f := by
  induction p <;> simp only [containsConjunct, decide_eq_true_eq, Bool.or_eq_true, holds] <;> grind [holds]

def covers (p : Formula) : Formula → Bool
  | yes => true
  | both q r => covers p q && covers p r
  | either q r => containsConjunct (either q r) p || covers p q || covers p r
  | q => containsConjunct q p

theorem covers_sound (p q : Formula) (f : Facts) :
    covers p q → p.holds f → q.holds f := by
  induction q with
  | yes => simp [holds]
  | both q r iq ir => simp [covers, holds]; grind
  | either q r iq ir =>
    intro h hp
    simp only [covers, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact conjunct_sound _ p f h hp
    · simp [holds, iq h hp]
    · simp [holds, ir h hp]
  | _ => exact conjunct_sound _ p f

def counterexample (p q : Formula) : Option Facts :=
  if p = q then none else
  if covers p q then none else
  seek q p [] fun g => if q.holds g then none else some g

theorem implication (p q : Formula) :
    counterexample p q = none ↔ ∀ g : Facts, consistent g → p.holds g → q.holds g := by
  unfold counterexample
  split
  · subst q
    simp
  split
  · rename_i h
    exact iff_of_true rfl fun g _ => covers_sound p q g h
  · have up : Closed (fun g => if q.holds g then none else some g) := by
      intro f g sub _ h
      simp at h ⊢
      exact q.mono sub h
    rw [seek_none p q [] (by simp [consistent]) _ up (by simp_all)]
    simp

end Formula

run_cmd do
  for ax in ← collectAxioms ``Formula.implication do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "untrusted axiom {ax}"

structure Mask where
  i : Nat
  w : Nat
  one : Bool
  deriving FromJson

open Formula

def Mask.bit (t : Mask) (k : Nat) := atom ((t.i,k),t.one)

def conjunction (xs : List Formula) := xs.foldr both yes

/-- Compare an unsigned known-bit mask with a constant. The higher bit
    decides the comparison unless it agrees with the threshold. -/
def Mask.atLeast (t : Mask) (n : Nat) : Formula :=
  if n ≥ 2^t.w then no else
  (List.range t.w).foldl (fun rest k =>
    if n.testBit k then both (t.bit k) rest else
    match rest with
    | yes => yes
    | _ => either rest (t.bit k)) yes

/-- ~Zero < n iff Zero ≥ 2^w - n. -/
def Mask.below (t : Mask) (n : Nat) := t.atLeast (2^t.w - n)

/-- Both endpoints of the KnownBits interval must have magnitude ≤ bound.
    For a negative number the magnitude decreases with the unsigned low bits. -/
def Mask.magnitudeLE (z : Mask) (signed : Bool) (bound : Nat) : Formula :=
  if !signed then z.below (bound+1) else
  let n := z.w-1
  let lo := {z with w := n}
  let o := {z with one := true}
  both (either (z.bit n) ({o with w := n}.atLeast (2^n-bound)))
       (either (o.bit n) (lo.below (bound+1)))

def Mask.fits (z : Mask) (signed : Bool) (precision emax : Nat) : Formula :=
  let largest := (2^precision-1) * 2^(emax+1-precision)
  -- Smaller bounds with no required trailing zeros are subsumed.
  let cases := (List.range (min z.w (emax+1) - precision + 1)).map fun low =>
    both (z.magnitudeLE signed (min largest (2^(low+precision))))
         (conjunction ((List.range low).map z.bit))
  cases.foldr either no

/-- A known power of two whose reciprocal is normal. The exponent must
    be nonzero and strictly below the largest finite exponent field.
    The latter condition requires a zero above the exponent's low bit. -/
def Mask.inverse (o : Mask) (fraction : Nat) : Formula :=
  let z := {o with one := false}
  let exponent := List.range' fraction (o.w-1-fraction)
  let known := (List.range' fraction (o.w-fraction)).map fun k => either (z.bit k) (o.bit k)
  conjunction [
    conjunction ((List.range fraction).map z.bit),
    conjunction known,
    (exponent.map o.bit).foldr either no,
    (exponent.tail.map z.bit).foldr either no]

inductive Guard where
  | literal (t : Mask) (bits : Nat)
  | inverse (t : Mask) (fraction : Nat)
  | fits (t : Mask) (signed : Bool) (precision emax : Nat)
  | classes (t : Mask) (allowed : Nat)
  | integral (t : Mask)
  | bounds (t : Mask) (lo hi : Nat) (ranges : List (Nat × Nat))
  | defined (t : Mask)
  | span (t : Mask) (start stop : Nat)
  | union (t u : Mask)
  | compare (t u : Mask) (strict : Bool)
  | threshold (t : Mask) (n : Nat)
  | active (t u : Mask)
  | count (t u : Mask) (lead complement : Bool)
  deriving FromJson

def Guard.formula : Guard → Formula
  | literal t bits => conjunction ((List.range t.w).map fun k =>
      atom ((t.i,k),bits.testBit k))
  | inverse t fraction => t.inverse fraction
  -- After the definedness bit, ten independent exclusions encode the
  -- possible class mask. Integrality is a separate analysis result.
  | classes t allowed => conjunction ((List.range 10).map fun k =>
      if allowed.testBit k then yes else t.bit (t.w+1+k))
  | integral t => t.bit (t.w+11)
  | bounds t lo hi ranges =>
    -- All integer ranges contain zero. Lower endpoints are zero or negative,
    -- upper endpoints nonnegative. Larger encodings mean looser bounds in
    -- both directions. Retain all weaker facts, including rounded ties.
    conjunction (ranges.zipIdx.map fun ((l,h),j) =>
      both (if lo ≤ l then t.bit (t.w+12+2*j) else yes)
           (if hi ≤ h then t.bit (t.w+13+2*j) else yes))
  | fits t signed precision emax => t.fits signed precision emax
  | defined t => t.bit t.w
  | span t start stop => conjunction ((List.range' start (stop-start)).map t.bit)
  | union t u => conjunction ((List.range t.w).map fun k => either (t.bit k) (u.bit k))
  | threshold t n => if t.one then t.atLeast n else t.below n
  | compare t u strict =>
    -- Compare zero-extended ~Z and O, keeping the suffix result on equality.
    (List.range (max t.w u.w)).foldl (fun rest k =>
      if k ≥ t.w then either (u.bit k) rest else
      if k ≥ u.w then both (t.bit k) rest else
      let z := t.bit k
      let o := u.bit k
      either (both z o) (both (either z o) rest)) (if strict then no else yes)
  | active t u => conjunction ((List.range t.w).map fun k =>
      either (t.bit k) (u.atLeast (k+1)))
  | count t u lead complement =>
    -- Split once on a sufficient prefix length. Tests at adjacent
    -- positions share one threshold rather than choosing bits independently.
    let cases := (List.range (t.w+1)).map fun n =>
      let bits := conjunction ((List.range n).map fun k => t.bit (if lead then t.w-1-k else k))
      let bound := if complement then u.atLeast (t.w-n) else u.below (n+1)
      both bits bound
    cases.foldr either no

def clause (p : List Guard) := conjunction (p.map Guard.formula)

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let jobs : List (List Guard × List (List Guard)) ← IO.ofExcept ((Json.parse line).bind fromJson?)
  let mut results := #[]
  for (lhs,rhs) in jobs do
    let p := clause lhs
    let q := match rhs with
      | [d] => clause d
      | _ => (rhs.map clause).foldr either no
    let result := match p.counterexample .no with
      | none => ("vacuous", [])
      | some _ =>
        match p.counterexample q with
        | none => ("proved", [])
        | some g => ("refuted", g)
    results := results.push result
  IO.println (toJson results).compress
