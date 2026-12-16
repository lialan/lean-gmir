import Std

namespace GMIR.Mips

def fits (bits : Nat) (offset : Int) : Prop :=
  -(2 : Int)^(bits - 1) ≤ offset ∧ offset < (2 : Int)^(bits - 1)

instance (b : Nat) (o : Int) : Decidable (fits b o) := by unfold fits; infer_instance

/-- Index bytes in increasing address order. A partial instruction touches
    only the bytes in the aligned word containing its effective address. -/
def merge (fromStart : Bool) (ea : Int) (new old : Int → BitVec 8) (i : Int) : BitVec 8 :=
  if i / 4 = ea / 4 ∧ (if fromStart then i ≤ ea else ea ≤ i) then new i else old i

def pair (little : Bool) (left right : Int) (new old : Int → BitVec 8) :=
  merge (!little) right new (merge little left new old)

/-- For loads, old includes the arbitrary IMPLICIT_DEF bytes. For stores,
    old is the initial memory. The register byte order reverses on BE.
    This is ordinary memory with no intervening writes or address wrap. -/
theorem word (bits : Nat) (little : Bool) (off baseDelta l r : Int)
    (hl : baseDelta + l = off + (if little then 3 else 0))
    (hr : baseDelta + r = off + (if little then 0 else 3))
    (enc : fits bits l ∧ fits bits r)
    (base : Int) (mem reg undef : Int → BitVec 8) :
    let a := base + off
    let step := pair little (base + baseDelta + l) (base + baseDelta + r)
    let byte := fun i => if little then i - a else a + 3 - i
    (fits bits l ∧ fits bits r) ∧
    (∀ i, a ≤ i → i ≤ a + 3 → step mem undef i = mem i) ∧
    (∀ i, step (fun j => reg (byte j)) mem i =
      if a ≤ i ∧ i ≤ a + 3 then reg (byte i) else mem i) := by
  refine ⟨enc, ?_, ?_⟩
  all_goals
    intros
    cases little <;> simp only [pair, merge, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at *
    all_goals repeat' split
    all_goals first | rfl | omega

theorem boundaries :
    fits 16 32767 ∧ ¬ fits 16 (32765 + 3) ∧
    fits 12 (-2048) ∧ ¬ fits 12 (-2049) ∧ ¬ fits 12 (2045 + 3) := by decide

end GMIR.Mips
