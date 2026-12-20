import GMIR.Program

/-!
A function-level counterexample that the kernel confirms.

`refutes` runs both programs from one entry state. It is `true` when the old
program returns and the new program is undefined or returns an observation
that does not refine the old one. The kernel evaluates it by `decide`.
-/

namespace GMIR

open RegionCore

/-- The entry state that holds the listed defined values `(w, id, n)`. Every
    other register is poison. -/
def entryRegs (xs : List (Nat × Nat × Nat)) : Regs := fun w i =>
  match xs.find? (fun x => x.1 == w && x.2.1 == i) with
  | some x => .val (BitVec.ofNat w x.2.2)
  | none => .poison

def Value.refinesB : {w : Nat} → Value w → Value w → Bool
  | _, .poison, _ => true
  | _, .val a, .val b => a == b
  | _, .val _, .poison => false

theorem Value.refinesB_of {w : Nat} {a b : Value w} (h : Refines a b) : a.refinesB b = true := by
  cases a <;> cases b <;> simp_all [Refines, Value.refinesB]

def Seen.refinesB (a b : Seen) : Bool :=
  a.loc == b.loc && (if h : a.w = b.w then (h ▸ a.value).refinesB b.value else false)

theorem Seen.refinesB_of {a b : Seen} (h : SeenRefines a b) : a.refinesB b = true := by
  obtain ⟨l, w, r⟩ := h
  simp [Seen.refinesB, l, w, Value.refinesB_of r]

def seenAllB : List Seen → List Seen → Bool
  | [], [] => true
  | a :: as, b :: bs => a.refinesB b && seenAllB as bs
  | _, _ => false

theorem seenAllB_of : {as bs : List Seen} → SeenAll as bs → seenAllB as bs = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [seenAllB, Seen.refinesB_of h.1, seenAllB_of h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

def Obs.refinesB (a b : Obs) : Bool := a.tag == b.tag && seenAllB a.values b.values

theorem Obs.refinesB_of {a b : Obs} (h : ObsRefines a b) : a.refinesB b = true := by
  simp [Obs.refinesB, h.1, seenAllB_of h.2]

/-- One entry state separates the two programs within the given step counts. -/
def Program.refutes (old new : Program) (z : Regs) (n m : Nat) : Bool :=
  match old.machine.run n (Program.init z), new.machine.run m (Program.init z) with
  | .done o, .done o' => !o.refinesB o'
  | .done _, .undef => true
  | _, _ => false

theorem Program.not_refines_of_refutes {old new : Program} {z : Regs} {n m : Nat}
    (h : old.refutes new z n m = true) : ¬ old.Refines new := by
  intro r
  unfold Program.refutes at h
  cases ho : old.machine.run n (Program.init z) with
  | next _ => simp [ho] at h
  | undef => simp [ho] at h
  | done o =>
    obtain ⟨o', ret, rel⟩ := r.returns z trivial o ⟨n, ho⟩
    cases hn : new.machine.run m (Program.init z) with
    | next _ => simp [ho, hn] at h
    | undef => exact Machine.not_returns_of_undefined ⟨m, hn⟩ ret
    | done o'' =>
      have := Machine.Returns.unique ret ⟨m, hn⟩
      subst this
      simp [ho, hn, Obs.refinesB_of rel] at h

end GMIR
