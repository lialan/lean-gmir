import GMIR.Permit
import GMIR.FPMemory

/-!
The permitted rewrites of a function with more than one block, a load or a store.

Such a function is a list of pieces for each block. A piece is an access, or a part: a list of instructions between two
accesses. A part has its own list of sites (`GMIR/Permit.lean`). Lean reads the two expressions of a site, and the flags of
their instructions, only from the part of the site. The value of another part is a leaf. So a flag permits nothing in
another block, and nothing on the other side of an access.

No instruction, access or end of a block of the original function uses a new register of a part, except through a site. So
the parts change nothing else, and also not in a loop.
-/

namespace GMIR.Permit
open RegionCore

inductive Piece where
  | part (A : List FPInst) (acts : List Act)
  | access (e : MemoryEffect)

/-- The piece of the original function. -/
def Piece.before : Piece → List FPMemoryInst
  | .part A acts => (original A acts).map .fp
  | .access e => [.access e]

/-- The piece of the extension. -/
def Piece.after : Piece → List FPMemoryInst
  | .part A _ => A.map .fp
  | .access e => [.access e]

/-- The parts, with the lists that describe them. -/
def partsOf (bs : List (List Piece × Jump)) : List (List FPInst × List Act) :=
  bs.flatMap fun b => b.1.filterMap fun | .part A acts => some (A, acts) | .access _ => none

/-- `ok w r` for each register that the instruction uses. Only an ordinary load or store is accepted. -/
def usesOnly (ok : Nat → Nat → Bool) : FPMemoryInst → Bool
  | .fp i => i.readsOn ok
  | .access e => ok e.aw e.addr && ok e.w e.reg && e.guard.isNone && e.update.isNone && e.source.isNone

def jumpUsesOnly (ok : Nat → Nat → Bool) : Jump → Bool
  | .br _ phis => phis.all (·.e.monoOn ok)
  | .brcond c _ xs _ ys => ok 1 c && xs.all (·.e.monoOn ok) && ys.all (·.e.monoOn ok)
  | .ret _ obs => obs.all fun o => ok o.1 o.2

/-- The new parts do not change the original function. -/
def separateFlow (bs : List (List Piece × Jump)) : Bool :=
  let new := (partsOf bs).flatMap fun p => fresh p.1 p.2
  (partsOf bs).all (fun p => separate [] p.1 p.2) &&
  bs.all fun b => (b.1.flatMap Piece.before).all (usesOnly fun w r => !new.contains (w, r)) &&
    jumpUsesOnly (fun w r => !new.contains (w, r)) b.2

/-- `A` is the function `old` with more expressions, and each of them has the permission of one of the flags. -/
def FlowExtends (flags : List FPPermit) (old A : FPMemoryProgram) : Prop :=
  ∃ bs : List (List Piece × Jump), old.blocks = bs.map (fun b => ⟨b.1.flatMap Piece.before, b.2⟩) ∧
    A.blocks = bs.map (fun b => ⟨b.1.flatMap Piece.after, b.2⟩) ∧ separateFlow bs = true ∧
    (∀ p ∈ partsOf bs, SitesPermitted flags p.1 p.2) ∧
    ∀ f ∈ flags, ∃ p ∈ partsOf bs, ∃ i o, (i, Act.site f o) ∈ p.1.zip p.2

def flowExtendsOK (flags : List FPPermit) (bs : List (List Piece × Jump)) : Bool :=
  separateFlow bs && (partsOf bs).all (fun p => sitesOK flags p.1 p.2) &&
    flags.all fun f => (partsOf bs).any fun p => usesFlag f p.1 p.2

theorem flowExtends_of_check {flags : List FPPermit} {old A : FPMemoryProgram} (bs : List (List Piece × Jump))
    (before : old.blocks = bs.map fun b => ⟨b.1.flatMap Piece.before, b.2⟩)
    (after : A.blocks = bs.map fun b => ⟨b.1.flatMap Piece.after, b.2⟩) (h : flowExtendsOK flags bs = true) :
    FlowExtends flags old A := by
  simp only [flowExtendsOK, Bool.and_eq_true] at h
  refine ⟨bs, before, after, h.1.1, fun p m => sitesOK_sound (List.all_eq_true.1 h.1.2 p m), fun f m => ?_⟩
  obtain ⟨p, mem, u⟩ := List.any_eq_true.1 (List.all_eq_true.1 h.2 f m)
  exact ⟨p, mem, usesFlag_sound u⟩

/-- **The statement of a licensed answer.** Each behavior of `new` is one of `old`, or of an extension of `old` with rewrites
that `flags` permit. -/
def FlowLicensed (flags : List FPPermit) (C : MemoryContract) (old new : FPMemoryProgram) : Prop :=
  ∃ A, FlowExtends flags old A ∧ A.Refines C new

/-- The new function keeps rewrite flags, so a later rewrite can change it also (`Kept`). -/
def FlowKept (f g : List FPPermit) (C : MemoryContract) (old new : FPMemoryProgram) : Prop :=
  ∃ A B, FlowExtends f old A ∧ FlowExtends g new B ∧ A.Refines C B

end GMIR.Permit
