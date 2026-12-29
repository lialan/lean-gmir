import GMIR.FPBlock
import GMIR.MemoryReads

namespace GMIR
open RegionCore

/-- One volatile transaction through a single-use, unconstrained 64-bit
    pointer. Keep both the pointer type and MMO address spaces in the event.
    The environment interprets the request, including invalid addresses. -/
structure PickedRead where
  space : Nat
  mmoSpace : Nat
  align : Nat
  width : Nat
  lanes : Nat
  dst : Nat

def PickedRead.request (r : PickedRead) (addr : BitVec 64) :=
  (addr, r.space, r.mmoSpace, r.align, r.width, r.lanes)

/-- Match every target address before the environment responds. Equal
    requests admit the same faults and stops. For every successful reply,
    compare both continuations with identical lane values, including poison. -/
def PickedRead.Refines (a b : PickedRead) (p q : FPProgram) : Prop :=
  a.dst = b.dst ∧ ∀ target, ∃ source, a.request source = b.request target ∧
    ∀ z (reply : Nat → Value a.width),
      let read : VolatileRead := ⟨0, a.align, a.width, a.lanes, a.dst⟩
      p.RefinesOn q (fun s => s = read.resume z reply)

theorem PickedRead.same {r : PickedRead} {p q : FPProgram} (h : p.Refines q) :
    r.Refines r p q :=
  ⟨rfl, fun addr => ⟨addr, rfl, fun _ _ env z _ => h env z trivial⟩⟩

end GMIR
