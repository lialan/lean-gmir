import GMIR.MemoryVector
import GMIR.MemorySim

namespace GMIR
open RegionCore

private def laneAddress (e : MemoryEffect) (b k t : Nat) : Inst :=
  ⟨e.aw, t, .bin .add (.input e.addr) (.lit (BitVec.ofNat e.aw (k * b)))⟩

/-- Match each address calculation and each store separately. A lane may
    be poison even if its neighbors are defined. -/
def storeLanesOK (D : Rel) (a z : MemoryEffect) (b : Nat) :
    Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
  | _, [], [] => true
  | k, (t, r) :: xs, (u, s) :: ys =>
    let i := laneAddress a b k t
    let j := laneAddress z b k u
    let f := laneAddress { a with addr := 0 } b k t
    let old := a.lane b k t r
    let new := z.lane b k u s
    (decide (i = f.fill [a.addr] i.dst) && decide (j = f.fill [z.addr] j.dst) &&
      f.e.monoOn (fun w p => D.related w ([a.addr].getD p 0) ([z.addr].getD p 0)) &&
      frameOK D [i.def] [j.def] [(f.w, i.dst, j.dst)] [] [] D) &&
    (({} : MemRel).freeAll [.det i] && (MemRel.afterAll [.det i] {}).implies {}) &&
    (old.kind == .store && new.kind == .store && old.supported && twin D old new &&
      D.related old.w old.reg new.reg && (({} : MemRel).stored old [] []).implies {}) &&
    storeLanesOK D a z b (k + 1) xs ys
  | _, _, _ => false

theorem MemorySim.storeLanes {D : Rel} {a z : MemoryEffect} {b k : Nat}
    {xs ys : List (Nat × Nat)} (ok : storeLanesOK D a z b k xs ys = true) :
    MemorySim D {} (a.laneInsts b k xs) (z.laneInsts b k ys) D {} := by
  induction xs generalizing k ys with
  | nil =>
    cases ys with
    | nil => exact .nil _ _
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [storeLanesOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
      obtain ⟨⟨⟨ops, mem⟩, write⟩, rest⟩ := ok
      have step : InstsSim D [laneAddress a b k x.1] [laneAddress z b k y.1] D :=
        .congr (laneAddress { a with addr := 0 } b k x.1) [a.addr] [z.addr] ops
      exact (MemorySim.pure (J := {}) (J' := {}) (.det step) mem).append
        ((MemorySim.store (eo := a.lane b k x.1 x.2) (en := z.lane b k y.1 y.2)
          (D := D) (J := {}) (J' := {}) write).append (ih rest))

end GMIR
