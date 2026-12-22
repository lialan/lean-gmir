import GMIR.Facts
import GMIR.FPInteger
import GMIR.Refute

/-!
29C07 with the integer fact of a branch (Phase 2.9): `G_FPTOUI (G_UITOFP x)` is `x` below `x <u 2^24`.

The programs are the import of the pair `guarded_trip`, and of the pair `guarded_trip_wide` with the limit 2^25, in
tests/convert_cases.py. tests/test_region_fastmath.py compares them. The fact is the edge fact of GMIR/Facts.lean
(Phase 2.7 A, copied without a change), and `FPConvert.trip_bounded` uses it. There is no second known-bits analysis.

WAITS FOR 2.7 A: the search for the fact and strict replay in the production path.
-/

namespace RegionTripFactTest
open GMIR RegionCore Lean

def vgpr0 : Nat := 41190471791152
def vgpr4 : Nat := 41190471791156

/-- `%0`, the limit, and the condition `%0 <u limit`. -/
def limitInst (c : BitVec 32) : Inst := ⟨32, 1, .lit c⟩
def below : Inst := ⟨1, 2, .cmp .ult (.input 0 : Expr 32) (.input 1)⟩
def head (c : BitVec 32) : List Inst := [⟨32, 0, .input vgpr0⟩, limitInst c, below]
def trip : List Inst := [⟨32, 5, .toFP false (.input 0 : Expr 32)⟩, ⟨32, 6, .fromFP false (.input 5 : Expr 32)⟩]

def old (c : BitVec 32) : Program :=
  ⟨[⟨head c, .brcond 2 1 [] 2 [⟨32, 8, .input 1⟩]⟩, ⟨trip, .br 2 [⟨32, 8, .input 6⟩]⟩,
    ⟨[⟨32, vgpr4, .input 8⟩], .ret "fixture-end" [(32, vgpr4)]⟩], rfl⟩
/-- The PHI has the register number of the old PHI, as in a composition. The import alone numbers it 6. -/
def new (c : BitVec 32) : Program :=
  ⟨[⟨head c, .brcond 2 1 [] 2 [⟨32, 8, .input 1⟩]⟩, ⟨[], .br 2 [⟨32, 8, .input 0⟩]⟩,
    ⟨[⟨32, vgpr4, .input 8⟩], .ret "fixture-end" [(32, vgpr4)]⟩], rfl⟩

/-- Registers 5, 6 and 8 have different meanings on the two sides. -/
def D (pairs : List (Nat × Nat × Nat)) : Rel := { kill := 0x160, pairs := pairs }
def Γ : Nat → Rel
  | 2 => D [(32, 8, 8)]
  | _ => D []

/-- The facts at the start of the block below the branch. -/
def facts : List Inst := [limitInst 0x1000000, below, .edge 2 true]
def Φ : Nat → List Inst
  | 1 => facts
  | _ => []
def context : Context := ⟨[limitInst 0x1000000, below], [(2, true)], [(32, 0)]⟩

/-- The local statement: the fact bounds `x`, and binary32 has each integer up to 2^24. -/
theorem trip_rule : TrapValid (context.given []) [] (context.rule trip [] [(32, 0, 0)] [] [] [(false, 32, 6, 0)]) := by
  intro e _ _ given
  refine ⟨(fun _ m => by cases m), fun o m => ?_⟩
  obtain rfl := List.mem_singleton.1 m
  have bound : compareVal .ult (e.read 32 0) (.val 0x1000000#32) = .val 1 := given _ (.head _)
  show Refines ((Expr.fromFP false (.toFP false (.input 0 : Expr 32) : Expr 32) : Expr 32).eval e) (e.read 32 0)
  have same := FPConvert.trip_bounded e false false (f := 32) (.input 0 : Expr 32) (.inr (.inl rfl)) fun y h => by
    have h : e.read 32 0 = .val y := h
    rw [h] at bound
    have bit : BitVec.ofBool (y.ult 0x1000000#32) = 1#1 := by simpa [compareVal] using bound
    have lt : y.ult 0x1000000#32 = true := (ofBool_iff _).1 bit
    have lt : y.toNat < 0x1000000 := by simpa [BitVec.ult] using lt
    show (FPConvert.number false y).natAbs ≤ 2 ^ 24
    simp only [FPConvert.number, Bool.false_eq_true, ite_false, Int.natAbs_natCast]
    omega
  exact (show _ = e.read 32 0 from same) ▸ Refines.refl _

theorem guarded_trip : (old 0x1000000).Refines (new 0x1000000) :=
  Program.refines_of_factBlocks Φ Γ rfl (by decide +kernel)
    (.cons (.mk (D' := D []) (gs := [limitInst 0x1000000, below])
        (.step ((InstsSim.same (c := head 0x1000000) (by decide +kernel)).under _) (.mk [.made 1, .made 2] (by decide +kernel) rfl))
        ⟨.mk [.before 0, .before 1, .edge] (by decide +kernel) rfl, .mk [] (by decide +kernel) rfl⟩ (by decide +kernel))
    (.cons (.mk (D' := D [(32, 6, 0)]) (gs := [])
        (.step (.context (C := context) (qs := [0, 1, 2]) (is := []) (us := []) (ks := []) rfl trip_rule rfl (by decide +kernel))
          (.mk [] (by decide +kernel) rfl))
        (.mk [] (by decide +kernel) rfl) (by decide +kernel))
    (.cons (.mk (D' := D [(32, vgpr4, vgpr4)]) (gs := [])
        (.step ((InstsSim.region (ins := [(32, 8, 8)]) (ca := []) (cb := []) (outs := [(32, vgpr4, vgpr4)])
          (regionRule_refl rfl) (by decide +kernel)).under _) (.mk [] (by decide +kernel) rfl))
        trivial (by decide +kernel)) (.nil _))))

/-- Without the fact the local statement is false: 2^24 + 1 has no binary32 value. -/
theorem needs_the_fact :
    ¬ TrapValid [] [] ((⟨[], [], [(32, 0)]⟩ : Context).rule trip [] [(32, 0, 0)] [] [] [(false, 32, 6, 0)]) := by
  intro h
  have g := (h (plainEnv fun w _ => .val (BitVec.ofNat w 0x1000001)) (plainEnv_sound _) rfl (fun _ m => by cases m)).2 _ (.head _)
  exact absurd (Refines.eq_of_val g) (by decide +kernel)

/-- The limit 2^25 permits 2^24 + 1, so the bound must be the one of the format. -/
theorem guarded_trip_wide : ¬ (old 0x2000000).Refines (new 0x2000000) :=
  Program.not_refines_of_refutes (z := entryRegs [(32, vgpr0, 0x1000001)]) (eo := .stop 3) (en := .stop 3)
    (by decide +kernel)

#print axioms trip_rule
#print axioms guarded_trip
#print axioms needs_the_fact
#print axioms guarded_trip_wide
#print axioms Program.refines_of_factBlocks

#eval IO.println (Json.mkObj [("guarded_trip", toJson [(old 0x1000000).json, (new 0x1000000).json]),
  ("guarded_trip_wide", toJson [(old 0x2000000).json, (new 0x2000000).json])]).compress

end RegionTripFactTest
