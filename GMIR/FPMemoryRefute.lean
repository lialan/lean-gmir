import GMIR.FPMemory
import GMIR.FPRefute

/-!
Refutation of a program pair with floating-point sites and sequential memory (Phase 2.9, D2: 29D06 to 29D08).

The test joins GMIR/FPRefute.lean and GMIR/MemoryRefute.lean. Both programs run from one entry state (`entryMemory`) with symbolic
bits. Each byte of the memory is an `SVal` of width 8, as a register is an `SVal` of its width. So a NaN with bits that the target
selects has the same literals in the register and in the bytes that a store wrote. The bytes `probes` are additional values of
the end of a run, so `SEnd.clash` compares the registers and the bytes of one execution together: it needs one assignment of the
bits for all of them.

The kernel rejects the test, and there is no verdict, if

* an address or a branch condition is not a known number,
* the new side loads a byte that is poison or that has no description. The model gives poison for a byte that is not
  initialized, and LangRef gives undef there (`MemoryProgram.readsDefined`).

A run of the new side that does not end is not covered.
-/

namespace GMIR
open RegionCore

/-! ## Executions -/

/-- The lists of choice numbers give all results of the instructions. -/
theorem memoryRuns_iff {A : List MemoryInst} {x : World} {r : Option World} :
    MemoryRuns A x r ↔ ∃ ns, memoryRun A ns x = r := by
  constructor
  · intro h
    induction h with
    | nil x => exact ⟨[], rfl⟩
    | @trap i rest x n e => exact ⟨[n], by simp only [memoryRun, List.headD_cons, e]⟩
    | @cons i rest x y n r e _ ih =>
      obtain ⟨ns, g⟩ := ih
      exact ⟨n :: ns, by simp only [memoryRun, List.headD_cons, List.tail_cons, e, g]⟩
  · rintro ⟨ns, rfl⟩
    exact memoryRuns_run A ns x

/-! ## Symbolic bytes -/

abbrev SMem := Nat → Nat → SVal

/-- The memory has the permissions `acc` and the described bytes. -/
structure MemOK (ρ : List Bool) (acc : Nat → Nat → Nat) (μ : SMem) (m : MemoryState) : Prop where
  access : m.access = acc
  bytes : ∀ st a, (μ st a).Holds ρ (m.bytes st a)

theorem MemOK.grow {ρ ρ' : List Bool} (g : Grows ρ ρ') {acc : Nat → Nat → Nat} {μ : SMem} {m : MemoryState}
    (h : MemOK ρ acc μ m) : MemOK ρ' acc μ m := ⟨h.access, fun st a => (h.bytes st a).grow g⟩

/-- The number of constant literals. -/
def litsNat : List Nat → Nat
  | [] => 0
  | l :: ls => l + 2 * litsNat ls

/-- A value with constant literals only is a known number. An address and an exact operation need one. -/
def packLits (ls : List Nat) : SVal := if ls.all (· < 2) then .known (litsNat ls) else .bits ls

theorem litsNat_bit : ∀ {ls : List Nat}, ls.all (· < 2) = true → ∀ {i l : Nat}, ls[i]? = some l →
    (litsNat ls).testBit i = (l == 1)
  | [], _, i, l, e => by simp at e
  | x :: xs, h, i, l, e => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [litsNat]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      rw [Nat.testBit_zero]
      have c : x = 0 ∨ x = 1 := by omega
      rcases c with rfl | rfl
      · simp
      · simp [Nat.add_mod]
    | succ i =>
      simp only [List.getElem?_cons_succ] at e
      rw [Nat.testBit_succ, show (x + 2 * litsNat xs) / 2 = litsNat xs by omega]
      exact litsNat_bit h.2 e

theorem packLits_ok {ρ : List Bool} (z : ρ[0]? = some false) {w : Nat} {ls : List Nat} {b : BitVec w} (h : BitsOK ρ ls b) :
    (packLits ls).Holds ρ (.val b) := by
  unfold packLits
  split
  · next c =>
    refine congrArg Value.val (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    obtain ⟨l, e, v⟩ := h i hi
    have lt : l < 2 := by
      have := List.all_eq_true.1 c l (List.mem_of_getElem? e)
      simpa using this
    rw [ofNat_bit _ _ hi, litsNat_bit c e, litVal_01 z v lt]
  · exact ⟨b, rfl, h⟩

/-- The byte of significance `i` of a value of width `w`. -/
def SVal.byte (w i : Nat) (v : SVal) : SVal :=
  match v with
  | .poison => .poison
  | .unknown => .unknown
  | v => match v.lits w with
    | some ls => packLits (((ls.take w).drop (8 * i)).take 8)
    | none => .unknown

theorem byte_bit {w : Nat} (b : BitVec w) (i j : Nat) (hj : j < 8) :
    (BitVec.ofNat 8 (b.toNat / 256 ^ i)).getLsbD j = b.getLsbD (8 * i + j) := by
  rw [ofNat_bit _ _ hj, show 256 ^ i = 2 ^ (8 * i) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul],
    Nat.testBit_div_two_pow, Nat.add_comm]
  rfl

theorem SVal.byte_ok {ρ : List Bool} (z : ρ[0]? = some false) {w i : Nat} (le : 8 * i + 8 ≤ w) {x : Value w} {v : SVal}
    (h : v.Holds ρ x) : (v.byte w i).Holds ρ (byteOf x i) := by
  have value : ∀ ls, v.lits w = some ls → (packLits (((ls.take w).drop (8 * i)).take 8)).Holds ρ (byteOf x i) := by
    intro ls e
    obtain ⟨b, rfl, ok⟩ := SVal.lits_ok z h e
    refine packLits_ok z fun j hj => ?_
    obtain ⟨l, g, v⟩ := ok (8 * i + j) (by omega)
    refine ⟨l, ?_, ?_⟩
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
      exact g
    · rw [v, byte_bit b i j hj]
  cases v with
  | poison =>
    have h : x = .poison := h
    rw [h]; exact rfl
  | unknown => trivial
  | known n =>
    simp only [SVal.byte]
    cases e : (SVal.known n).lits w with
    | none => trivial
    | some ls => exact value ls e
  | bits ms =>
    simp only [SVal.byte]
    cases e : (SVal.bits ms).lits w with
    | none => trivial
    | some ls => exact value ls e

/-- The value that the bytes give, the least significant byte first. -/
inductive Joined where
  | poison
  | unknown
  | lits (ls : List Nat)

def joinSym : List SVal → Joined
  | [] => .lits []
  | b :: bs => match b, joinSym bs with
    | .poison, _ => .poison
    | _, .poison => .poison
    | .unknown, _ => .unknown
    | _, .unknown => .unknown
    | b, .lits ls => match b.lits 8 with
      | some xs => .lits (xs.take 8 ++ ls)
      | none => .unknown

def Joined.Holds (ρ : List Bool) (n : Nat) (r : Option Nat) : Joined → Prop
  | .poison => r = none
  | .unknown => True
  | .lits ls => ∃ N, r = some N ∧ ls.length = 8 * n ∧ ∀ i, i < 8 * n → ∃ l, ls[i]? = some l ∧ litVal ρ l = some (N.testBit i)

/-- Described bytes. -/
inductive BytesHold (ρ : List Bool) : List SVal → List (Value 8) → Prop
  | nil : BytesHold ρ [] []
  | cons {v : SVal} {b : Value 8} {vs : List SVal} {bs : List (Value 8)} :
    v.Holds ρ b → BytesHold ρ vs bs → BytesHold ρ (v :: vs) (b :: bs)

theorem joinSym_ok {ρ : List Bool} (z : ρ[0]? = some false) {vs : List SVal} {bs : List (Value 8)} (h : BytesHold ρ vs bs) :
    (joinSym vs).Holds ρ vs.length (joinBytes bs) := by
  induction h with
  | nil => exact ⟨0, rfl, rfl, fun i hi => by simp at hi⟩
  | @cons v b vs bs hv _ ih =>
    have lits : ∀ ls xs, joinSym vs = .lits ls → v.lits 8 = some xs →
        (Joined.lits (xs.take 8 ++ ls)).Holds ρ (v :: vs).length (joinBytes (b :: bs)) := by
      intro ls xs e g
      rw [e] at ih
      obtain ⟨N, en, len, ok⟩ := ih
      obtain ⟨x, rfl, bx⟩ := SVal.lits_ok z hv g
      have long : 8 ≤ xs.length := by
        obtain ⟨l, q, _⟩ := bx 7 (by omega)
        have := (List.getElem?_eq_some_iff.1 q).1
        omega
      have first : (xs.take 8).length = 8 := by rw [List.length_take]; omega
      refine ⟨x.toNat + 256 * N, by simp only [joinBytes, en], by
        rw [List.length_append, first, len, List.length_cons]; omega, fun i hi => ?_⟩
      have sum : (x.toNat + 256 * N).testBit i = if i < 8 then x.getLsbD i else N.testBit (i - 8) := by
        rw [Nat.add_comm, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ x.isLt]
        rfl
      rw [sum]
      by_cases c : i < 8
      · obtain ⟨l, q, r⟩ := bx i c
        refine ⟨l, ?_, by simp only [c, ite_true, r]⟩
        rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt c]
        exact q
      · obtain ⟨l, q, r⟩ := ok (i - 8) (by rw [List.length_cons] at hi; omega)
        refine ⟨l, ?_, by simp only [c, ite_false, r]⟩
        rw [List.getElem?_append_right (by omega), first]
        exact q
    have poison : joinSym vs = .poison → joinBytes (b :: bs) = none := by
      intro e
      rw [e] at ih
      have ih : joinBytes bs = none := ih
      simp only [joinBytes, ih]
    cases v with
    | poison =>
      have hv : b = .poison := hv
      subst hv
      exact joinBytes_none (List.mem_cons_self ..)
    | unknown =>
      cases e : joinSym vs with
      | poison => simp only [joinSym, e]; exact poison e
      | unknown => simp only [joinSym, e]; trivial
      | lits ls => simp only [joinSym, e]; trivial
    | known n =>
      cases e : joinSym vs with
      | poison => simp only [joinSym, e]; exact poison e
      | unknown => simp only [joinSym, e]; trivial
      | lits ls =>
        simp only [joinSym, e]
        cases g : (SVal.known n).lits 8 with
        | none => trivial
        | some xs => exact lits ls xs e g
    | bits ms =>
      cases e : joinSym vs with
      | poison => simp only [joinSym, e]; exact poison e
      | unknown => simp only [joinSym, e]; trivial
      | lits ls =>
        simp only [joinSym, e]
        cases g : (SVal.bits ms).lits 8 with
        | none => trivial
        | some xs => exact lits ls xs e g

def Joined.value : Joined → SVal
  | .poison => .poison
  | .unknown => .unknown
  | .lits ls => packLits ls

def symLoad (μ : SMem) (st a n : Nat) (big : Bool) : SVal :=
  (joinSym ((List.range n).map fun i => μ st (a + slot big n i))).value

theorem symLoad_ok {ρ : List Bool} (z : ρ[0]? = some false) {acc : Nat → Nat → Nat} {μ : SMem} {m : MemoryState}
    (h : MemOK ρ acc μ m) (st a n : Nat) (big : Bool) {w : Nat} (hw : w = 8 * n) :
    (symLoad μ st a n big).Holds ρ (m.load st a n big w) := by
  have bytes : ∀ l : List Nat, BytesHold ρ (l.map fun i => μ st (a + slot big n i)) (l.map fun i => m.bytes st (a + slot big n i)) := by
    intro l
    induction l with
    | nil => exact .nil
    | cons i l ih => exact .cons (h.bytes st _) ih
  have j := joinSym_ok z (bytes (List.range n))
  rw [List.length_map, List.length_range] at j
  unfold symLoad MemoryState.load
  cases e : joinSym ((List.range n).map fun i => μ st (a + slot big n i)) with
  | poison =>
    rw [e] at j
    have j : joinBytes _ = none := j
    rw [j]; exact rfl
  | unknown => trivial
  | lits ls =>
    rw [e] at j
    obtain ⟨N, en, _, ok⟩ := j
    rw [en]
    refine packLits_ok z fun i hi => ?_
    obtain ⟨l, q, r⟩ := ok i (by omega)
    exact ⟨l, q, by rw [r, ofNat_bit _ _ hi]⟩

/-- The new bytes are values, not functions of the old memory only, so the kernel computes each of them one time. -/
def symStore (μ : SMem) (st a n : Nat) (big : Bool) (w : Nat) (v : SVal) : SMem := fun st' b =>
  if st' = st ∧ a ≤ b ∧ b < a + n then v.byte w (slot big n (b - a)) else μ st' b

theorem symStore_ok {ρ : List Bool} (z : ρ[0]? = some false) {acc : Nat → Nat → Nat} {μ : SMem} {m : MemoryState}
    (h : MemOK ρ acc μ m) (st a n : Nat) (big : Bool) {w : Nat} (hw : w = 8 * n) {x : Value w} {v : SVal} (hv : v.Holds ρ x) :
    MemOK ρ acc (symStore μ st a n big w v) (m.store st a n big x) := by
  refine ⟨h.access, fun st' b => ?_⟩
  unfold symStore MemoryState.store
  dsimp only
  split
  · next c =>
    have lt := slot_lt (big := big) (show b - a < n by omega)
    exact SVal.byte_ok z (by omega) hv
  · exact h.bytes st' b

/-! ## Accesses -/

/-- The address of an access. -/
inductive Reach where
  | fail
  | undef
  | at (a : Nat)

def symNumber (v : SVal) (w : Nat) : Option (Option Nat) :=
  match v with
  | .poison => some none
  | .known n => some (some (n % 2 ^ w))
  | _ => none

theorem symNumber_ok {ρ : List Bool} {w : Nat} {x : Value w} {v : SVal} (h : v.Holds ρ x) :
    (symNumber v w = some none → x = .poison) ∧
      ∀ n, symNumber v w = some (some n) → ∃ b : BitVec w, x = .val b ∧ b.toNat = n := by
  cases v with
  | poison => exact ⟨fun _ => h, fun n e => by cases e⟩
  | known k =>
    refine ⟨fun e => (by cases e), fun n e => ?_⟩
    cases e
    exact ⟨_, h, BitVec.toNat_ofNat ..⟩
  | bits | unknown => exact ⟨fun e => (by cases e), fun n e => by cases e⟩

def symCell (σ : SRegs) (e : MemoryEffect) : Reach :=
  match symNumber (σ e.aw e.addr) e.aw with
  | none => .fail
  | some none => .undef
  | some (some a) =>
    if a % e.align = 0 ∧ a + e.size ≤ 2 ^ e.aw then
      match e.place with
      | .space _ => .at a
      | .frame _ b => match symNumber (σ e.aw b) e.aw with
        | none => .fail
        | some none => .undef
        | some (some c) => .at ((BitVec.ofNat e.aw a - BitVec.ofNat e.aw c).toNat)
    else .undef

theorem symCell_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) (e : MemoryEffect) :
    (symCell σ e = .undef → e.cell s = none) ∧ ∀ a, symCell σ e = .at a → e.cell s = some a := by
  have p := symNumber_ok (h.holds e.aw e.addr)
  unfold symCell MemoryEffect.cell
  cases en : symNumber (σ e.aw e.addr) e.aw with
  | none => exact ⟨fun c => (by cases c), fun _ c => by cases c⟩
  | some v =>
    cases v with
    | none => rw [p.1 en]; exact ⟨fun _ => rfl, fun _ c => by cases c⟩
    | some a =>
      obtain ⟨b, eb, rfl⟩ := p.2 a en
      rw [eb]
      dsimp only
      by_cases c : b.toNat % e.align = 0 ∧ b.toNat + e.size ≤ 2 ^ e.aw
      · simp only [c, and_self, ite_true]
        cases pl : e.place with
        | space n => exact ⟨fun c => (by cases c), fun _ c => by cases c; rfl⟩
        | frame k f =>
          have q := symNumber_ok (h.holds e.aw f)
          dsimp only
          cases em : symNumber (σ e.aw f) e.aw with
          | none => exact ⟨fun c => (by cases c), fun _ c => by cases c⟩
          | some v =>
            cases v with
            | none => rw [q.1 em]; exact ⟨fun _ => rfl, fun _ c => by cases c⟩
            | some d =>
              obtain ⟨g, eg, rfl⟩ := q.2 d em
              rw [eg]
              refine ⟨fun c => (by cases c), fun _ c => ?_⟩
              cases c
              simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · simp only [c, ite_false]
        exact ⟨fun _ => trivial, fun _ c => by cases c⟩

def SVal.defined : SVal → Bool
  | .known _ | .bits _ => true
  | _ => false

/-! ## One block -/

/-- `k` holds for each result of the instructions, and `u` for undefined behavior. The list `coins` fixes the choices, and without
    it `k` holds for all choices. With `strict`, no load reads a byte that is poison or not described. -/
def symMemory (acc : Nat → Nat → Nat) (strict u : Bool) (k : SRegs → SMem → Nat → Bool) :
    List FPMemoryInst → Option (List Nat) → SRegs → SMem → Nat → Bool
  | [], _, σ, μ, next => k σ μ next
  | .fp i :: rest, coins, σ, μ, next =>
    symInsts u (fun σ' next' => symMemory acc strict u k rest (coins.map List.tail) σ' μ next') [i]
      (coins.map fun c => [c.headD 0]) σ next
  | .access e :: rest, coins, σ, μ, next => e.supported && match symCell σ e with
    | .fail => false
    | .undef => u
    | .at a =>
      if (List.range e.size).all fun i => decide (e.level ≤ acc e.place.view (a + i)) then
        if e.kind = .load then
          (!strict || (List.range e.size).all fun i => (μ e.place.store (a + i)).defined) &&
            (symLoad μ e.place.store a e.size e.big).force fun v =>
              symMemory acc strict u k rest (coins.map List.tail) (σ.set e.w e.reg v) μ next
        else symMemory acc strict u k rest (coins.map List.tail) σ
          (symStore μ e.place.store a e.size e.big e.w (σ e.w e.reg)) next
      else u

theorem symMemory_ok {env : FPEnv} (idle : env.Idle) {acc : Nat → Nat → Nat} {strict u : Bool} {k : SRegs → SMem → Nat → Bool} :
    ∀ {A : List FPMemoryInst} {coins : Option (List Nat)} {ns : List Nat} {ρ : List Bool} {next : Nat} {σ : SRegs} {μ : SMem}
      {x : World}, (coins = none ∨ coins = some ns) → St ρ next σ x.regs → MemOK ρ acc μ x.mem →
      symMemory acc strict u k A coins σ μ next = true →
        (memoryRun (compileMemory env A) ns x = none ∧ u = true) ∨
        ∃ y ρ' σ' μ', memoryRun (compileMemory env A) ns x = some y ∧ Grows ρ ρ' ∧ St ρ' ρ'.length σ' y.regs ∧
          MemOK ρ' acc μ' y.mem ∧ k σ' μ' ρ'.length = true
  | [], coins, ns, ρ, next, σ, μ, x, _, h, m, e =>
    .inr ⟨x, ρ, σ, μ, rfl, .refl ρ, h.size ▸ h, m, by rw [h.size]; exact e⟩
  | i :: A, coins, ns, ρ, next, σ, μ, x, hc, h, m, e => by
    have tails : coins.map List.tail = none ∨ coins.map List.tail = some ns.tail := by
      rcases hc with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    -- The rest of the list, from a described state.
    have next' : ∀ {y : World} {ρ1 : List Bool} {σ1 : SRegs} {μ1 : SMem}, (i.compile env).run x (ns.headD 0) = some y →
        Grows ρ ρ1 → St ρ1 ρ1.length σ1 y.regs → MemOK ρ1 acc μ1 y.mem →
        symMemory acc strict u k A (coins.map List.tail) σ1 μ1 ρ1.length = true →
        (memoryRun (compileMemory env (i :: A)) ns x = none ∧ u = true) ∨
        ∃ y ρ' σ' μ', memoryRun (compileMemory env (i :: A)) ns x = some y ∧ Grows ρ ρ' ∧ St ρ' ρ'.length σ' y.regs ∧
          MemOK ρ' acc μ' y.mem ∧ k σ' μ' ρ'.length = true := by
      intro y ρ1 σ1 μ1 run g st mem e
      have split : memoryRun (compileMemory env (i :: A)) ns x = memoryRun (compileMemory env A) ns.tail y := by
        show memoryRun (i.compile env :: compileMemory env A) ns x = _
        simp only [memoryRun, run]
      rw [split]
      rcases symMemory_ok idle tails st mem e with q | ⟨y', ρ', σ', μ', a, b, c⟩
      · exact .inl q
      · exact .inr ⟨y', ρ', σ', μ', a, g.trans b, c⟩
    have stop : (i.compile env).run x (ns.headD 0) = none → memoryRun (compileMemory env (i :: A)) ns x = none := by
      intro run
      show memoryRun (i.compile env :: compileMemory env A) ns x = _
      simp only [memoryRun, run]
    cases i with
    | fp i =>
      simp only [symMemory] at e
      have heads : (coins.map fun c => [c.headD 0]) = none ∨ (coins.map fun c => [c.headD 0]) = some [ns.headD 0] := by
        rcases hc with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      have one : ∀ r, runWith (compileAll env [i]) [ns.headD 0] x.regs = r →
          ((FPMemoryInst.fp i).compile env).run x (ns.headD 0) = r.map fun s => ⟨s, x.mem⟩ := by
        intro r q
        have : (i.compile env).run x.regs (ns.headD 0) = r := by
          rw [← q]
          show _ = runWith [i.compile env] _ _
          simp only [runWith, List.headD_cons]
          cases (i.compile env).run x.regs (ns.headD 0) <;> rfl
        show ((i.compile env).run x.regs (ns.headD 0)).map _ = _
        rw [this]
      rcases symInsts_ok idle heads h e with ⟨q, hu⟩ | ⟨t, ρ1, σ1, q, g, st, e⟩
      · exact .inl ⟨stop (one _ q), hu⟩
      · exact next' (one _ q) g st (m.grow g) e
    | access f =>
      simp only [symMemory, Bool.and_eq_true] at e
      obtain ⟨sup, e⟩ := e
      have c := symCell_ok h f
      have bits : f.w = 8 * f.size := by
        simp only [MemoryEffect.supported, Bool.and_eq_true, beq_iff_eq] at sup
        simp_all
      have kinds : f.kind = .load ∨ f.kind = .store := by
        simp only [MemoryEffect.supported, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at sup
        simp_all
      have run : ((FPMemoryInst.access f).compile env).run x (ns.headD 0) = f.run x := rfl
      cases r : symCell σ f with
      | fail => rw [r] at e; cases e
      | undef =>
        rw [r] at e
        refine .inl ⟨stop (run.trans ?_), e⟩
        simp only [MemoryEffect.run, c.1 r]
      | «at» a =>
        rw [r] at e
        dsimp only at e
        have cell := c.2 a r
        have al : x.mem.allows f.level f.place.view a f.size =
            (List.range f.size).all fun i => decide (f.level ≤ acc f.place.view (a + i)) := by
          unfold MemoryState.allows; rw [m.access]
        split at e
        · next ok =>
          rw [← al] at ok
          split at e
          · next load =>
            simp only [Bool.and_eq_true] at e
            obtain ⟨_, e⟩ := e
            rw [SVal.force_eq] at e
            refine next' (y := ⟨x.regs.set f.w f.reg (x.mem.load f.place.store a f.size f.big f.w), x.mem⟩) (run.trans ?_)
              (.refl ρ) (h.set (.refl ρ) rfl (symLoad_ok h.zero m _ _ _ _ bits)) m (h.size ▸ e)
            simp only [MemoryEffect.run, cell, ok, ite_true, load]
          · next no =>
            have store : f.kind = .store := kinds.resolve_left no
            refine next' (y := ⟨x.regs, x.mem.store f.place.store a f.size f.big (x.regs f.w f.reg)⟩) (run.trans ?_)
              (.refl ρ) (h.size ▸ h) (symStore_ok h.zero m _ _ _ _ bits (h.holds f.w f.reg)) (h.size ▸ e)
            simp only [MemoryEffect.run, cell, ok, ite_true, store]
        · next no =>
          rw [← al] at no
          refine .inl ⟨stop (run.trans ?_), e⟩
          simp only [MemoryEffect.run, cell, no, ite_false, Bool.false_eq_true]

/-! ## The end of a run -/

/-- The observation with the bytes `ps` (store, address) as additional values. -/
def MemoryObs.probed (ps : List (Nat × Nat)) (o : MemoryObs) : Obs :=
  ⟨o.seen.tag, o.seen.values ++ ps.map fun p => ⟨8, 0, o.mem.bytes p.1 p.2⟩⟩

theorem SeenAll.append : ∀ {as bs cs ds : List Seen}, SeenAll as bs → SeenAll cs ds → SeenAll (as ++ cs) (bs ++ ds)
  | [], [], _, _, _, g => g
  | _ :: _, _ :: _, _, _, h, g => ⟨h.1, SeenAll.append h.2 g⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h

/-- The contract observes each byte of the list, so a permitted result permits the longer observation too. -/
theorem MemoryObsRefines.probed {C : MemoryContract} {ps : List (Nat × Nat)} (seen : (ps.all fun p => C.observes p.1) = true)
    {o o' : MemoryObs} (h : MemoryObsRefines C o o') : ObsRefines (o.probed ps) (o'.probed ps) := by
  refine ⟨h.1.1, SeenAll.append h.1.2 ?_⟩
  have all := List.all_eq_true.1 seen
  clear seen
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨⟨rfl, rfl, h.2 p.1 p.2 (all p (List.mem_cons_self ..))⟩, ih fun q m => all q (List.mem_cons_of_mem _ m)⟩

theorem SeenHold.append {ρ : List Bool} : ∀ {xs ys : List (Nat × Nat × SVal)} {as bs : List Seen},
    SeenHold ρ xs as → SeenHold ρ ys bs → SeenHold ρ (xs ++ ys) (as ++ bs)
  | [], _, [], _, _, g => g
  | _ :: _, _, _ :: _, _, h, g => ⟨h.1, SeenHold.append h.2 g⟩
  | [], _, _ :: _, _, h, _ => by cases h
  | _ :: _, _, [], _, h, _ => by cases h

def SEnd.probe (ps : List (Nat × Nat)) (μ : SMem) : SEnd → SEnd
  | .undef => .undef
  | .done tag xs => .done tag (xs ++ ps.map fun p => (8, 0, μ p.1 p.2))

/-- The end of a run of a program with memory. -/
def SEnd.Closes (ρ : List Bool) (ps : List (Nat × Nat)) : SEnd → Step MemoryConfig MemoryObs → Prop
  | .undef, r => r = .undef
  | .done tag xs, r => ∃ o, r = .done o ∧ (o.probed ps).tag = tag ∧ SeenHold ρ xs (o.probed ps).values

theorem SEnd.Holds.closes {ρ : List Bool} {acc : Nat → Nat → Nat} {ps : List (Nat × Nat)} {μ : SMem} {x : World} {j : Jump} {e : SEnd}
    (m : MemOK ρ acc μ x.mem) (h : e.Holds ρ (j.exec x.regs)) : (e.probe ps μ).Closes ρ ps (j.close (some x)) := by
  cases e with
  | undef =>
    have h : j.exec x.regs = .undef := h
    show j.close (some x) = .undef
    simp only [Jump.close, h]
  | done tag xs =>
    obtain ⟨o, e, t, s⟩ := h
    refine ⟨⟨o, x.mem⟩, by simp only [Jump.close, e], t, SeenHold.append s ?_⟩
    clear s
    induction ps with
    | nil => trivial
    | cons p ps ih => exact ⟨⟨rfl, rfl, m.bytes p.1 p.2⟩, ih⟩

/-! ## Both sides -/

/-- One execution of the new side. -/
def symNewMemory (p : FPMemoryProgram) (acc : Nat → Nat → Nat) (ps : List (Nat × Nat)) (K : SEnd → Nat → Bool) :
    List (List Nat) → Nat → SRegs → SMem → Nat → Bool
  | [], _, _, _, _ => false
  | ns :: rest, pc, σ, μ, next => match p.blocks[pc]? with
    | none => false
    | some b => symMemory acc true (K .undef next) (fun σ' μ' next' =>
        symJump (fun e => K (e.probe ps μ') next') (fun pc' τ => symNewMemory p acc ps K rest pc' τ μ' next') σ' b.term)
        b.insts (some ns) σ μ next

/-- All executions of the old side. -/
def symOldMemory (p : FPMemoryProgram) (acc : Nat → Nat → Nat) (ps : List (Nat × Nat)) (K : SEnd → Bool) :
    Nat → Nat → SRegs → SMem → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, pc, σ, μ, next => match p.blocks[pc]? with
    | none => false
    | some b => symMemory acc false false (fun σ' μ' next' =>
        symJump (fun e => match e with | .undef => false | e => K (e.probe ps μ'))
          (fun pc' τ => symOldMemory p acc ps K n pc' τ μ' next') σ' b.term) b.insts none σ μ next

theorem FPMemoryProgram.at_get {p : FPMemoryProgram} {pc : Nat} {b : FPMemoryBlock} (e : p.blocks[pc]? = some b) (env : FPEnv) :
    (p.at env).blocks[pc]? = some (b.at env) := by
  show (p.blocks.map _)[pc]? = _
  rw [List.getElem?_map, e]; rfl

/-- The behavior of the new side that the end of the run describes. -/
def SEnd.Results (ρ : List Bool) (ps : List (Nat × Nat)) (p : MemoryProgram) (c : MemoryConfig) : SEnd → Prop
  | .undef => p.machine.behaviors c (.ub [])
  | .done tag xs => ∃ o, p.machine.behaviors c (.ret [] o) ∧ (o.probed ps).tag = tag ∧ SeenHold ρ xs (o.probed ps).values

theorem SEnd.results_step {ρ : List Bool} {ps : List (Nat × Nat)} {p : MemoryProgram} {c : MemoryConfig} {e : SEnd}
    {r : Step MemoryConfig MemoryObs} (st : p.StepTo c r) (h : e.Closes ρ ps r) : e.Results ρ ps p c := by
  cases e with
  | undef => cases h; exact ⟨c, ⟨0, .refl _⟩, st, rfl⟩
  | done tag xs => obtain ⟨o, rfl, a⟩ := h; exact ⟨o, ⟨c, ⟨0, .refl _⟩, st, rfl⟩, a⟩

theorem SEnd.results_next {ρ : List Bool} {ps : List (Nat × Nat)} {p : MemoryProgram} {c d : MemoryConfig} {e : SEnd}
    (st : p.StepTo c (.next d)) (h : e.Results ρ ps p d) : e.Results ρ ps p c := by
  cases e with
  | undef => exact NMachine.Undefined.of_reaches ⟨1, .cons st (.refl _)⟩ h
  | done tag xs => obtain ⟨o, a, b⟩ := h; exact ⟨o, NMachine.Returns.of_reaches ⟨1, .cons st (.refl _)⟩ a, b⟩

theorem Jump.close_next {j : Jump} {x : World} {pc : Nat} {t : Regs} (h : j.exec x.regs = .next ⟨pc, t⟩) :
    j.close (some x) = .next ⟨pc, t, x.mem⟩ := by simp only [Jump.close, h]

theorem symNewMemory_ok {env : FPEnv} (idle : env.Idle) {p : FPMemoryProgram} {acc : Nat → Nat → Nat} {ps : List (Nat × Nat)}
    {K : SEnd → Nat → Bool} : ∀ {coins : List (List Nat)} {pc : Nat} {ρ : List Bool} {next : Nat} {σ : SRegs} {μ : SMem}
    {x : World}, St ρ next σ x.regs → MemOK ρ acc μ x.mem → symNewMemory p acc ps K coins pc σ μ next = true →
      ∃ e ρ', K e ρ'.length = true ∧ Grows ρ ρ' ∧ e.Results ρ' ps (p.at env) ⟨pc, x⟩
  | [], _, _, _, _, _, _, _, _, e => by cases e
  | ns :: rest, pc, ρ, next, σ, μ, x, h, m, e => by
    simp only [symNewMemory] at e
    split at e
    · cases e
    · next b eb =>
      have get := p.at_get eb env
      have run := memoryRuns_run (compileMemory env b.insts) ns x
      rcases symMemory_ok idle (ns := ns) (.inr rfl) h m e with ⟨q, u⟩ | ⟨y, ρ', σ', μ', q, g, st, mem, k⟩
      · exact ⟨.undef, ρ, h.size ▸ u, .refl ρ, SEnd.results_step (r := .undef) (.inr ⟨_, none, get, q ▸ run, rfl⟩) rfl⟩
      · have step : (p.at env).StepTo ⟨pc, x⟩ (b.term.close (some y)) := .inr ⟨_, some y, get, q ▸ run, rfl⟩
        rcases symJump_ok st k with ⟨end', ke, he⟩ | ⟨pc', τ, t', go, ex, st'⟩
        · exact ⟨_, ρ', ke, g, SEnd.results_step step (he.closes mem)⟩
        · obtain ⟨end', ρ2, ke, g2, be⟩ := symNewMemory_ok idle (x := ⟨t', y.mem⟩) st' mem go
          rw [Jump.close_next ex] at step
          exact ⟨end', ρ2, ke, g.trans g2, SEnd.results_next step be⟩

theorem symOldMemory_ok {env : FPEnv} (idle : env.Idle) {p : FPMemoryProgram} {acc : Nat → Nat → Nat} {ps : List (Nat × Nat)}
    {K : SEnd → Bool} {P : MemoryObs → Prop} {ρ0 : List Bool}
    (hK : ∀ ρ, Grows ρ0 ρ → ∀ tag xs (o : MemoryObs), K (.done tag xs) = true → (o.probed ps).tag = tag →
      SeenHold ρ xs (o.probed ps).values → P o) :
    ∀ {n pc : Nat} {ρ : List Bool} {next : Nat} {σ : SRegs} {μ : SMem} {x : World}, Grows ρ0 ρ → St ρ next σ x.regs →
      MemOK ρ acc μ x.mem → symOldMemory p acc ps K n pc σ μ next = true → (p.at env).AllDone P n ⟨pc, x⟩
  | 0, _, _, _, _, _, _, _, _, _, e => by cases e
  | n+1, pc, ρ, next, σ, μ, x, g0, h, m, e => by
    simp only [symOldMemory] at e
    split at e
    · cases e
    · next b eb =>
      have get := p.at_get eb env
      -- Each step has the described result.
      have step : ∀ r, (p.at env).StepTo ⟨pc, x⟩ r → (∃ o, r = .done o ∧ P o) ∨
          ∃ d, r = .next d ∧ (p.at env).AllDone P n d := by
        rintro r (⟨q, _⟩ | ⟨b', z, q, run, er⟩)
        · rw [get] at q; cases q
        · rw [get] at q; cases q
          obtain ⟨ns, en⟩ := memoryRuns_iff.1 run
          rcases symMemory_ok idle (ns := ns) (.inl rfl) h m e with ⟨_, u⟩ | ⟨y, ρ', σ', μ', q, g, st, mem, k⟩
          · cases u
          · have em : z = some y := en.symm.trans q
            subst em
            have er : r = b.term.close (some y) := er
            rcases symJump_ok st k with ⟨end', ke, he⟩ | ⟨pc', τ, t', go, ex, st'⟩
            · cases end' with
              | undef => cases ke
              | done tag xs =>
                obtain ⟨o, eo, a, c⟩ := he.closes (ps := ps) mem
                exact .inl ⟨o, er.trans eo, hK ρ' (g0.trans g) _ _ o ke a c⟩
            · exact .inr ⟨_, er.trans (Jump.close_next ex),
                symOldMemory_ok idle hK (x := ⟨t', y.mem⟩) (g0.trans g) st' mem go⟩
      refine ⟨fun st => ?_, fun o st => ?_, fun d st => ?_⟩
      · rcases step _ st with ⟨_, q, _⟩ | ⟨_, q, _⟩ <;> cases q
      · rcases step _ st with ⟨_, q, a⟩ | ⟨_, q, _⟩ <;> cases q
        exact a
      · rcases step _ st with ⟨_, q, _⟩ | ⟨_, q, a⟩ <;> cases q
        exact a

/-! ## The test -/

/-- The bytes of a memory without a symbolic bit. -/
def symBytes (m : MemoryState) : SMem := fun st a => SVal.ofValue (m.bytes st a)

/-- Check the original source under reduced frame permissions, including all choices
    before any removal of unused results or replacement of large choices. -/
def FPMemoryProgram.returnsWithin (p : FPMemoryProgram) (C : MemoryContract) (w : MemoryWitness) : Bool :=
  let m := entryMemory C w.rows w.cells
  symOldMemory p m.access [] (fun _ => true) w.fuel 0 (symEntry w.regs) (symBytes m) 1

theorem FPMemoryProgram.returnsWithin_sound {p : FPMemoryProgram} {C : MemoryContract} {w : MemoryWitness}
    {env : FPEnv} (idle : env.Idle) (h : p.returnsWithin C w = true) :
    (p.at env).AllDone (fun _ => True) w.fuel (MemoryProgram.init (w.entry C)) := by
  have mem : MemOK [false] (entryMemory C w.rows w.cells).access (symBytes (entryMemory C w.rows w.cells))
      (entryMemory C w.rows w.cells) := ⟨rfl, fun _ _ => SVal.ofValue_holds _ _⟩
  exact symOldMemory_ok idle (ρ0 := [false]) (P := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    (x := ⟨entryRegs w.regs, _⟩) (.refl _) (symEntry_ok w.regs) mem h

/-- The end of the run of the new side is undefined behavior (`true`) or a return (`false`). For the report. -/
def SEnd.endsUndefined : SEnd → Bool
  | .undef => true
  | _ => false

/-- The kernel test. `w.coins` gives one execution of the new side. Each execution of the old side returns within `w.fuel`
    blocks, and no assignment of the symbolic bits lets its registers and its bytes `w.probes` permit those of the new side. `trap`
    says if the new side has undefined behavior. -/
def FPMemoryProgram.refutes (C : MemoryContract) (old new : FPMemoryProgram) (w : MemoryWitness) (trap : Bool) : Bool :=
  let m := entryMemory C w.rows w.cells
  (w.probes.all fun p => C.observes p.1) &&
    symNewMemory new m.access w.probes (fun en next => en.endsUndefined == trap &&
      symOldMemory old m.access w.probes (fun eo => eo.clash en) w.fuel 0 (symEntry w.regs) (symBytes m) next)
      w.coins 0 (symEntry w.regs) (symBytes m) 1

/-- **Soundness of refutation**, for each `FPEnv` in which a rewrite flag of one instruction alone permits nothing. -/
theorem FPMemoryProgram.refutedOn_of_refutes {C : MemoryContract} {old new : FPMemoryProgram} {w : MemoryWitness} {trap : Bool}
    {A : Regs → Prop} (legal : A (entryRegs w.regs))
    (h : FPMemoryProgram.refutes C old new w trap = true) : old.RefutedIdleOn C new A := by
  simp only [FPMemoryProgram.refutes, Bool.and_eq_true] at h
  obtain ⟨seen, h⟩ := h
  intro env idle r
  have entry : C.Entry (w.entry C).2 := entryMemory_entry C w.rows w.cells
  have st := symEntry_ok w.regs
  have mem : MemOK [false] (entryMemory C w.rows w.cells).access (symBytes (entryMemory C w.rows w.cells))
      (entryMemory C w.rows w.cells) := ⟨rfl, fun st a => SVal.ofValue_holds _ _⟩
  obtain ⟨en, ρ, src, g, be⟩ := symNewMemory_ok idle (x := ⟨entryRegs w.regs, _⟩) st mem h
  simp only [Bool.and_eq_true] at src
  obtain ⟨_, src⟩ := src
  have st' : St ρ ρ.length (symEntry w.regs) (entryRegs w.regs) :=
    ⟨rfl, g.get st.zero, fun w i => (st.holds w i).grow g⟩
  cases en with
  | undef =>
    have all := symOldMemory_ok idle (ρ0 := ρ) (P := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (x := ⟨entryRegs w.regs, _⟩)
      (.refl ρ) st' (mem.grow g) src
    obtain ⟨s, hs, al⟩ := (r (w.entry C) ⟨legal, entry⟩).2 (.ub []) be
    obtain ⟨o, eq, _⟩ := all.returns s hs
    rw [eq] at al
    exact al
  | done tag ys =>
    obtain ⟨o', bn, et, hy⟩ := be
    have all := symOldMemory_ok idle (ρ0 := ρ) (P := fun o => ¬ MemoryObsRefines C o o') (fun ρ' g' tag' xs o c eo hx al =>
      SEnd.clash_ok (g'.get st'.zero) eo hx et (hy.grow g') c (al.probed seen)) (x := ⟨entryRegs w.regs, _⟩)
      (.refl ρ) st' (mem.grow g) src
    obtain ⟨s, hs, al⟩ := (r (w.entry C) ⟨legal, entry⟩).2 (.ret [] o') bn
    obtain ⟨o, eq, no⟩ := all.returns s hs
    rw [eq] at al
    exact no (al : ([] : List Empty) = [] ∧ MemoryObsRefines C o o').2

theorem FPMemoryProgram.refuted_of_refutes {C : MemoryContract} {old new : FPMemoryProgram} {w : MemoryWitness} {trap : Bool}
    (h : FPMemoryProgram.refutes C old new w trap = true) : old.RefutedIdle C new :=
  fun env idle r => FPMemoryProgram.refutedOn_of_refutes (A := fun _ => True) trivial h env idle (fun z hz => r z hz.2)

end GMIR
