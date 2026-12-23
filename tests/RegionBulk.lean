import GMIR

/-!
The statements of Phase 2.8, D1, for a reader: copies, moves and fills of a fixed length (28D01 to 28D04). Each example names
the acceptance ID.
-/

open GMIR RegionCore

/-- The bytes 1, 2, 3, 4, 5 at the addresses 8 to 12. Each other byte is 0xee, and only the five bytes can be used. -/
def five : MemoryState where
  bytes _ a := if 8 ≤ a ∧ a < 13 then .val (BitVec.ofNat 8 (a - 7)) else .val 0xee
  access _ a := if 8 ≤ a ∧ a < 13 then 2 else 0

/-- The address `8 + r` in the register `r`. -/
def places : Regs := fun w r => .val (BitVec.ofNat w (8 + r))

def use (kind : MemoryKind) (at' size reg : Nat) : MemoryInst :=
  .access { kind := kind, place := .space 1, aw := 64, addr := at', size := size, align := 1, w := 8 * size, reg := reg }

/-- The five bytes and the next one after some instructions, or `none` for undefined behavior. -/
def after (A : List MemoryInst) : Option (List (Value 8)) :=
  (runFixed A ⟨places, five⟩).map fun x => (List.range 6).map fun i => x.mem.bytes 0 (8 + i)

-- 28D02: four bytes move up by 1, and four bytes move down by 1. The byte behind the range stays.
example : after [use .load 0 4 20, use .store 1 4 20] = some [.val 1, .val 1, .val 2, .val 3, .val 4, .val 0xee] := by decide +kernel
example : after [use .load 1 4 20, use .store 0 4 20] = some [.val 2, .val 3, .val 4, .val 5, .val 5, .val 0xee] := by decide +kernel
-- 28D02: byte after byte in the wrong order is not the move.
example : after ((List.range 4).flatMap fun k => [use .load k 1 20, use .store (k + 1) 1 20]) =
    some [.val 1, .val 1, .val 1, .val 1, .val 1, .val 0xee] := by decide +kernel
-- 28D01: a range with one byte outside the object is undefined, also if the other bytes are permitted.
example : after [use .load 0 4 20, use .store 2 4 20] = none := by decide +kernel

-- 28D02: what the load and the store of the importer do, for each length, each memory and each pair of addresses.
example {n : Nat} (e : MemoryEffect) (he : e.kind = .load) (hs : e.size = n) (hb : e.big = false) (dst : Place) (aw addr align : Nat)
    (x : World) (hw : e.w = 8 * n)
    (keep : ∀ v, (e.target dst aw addr align).cell (x.regs.set e.w e.reg v) = (e.target dst aw addr align).cell x.regs) :
    runFixed [.access e, .access (e.target dst aw addr align)] x =
      match e.cell x.regs, (e.target dst aw addr align).cell x.regs with
      | some a, some b => if x.mem.allows 1 e.place.view a n = true ∧ x.mem.allows 2 dst.view b n = true then
          some ⟨x.regs.set e.w e.reg (x.mem.load e.place.store a n false e.w), x.mem.moved dst.store b e.place.store a n⟩ else none
      | _, _ => none := move_runs e he hs hb dst aw addr align x hw keep

-- 28D01: each byte outside the destination keeps its value, and a byte inside gets the byte at the same place of the source.
example (m : MemoryState) (st' b st a n t c : Nat) (out : ¬ (t = st' ∧ b ≤ c ∧ c < b + n)) :
    (m.moved st' b st a n).bytes t c = m.bytes t c := by simp [MemoryState.moved, out]
example (m : MemoryState) (st' b st a n i : Nat) (hi : i < n) (full : m.defined st a n = true) :
    (m.moved st' b st a n).bytes st' (b + i) = m.bytes st (a + i) := by
  simp [MemoryState.moved, full, hi, Nat.add_sub_cancel_left]

/-- The test of a copy of four bytes from the address in register 1 to the address in register 0. -/
def test : CopyTest := { w := 64, n := 4, d := 0, s := 1, t := 2, u := 3, a := 4, e := 5, k := 6, c := 7, m := 8 }
def passes (d s : Nat) (strict := false) : Bool := (runFixed (test.program strict 9 10) ⟨fun w r => .val (BitVec.ofNat w (if r = 0 then d else s)), five⟩).isSome

-- 28D03: equal ranges and ranges without a common byte are permitted. Each other overlap is undefined.
example : [(8, 8), (8, 12), (12, 8), (8, 11), (11, 8), (8, 9)].map (fun x => passes x.1 x.2) =
    [true, true, true, false, false, false] := by decide +kernel
-- 28D01: LangRef has two answers for equal ranges of an inline copy. The strict test does not permit them.
example : [(8, 8), (8, 12), (12, 8), (8, 11), (11, 8), (8, 9)].map (fun x => passes x.1 x.2 true) =
    [false, true, true, false, false, false] := by decide +kernel
-- 28D03: the test has the words of LangRef, "must either be equal or non-overlapping".
example {w n : Nat} (strict : Bool) (p q : BitVec w) (pos : 0 < n) (hp : p.toNat + n ≤ 2 ^ w) (hq : q.toNat + n ≤ 2 ^ w) :
    CopyTest.permits strict n p q ↔ strict = false ∧ p = q ∨ p.toNat + n ≤ q.toNat ∨ q.toNat + n ≤ p.toNat :=
  CopyTest.permits_iff strict p q pos hp hq
example (x : CopyTest) (strict : Bool) (o z : Nat) (pos : 0 < x.n) (small : 2 * x.n ≤ 2 ^ x.w) (new : (x.fresh o z).Nodup) (hd : x.d ∉ x.fresh o z)
    (hs : x.s ∉ x.fresh o z) (y : World) (p q : BitVec x.w) (ep : y.regs x.w x.d = .val p) (eq : y.regs x.w x.s = .val q)
    (no : ¬ CopyTest.permits strict x.n p q) : runFixed (x.program strict o z) y = none := by
  have h := x.program_runs strict o z pos small new hd hs y
  rw [ep, eq] at h
  exact h.2 no

-- 28D03, 28D01: the rule for a copy whose ranges are not known. The rest of the block has one proof for each case.
example {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D : Rel} {J J₁ J₂ : MemRel} {bo bn : MemoryBlock} (x : CopyTest)
    (ok : (x.stands J && (x.equal J).implies J₁ && (x.apart J).implies J₂) = true)
    (same : MemoryBlockSim C Γ Λ D J₁ bo bn) (far : MemoryBlockSim C Γ Λ D J₂ bo bn) : MemoryBlockSim C Γ Λ D J bo bn :=
  .cases x ok same far

-- 28D04: each byte of the filled range is the byte, for each length, and the neighbors stay.
example {n : Nat} (e : MemoryEffect) (he : e.kind = .store) (hs : e.size = n) (hb : e.big = false) (hw : e.w = 8 * n) (b : Value 8)
    (x : World) (hv : ∀ i, i < n → byteOf (x.regs e.w e.reg) i = b) : e.run x = match e.cell x.regs with
      | some a => if x.mem.allows 2 e.place.view a n = true then some ⟨x.regs, x.mem.filled e.place.store a n b⟩ else none
      | none => none := fill_runs e he hs hb hw b x hv
example {n i : Nat} (x : Value 8) (hi : i < n) : byteOf (fillValue n x) i = x := fillValue_byte x hi
example (m : MemoryState) (st b n t c : Nat) (x : Value 8) (out : ¬ (t = st ∧ b ≤ c ∧ c < b + n)) :
    (m.filled st b n x).bytes t c = m.bytes t c := by simp [MemoryState.filled, out]

-- 28D05: a choice without a user has no effect on the relation of the memories.
example {D D' : Rel} {i : ChoiceInst} (ok : (i.chooses && frameOK D [i.def] [] [] [] [] D') = true) : ChoicesSim D [i] [] D' := .oldSite ok

-- 28D11: a choice that nobody reads can be removed from the source before the enumeration.
example {C : MemoryContract} {K : Nat} {p : MemoryProgram} (ok : p.unread C K = true) : (p.without K).Refines C p :=
  MemoryProgram.without_refines ok
example {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness} (K : Nat)
    (ok : (old.unread C K && MemoryProgram.refutes C (old.without K) new w) = true) : ¬ old.Refines C new :=
  MemoryProgram.not_refines_without K ok
