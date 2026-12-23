import GMIR

/-!
The statements of Phase 2.8, B1 and B2, for a reader. Each example names the acceptance ID.
-/

open GMIR RegionCore

/-- The bytes `bs` from address 0 of store 0, which can be read. Each other byte is poison. -/
def bytes (bs : List Nat) : MemoryState where
  bytes st a := if st = 0 ∧ a < bs.length then .val (BitVec.ofNat 8 (bs.getD a 0)) else .poison
  access _ a := if a < bs.length then 1 else 0

-- 28B01: the bytes 01 23 45 67 as i32. AMDGPU is little-endian, and the importer never sets `big`.
example : (bytes [0x01, 0x23, 0x45, 0x67]).load 0 0 4 false 32 = .val 0x67452301 := by decide
example : (bytes [0x01, 0x23, 0x45, 0x67]).load 0 0 4 true 32 = .val 0x01234567 := by decide

def load (w size : Nat) (k : Extension) : MemoryEffect :=
  { kind := .load, place := .space 1, aw := 64, addr := 0, size := size, align := 1, w := w, reg := 1, extend := k }

/-- The result of an extending load of the first byte of `m` in i32, for the choice `n` of the high bits. -/
def result (m : MemoryState) (k : Extension) (n : Nat) : Value 32 :=
  k.apply 32 (m.load 0 0 1 false 8) (BitVec.ofNat 32 n)

-- 28B02: an object of one byte permits the extending load of one byte, and not a load of four bytes.
example : (bytes [0x80]).allows 1 1 0 (load 32 1 .zero).size = true := by decide
example : (bytes [0x80]).allows 1 1 0 (load 32 4 .none).size = false := by decide

-- 28B02, 28B07: the complete meaning of an extending load. The number of bytes is `size`, and each choice is a result.
example (e : MemoryEffect) (t : Nat) (A : List MemoryInst) (h : e.expand t = some A) (x : World) (a : Nat)
    (c : e.cell x.regs = some a) (p : x.mem.allows 1 e.place.view a e.size = true) (r : Option World) :
    MemoryRuns A x r ↔ ∃ n, r = some ⟨(x.regs.set (8 * e.size) t (x.mem.load e.place.store a e.size e.big (8 * e.size))).set
      e.w e.reg (e.extend.apply e.w (x.mem.load e.place.store a e.size e.big (8 * e.size)) (BitVec.ofNat e.w n)), x.mem⟩ := by
  have g := MemoryEffect.expand_runs h x r
  rw [c] at g
  simpa only [p, ite_true] using g

-- 28B03: an address that is not a multiple of the stated alignment is undefined, and a weaker alignment permits it.
def at1 : Regs := Regs.set (fun _ _ => .poison) 64 0 (.val 1)
example : ({ load 32 4 .none with align := 4 } : MemoryEffect).cell at1 = none := by decide
example : ({ load 32 4 .none with align := 1 } : MemoryEffect).cell at1 = some 1 := by decide

-- 28B05: the bytes 0x80, 0xff, 0x00 and 0x7f in s32.
example : [0x80, 0xff, 0x00, 0x7f].map (fun b => result (bytes [b]) .zero 0) =
    [.val 0x80, .val 0xff, .val 0, .val 0x7f] := by decide
example : [0x80, 0xff, 0x00, 0x7f].map (fun b => result (bytes [b]) .sign 0) =
    [.val 0xffffff80, .val 0xffffffff, .val 0, .val 0x7f] := by decide

-- 28B06: the fact of a zero extension: 24 bits are zero, and 8 bits are those of the loaded byte (register 9).
def zeros : Fact :=
  (Expr.fact (fun w q => some (.self w q)) (.resize false (.input 9 : Expr 8) : Expr 32)).getD ⟨none, []⟩
example : zeros.low 32 = 0 ∧ zeros.high 32 = 255 ∧ zeros.bit 7 = .src 7 ∧ zeros.bit 8 = .zero := by decide

-- 28B07: the same choice of the high bits gives other values than the zero extension and the sign extension.
example : result (bytes [0x80]) .any 0 = .val 0x80 ∧ result (bytes [0x80]) .any 0xffffff00 = .val 0xffffff80 ∧
    result (bytes [0x80]) .any 0x12345600 = .val 0x12345680 := by decide

-- 28B07: a statement about a bit that holds for both values of the bit is `any`.
example (b : Bit) (h : ∀ x, b.Is x fun _ => false) : b = .any := by
  cases b with
  | any => rfl
  | zero => exact absurd (h true) (by simp [Bit.Is])
  | one => exact absurd (h false) (by simp [Bit.Is])
  | src j => exact absurd (h true) (by simp [Bit.Is])

-- 28B07: a loaded poison byte stays poison with each extension and each choice.
example (k : Extension) (n : Nat) : result (bytes []) k n = .poison := by cases k <;> rfl

-- 28B08: a store to other bytes does not change the value of a repeated load.
example (m : MemoryState) (st a n w : Nat) (x : Value 32) (b : Nat) (h : b + 4 ≤ a ∨ a + n ≤ b) :
    (m.store st b 4 false x).load st a n false w = m.load st a n false w := by
  have same : ∀ i, i < n → (m.store st b 4 false x).bytes st (a + slot false n i) = m.bytes st (a + slot false n i) := by
    intro i hi
    refine MemoryState.store_other _ _ _ ?_
    rintro ⟨_, p, q⟩
    simp only [slot, Bool.false_eq_true, ite_false] at p q
    omega
  unfold MemoryState.load
  rw [List.map_congr_left fun i hi => same i (List.mem_range.1 hi)]
