import GMIR.Region

/-! Single-wave observations of straight-line AMDGPU bank legalization.
  EXEC is fixed. Inactive VGPR contents are arbitrary. An active lane
  witnessing a read is supplied explicitly, including for readfirstlane. -/
namespace GMIR.BankLegalize

variable {n w : Nat}

def broadcast (exec : Fin n → Bool) (x : Value w) (inactive : Fin n → Value w)
    (i : Fin n) : Value w := if exec i then x else inactive i

def low (x : Value w) : Value 16 := resizeVal false x

/-- A store writes only its MMO width, even when its carrier is an i32. -/
def store (p : Value 64) (x : Value 32) := (p, low x)

theorem lowExt (x : Value 16) (h : BitVec 32) : low (anyext x h) = x := by
  cases x with
  | poison => rfl
  | val x =>
    simp only [low, anyext, resizeVal, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)]

theorem promoted (x y : Value 16) (a b : BitVec 32) :
    low (add (anyext x a) (anyext y b)) = add x y := by
  have distribute (u v : Value 32) : low (add u v) = add (low u) (low v) := by
    cases u <;> cases v <;> simp [low, resizeVal, add, strict, BitVec.setWidth_add _ _ (by decide : 16 ≤ 32)]
  rw [distribute, lowExt, lowExt]

/-- The argument pair is the two results of the common kernarg load.
    All ANYEXT choices, including both store carriers, are independent. -/
theorem addStore (exec : Fin n → Bool) (i : Fin n) (active : exec i = true)
    (arg p : Value 64) (k : Value 16) (a b s t : BitVec 32) (off : Fin n → Value 32) :
    store p (anyext (add (low arg) k) s) =
    store p (broadcast exec (anyext (low (add (anyext (low arg) a) (anyext k b))) t) off i) := by
  simp only [broadcast, active, ↓reduceIte, store, lowExt, promoted]

/-- Parametric in the common FP mode and result policy. No algebraic
    assumption on multiplication, argument order, NaNs or signed zero. -/
theorem mulStore (exec : Fin n → Bool) (i : Fin n) (active : exec i = true)
    (mul : Value 16 → Value 16 → Value 16) (arg p : Value 64) (k : Value 16)
    (s t : BitVec 32) (offX offY : Fin n → Value 16) :
    store p (anyext (mul (low arg) k) s) =
    store p (anyext (mul (broadcast exec (low arg) offX i) (broadcast exec k offY i)) t) := by
  simp only [broadcast, active, ↓reduceIte, store, lowExt]

/-- The source of each readfirstlane is uniform. The equality holds at
    any active index, in particular the first one. Keep all return words. -/
theorem maskReturn (words : Nat) (exec : Fin n → Bool) (first : Fin n)
    (active : exec first = true) (p mask : Value (32 * words))
    (split : Value (32 * words) → Fin words → Value 32)
    (off : Fin words → Fin n → Value 32) :
    split (band p mask) =
    fun j => broadcast exec (split (band p mask) j) (off j) first := by
  funext j
  simp [broadcast, active]

/-- Offsets are bytes in the same integral p1 object. A snapshot is taken
    before any write, even if source and destination overlap. Readability,
    alignment and the absence of concurrent observers are external premises. -/
abbrev Snapshot := Nat → Value 64
abbrev Choices := Nat → BitVec 64
abbrev Writes := List (Nat × Value 64)

def loadWords (m : Snapshot) (start count : Nat) :=
  (List.range count).map (fun j => m (start + 8 * j))

def freezeWords (xs : List (Value 64)) (choices : Choices) :=
  xs.zipWith freeze ((List.range 7).map choices)

def writes (base : Nat) (xs : List (Value 64)) : Writes :=
  xs.zipWith (fun x j => (base + j * 8, x)) (List.range xs.length)

def splitStores (xs : List (Value 64)) : Writes :=
  writes 0 (xs.take 2) ++ writes 16 ((xs.drop 2).take 2) ++
  writes 32 ((xs.drop 4).take 2) ++ writes 48 (xs.drop 6)

/-- Extra read at offset 56 requires a readable 64-byte footprint. The
    eighth word is never frozen or stored. Choices are shared by lane,
    with no equality constraint between different lanes. -/
theorem widenFreeze (m : Snapshot) (c : Choices) :
    writes 0 (freezeWords (loadWords m 0 7) c) =
    splitStores (freezeWords (loadWords m 0 8) c) := by rfl

/-- The old seven-lane vector freeze and seven individual scalar freezes
    have the same indexed choice witnesses, even for poison inputs. -/
theorem scalarFreeze (m : Snapshot) (c : Choices) :
    splitStores (freezeWords ((loadWords m 0 8).take 7) c) =
    splitStores ((List.range 7).map (fun i => freeze (m (8*i)) (c i))) := by rfl

theorem splitFreeze (m : Snapshot) (c : Choices) :
    splitStores (freezeWords (loadWords m 0 8) c) =
    splitStores (freezeWords (loadWords m 0 2 ++ loadWords m 16 2 ++
      loadWords m 32 2 ++ loadWords m 48 2) c) := by rfl

end GMIR.BankLegalize
