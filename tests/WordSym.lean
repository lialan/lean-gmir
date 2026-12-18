import GMIR

open GMIR WordSym

private def pair (mask : BitVec 13) (u v : Nat) : Rule :=
  let a : Expr 13 := .bin .add (.input 0) (.lit 0)
  let b := Expr.bin .and a (.lit 255)
  let d := Expr.bin .xor (.bin .and b (.lit 15)) (.input 1)
  let r := Expr.bin .xor (.bin .and (.input 0) (.lit mask)) (.input 1)
  let outer := fun (x : Expr 13) i j =>
    Expr.bin .add (.bin .mul x (.input 2)) (.bin .sub (.input i) (.input j))
  ⟨[13,13,13,13,13], .always,
    [⟨13, d, r⟩, ⟨13, outer (.bin .mul d (.lit 1)) 3 4, outer r u v⟩]⟩

example : (pair 15 3 4).Valid := check_sound _ (by decide)
example : check (pair 14 3 4) = false := by decide
example : check (pair 15 4 3) = false := by decide

private def masks {w : Nat} (m n : BitVec w) : Bool :=
  check ⟨[w], .always, [⟨w, .bin .and (.bin .and (.input 0) (.lit m)) (.lit n),
                            .bin .and (.input 0) (.lit (m &&& n))⟩]⟩

example : masks 0#1 1 ∧ masks 1#1 1 := by decide

private def maskCases (w : Nat) : Bool :=
  masks (BitVec.allOnes w) 0x55 && masks (0x55 : BitVec w) 0xaa &&
    masks (0x55 : BitVec w) 0x33

set_option maxRecDepth 4096 in
example : [8, 13, 32, 64, 256].all maskCases = true := by decide
set_option maxRecDepth 4096 in
example : masks (2^255 + 5 : BitVec 256) (2^255 + 3) := by decide

private def agrees (a b : Expr 8) := check ⟨[8,8], .always, [⟨8, a, b⟩]⟩
private def x : Expr 8 := .input 0
private def y : Expr 8 := .input 1

example : agrees (.bin .add x x) (.bin .add x x) := by decide
example : agrees (.bin .add x x) (.bin .add x y) = false := by decide
example : agrees (.abs x) (.abs x) = false := by decide
example : agrees x (.bin .smax x y) = false := by decide
example : agrees (.bin .add (.abs x) (.lit 0)) x = false := by decide
example : agrees (.bin .sub (.lit 0) x) x = false := by decide
example : agrees (.bin .add (.lit 255) (.lit 2)) (.lit 1) := by decide
example : [(.add, 0), (.or, 0), (.xor, 0), (.mul, 1), (.and, 255)].all
    (fun (op, c) => agrees (.bin op x (.lit c)) x && agrees (.bin op (.lit c) x) x)
    = true := by decide
example : agrees (.bin .sub x (.lit 0)) x := by decide

-- Dropping a poison operand can only be a one-way refinement.
example : agrees (.bin .and x (.lit 0)) (.lit 0) = false := by decide
example : agrees (.bin .mul x (.lit 0)) (.lit 0) = false := by decide
example : agrees (.bin .xor x x) (.lit 0) = false := by decide
example : agrees (.lit 0) (.bin .xor x x) = false := by decide
example : ¬(Rule.mk [8] .always [⟨8, .lit 0, .bin .xor x x⟩]).Valid :=
  Assignment.empty.refute _ 0 (by decide) (by decide) (by decide)

-- Both outputs share the same inputs. Only the second uses disjointness.
private def disjointSum (g : Guard) : Rule :=
  let a : Expr 13 := .input 0
  let b : Expr 13 := .input 1
  ⟨[13,13], g, [⟨13, a, a⟩, ⟨13, .bin .add a b, .bin .xor a b⟩]⟩

example : (disjointSum (.masks 13 0 1 false)).Valid := by
  unfold disjointSum
  wordRule 13 2

-- Without the guard, 1 + 1 differs from 1 xor 1.
example : ¬(disjointSum .always).Valid := by
  let one : Binding 13 := ⟨.val 1, ⟨0,0⟩, by simp [Facts.Contains]⟩
  let a := (Assignment.empty.bind 13 0 one).bind 13 1 one
  exact a.refute _ 1 (by decide) (by decide) (by decide +revert)

example : (single [8] .always (.bin .xor x x) (.lit 0)).Valid := by
  unfold x
  wordRule 8 1

private def refineCase (w : Nat) (first : Expr w) (op : Op) : Rule :=
  let b := Expr.bin .add first (.input 1)
  let outer := fun (a : Expr w) => Expr.bin op a (.input 2)
  let last := fun (a : Expr w) => Expr.bin .add (outer a) (.bin .sub (.input 3) (.input 4))
  ⟨[w,w,w,w,w], .always,
    [⟨w, b, .input 1⟩, ⟨w, last b, last (.input 1)⟩, ⟨w, outer b, outer (.input 1)⟩]⟩

example : (refineCase 13 (.bin .xor (.input 0) (.input 0)) .mul).Valid :=
  checkRefine_sound _ (by decide)

example : [13,32,64].all (fun w =>
    let a : Expr w := .input 0
    [Expr.bin .xor a a, .bin .and a (.lit 0), .bin .and (.lit 0) a,
     .bin .mul a (.lit 0), .bin .mul (.lit 0) a].all fun first =>
      checkRefine (refineCase w first .or)) := by decide

private def xx := Expr.bin .xor x x
private def yy := Expr.bin .xor y y
example : checkRefine ⟨[8,8], .always, [⟨8, xx, xx⟩, ⟨8, yy, .lit 0⟩]⟩ := by decide
example : checkRefine (single [8] .always (.lit 0) xx) = false := by decide
example : checkRefine (single [8] .always (.abs x) x) = false := by decide
example : checkRefine (single [8] .always x (.abs x)) = false := by decide
example : checkRefine (single [8,8] .always xx yy) = false := by decide
example : ¬(single [8,8] .always xx yy).Valid := by
  let one : Binding 8 := ⟨.val 1, ⟨0,0⟩, by simp [Facts.Contains]⟩
  exact (Assignment.empty.bind 8 0 one).refute _ 0 (by decide) (by decide) (by decide +revert)

private def guardedSum (w : Nat) (g : Guard) : Rule :=
  let a := Expr.bin (n := w) .add (.input 0) (.input 1)
  let b := Expr.bin (n := w) .or (.input 0) (.input 1)
  let outer := fun (s : Expr w) =>
    Expr.bin .add (.bin .mul s (.input 2)) (.bin .sub (.input 3) (.input 4))
  ⟨[w,w,w,w,w], g, [⟨w,a,b⟩, ⟨w,outer a,outer b⟩]⟩

example : (guardedSum 13 (.masks 13 0 1 false)).Valid :=
  checkGuard_sound _ (by decide)
example : [8,13,32,64].all (fun w =>
    let r := guardedSum w (.masks w 0 1 false)
    !check r && !checkRefine r && checkGuard r) := by decide
example : [Guard.always, .masks 13 0 2 false, .masks 13 0 1 true, .masks 8 0 1 false].all
    (fun g => !checkGuard (guardedSum 13 g)) := by decide
example : checkGuard (guardedSum 13 (.conj (.defined 13 2) (.masks 13 0 1 false))) := by decide
example : checkGuard (single [8,8] (.masks 8 0 1 false)
    (.bin .add (.bin .xor x y) y) (.bin .or (.bin .xor x y) y)) = false := by decide

private def bits := Guard.knownBits 8 0 0xf0 0x08
private def liveBits := Guard.conj bits (.defined 8 0)
example : checkGuard (single [8] (.defined 8 0) (.lit 0) xx) := by decide
example : checkGuard (single [8] bits (.lit 0) xx) = false := by decide
example : checkGuard (single [8] bits (.bin .and x (.lit 0x18)) (.lit 8)) = false := by decide
example : checkGuard (single [8] liveBits (.bin .and x (.lit 0x18)) (.lit 8)) := by decide
example : checkGuard (single [8] liveBits (.bin .and (.lit 0x18) x) (.lit 8)) := by decide
example : checkGuard (single [8] liveBits (.bin .and x (.lit 0x19)) (.lit 8)) = false := by decide
example : checkGuard (single [8] liveBits (.abs x) (.abs x)) = false := by decide
