import Std.Data.HashMap

/-!
Boolean circuits for the search of a separating entry.

The search states the inequality of two executions as a circuit over the bits of
the entry state and gives it to the bundled SAT solver. A model is only a
proposal. No theorem of this library uses this file, and a claim must hold for
the proposed entry under the original definitions in the kernel.

A literal is a DIMACS literal, and literal 1 is true. A bit of the old side can
depend on a choice of that side. Such a choice is universally quantified, so a
bit has a second literal which states that the value does not depend on it.
-/

namespace GMIR.Separate

abbrev Lit := Int

/-- `k` implies that the bit is `v` for each choice of the old side. If `k` is
    false and `id` is not zero, the bit is the free bit `id`, inverted by `ph`. -/
structure Bit where
  v : Lit
  k : Lit := 1
  id : Nat := 0
  ph : Lit := -1
  deriving BEq, Inhabited, Repr

abbrev Word := Array Bit

structure State where
  size : Nat := 1
  frees : Nat := 0
  gates : Std.HashMap (Int × Int) Lit := {}
  clauses : Array (Array Lit) := #[#[1]]

abbrev M := StateT State (Except String)

def maxSize : Nat := 1500000

def fresh : M Lit := do
  let n := (← get).size + 1
  if n > maxSize then throw "circuit size"
  modify fun s => { s with size := n }
  return n

def clause (c : Array Lit) : M Unit := modify fun s => { s with clauses := s.clauses.push c }

def andL (a b : Lit) : M Lit := do
  if a == b || b == 1 then return a
  if a == 1 then return b
  if a == -1 || b == -1 || a == -b then return -1
  let key := if a < b then (a, b) else (b, a)
  if let some z := (← get).gates[key]? then return z
  let z ← fresh
  modify fun s => { s with
    gates := s.gates.insert key z
    clauses := ((s.clauses.push #[-z, a]).push #[-z, b]).push #[z, -a, -b] }
  return z

def orL (a b : Lit) : M Lit := return -(← andL (-a) (-b))
def muxL (c a b : Lit) : M Lit := do
  if a == b then return a
  if c == 1 then return a
  if c == -1 then return b
  orL (← andL c a) (← andL (-c) b)
def xorL (a b : Lit) : M Lit := muxL a (-b) b
def allL (xs : Array Lit) : M Lit := xs.foldlM andL 1
def anyL (xs : Array Lit) : M Lit := return -(← allL (xs.map (- ·)))

namespace Bit

def of (v : Lit) : Bit := { v }
def tt : Bit := of 1
def ff : Bit := of (-1)
def ofBool (b : Bool) : Bit := if b then tt else ff
/-- Nothing is known about this bit. -/
def unknown : Bit := { v := -1, k := -1 }

def make (v k : Lit) (id : Nat) (ph : Lit) : Bit := if k == 1 then of v else { v, k, id, ph }

def not (a : Bit) : Bit := { a with v := -a.v, ph := -a.ph }

/-- The bit is true for each choice, or it can be true for some choice. -/
def must (a : Bit) : M Lit := andL a.k a.v
def may (a : Bit) : M Lit := orL (-a.k) a.v

def and (a b : Bit) : M Bit := do
  if a.k == 1 && b.k == 1 then return of (← andL a.v b.v)
  if a == b then return a
  if a == tt then return b
  if b == tt then return a
  if a == ff || b == ff then return ff
  let v ← andL a.v b.v
  if a.k == 1 then return make v (← orL (-a.v) b.k) b.id b.ph
  if b.k == 1 then return make v (← orL (-b.v) a.k) a.id a.ph
  let k ← anyL #[← andL a.k b.k, ← andL a.k (-a.v), ← andL b.k (-b.v)]
  return make v k 0 (-1)

def or (a b : Bit) : M Bit := return (← and a.not b.not).not

def mux (c a b : Bit) : M Bit := do
  if a == b then return a
  if c.k == 1 then
    if c.v == 1 then return a
    if c.v == -1 then return b
    let v ← muxL c.v a.v b.v
    if a.k == 1 && b.k == 1 then return of v
    let k ← muxL c.v a.k b.k
    if a.k == 1 then return make v k b.id b.ph
    if b.k == 1 then return make v k a.id a.ph
    if a.id == b.id then return make v k a.id (← muxL c.v a.ph b.ph)
    return make v k 0 (-1)
  let v ← muxL c.k (← muxL c.v a.v b.v) a.v
  let same ← allL #[a.k, b.k, -(← xorL a.v b.v)]
  return make v (← orL same (← andL c.k (← muxL c.v a.k b.k))) 0 (-1)

def xor (a b : Bit) : M Bit := do
  if a.k == 1 && b.k == 1 then return of (← xorL a.v b.v)
  let v ← xorL a.v b.v
  if a.k == 1 then return make v b.k b.id (← xorL b.ph a.v)
  if b.k == 1 then return make v a.k a.id (← xorL a.ph b.v)
  if a.id == b.id && a.id != 0 then
    -- One choice bit cancels itself where it selects both operands.
    let both ← andL a.k b.k
    return make (← muxL both v (← xorL a.ph b.ph)) (← orL both (← andL (-a.k) (-b.k))) 0 (-1)
  return make v (← andL a.k b.k) 0 (-1)

end Bit

open Bit

def allB (xs : Word) : M Bit := xs.foldlM Bit.and tt
def anyB (xs : Word) : M Bit := return (← allB (xs.map Bit.not)).not

def bits (w : Nat) (n : Nat) : Word := (Array.range w).map fun i => ofBool (n.testBit i)
def bitsInt (w : Nat) (n : Int) : Word := bits w (n % (2 ^ w : Nat)).toNat

def variables (w : Nat) : M Word := (Array.range w).mapM fun _ => return of (← fresh)

/-- Bits that the old side can choose. Each has its own identity. -/
def choices (w : Nat) : M Word := (Array.range w).mapM fun _ => do
  let id := (← get).frees + 1
  modify fun s => { s with frees := id }
  return { v := -1, k := -1, id }

def resize (x : Word) (w : Nat) (signed := false) : Word :=
  if w ≤ x.size then x.extract 0 w
  else x ++ Array.replicate (w - x.size) (if signed then x.back! else ff)

/-- Keep the high end. New low bits are zero. -/
def align (x : Word) (w : Nat) : Word :=
  if w ≤ x.size then x.extract (x.size - w) x.size else Array.replicate (w - x.size) ff ++ x

def drop (x : Word) (n : Nat) : Word := x.extract n x.size
def take (x : Word) (n : Nat) : Word := x.extract 0 n
def msb (x : Word) : Bit := x.back?.getD ff

def zipM (f : Bit → Bit → M Bit) (x y : Word) : M Word := (x.zip y).mapM fun (a, b) => f a b
def select (c : Bit) (x y : Word) : M Word := do
  if c == tt then return x
  if c == ff then return y
  zipM (Bit.mux c) x y
def equal (x y : Word) : M Bit := do allB (← zipM (fun a b => return (← Bit.xor a b).not) x y)
def less (x y : Word) : M Bit :=
  (x.zip y).foldlM (fun lt (a, b) => do Bit.mux (← Bit.xor a b) b lt) ff

/-- The sum or the difference with the carry or the borrow. -/
def adder (x y : Word) (sub : Bit := ff) (incoming : Bit := ff) : M (Word × Bit) := do
  let mut carry ← Bit.xor sub incoming
  let mut out := #[]
  for (a, b) in x.zip y do
    let b ← Bit.xor sub b
    let d ← Bit.xor a b
    out := out.push (← Bit.xor d carry)
    carry ← Bit.mux d carry a
  return (out, ← Bit.xor sub carry)
def add (x y : Word) : M Word := return (← adder x y).1
def sub (x y : Word) : M Word := return (← adder x y tt).1
def negate (x : Word) : M Word := sub (bits x.size 0) x
def plus (x : Word) (n : Int) : M Word := add x (bitsInt x.size n)

def constant (x : Word) : Bool := x.all fun b => b.k == 1 && b.v.natAbs == 1

def product (x y : Word) : M Word := do
  let (x, y) := if constant x then (y, x) else (x, y)
  let mut out := bits x.size 0
  for h : i in [0:y.size] do
    if y[i] != ff then
      let term ← (take x (x.size - i)).mapM (Bit.and y[i])
      out ← add out (Array.replicate i ff ++ term)
  return out

def shiftBy (x count : Word) (right := false) (signed := false) : M Word := do
  let w := x.size
  let mut x := x
  for i in [0:(w - 1).log2 + 1] do
    if h : i < count.size ∧ 1 < w then
      let n := 2 ^ i
      x ← select (count[i]'h.1) (if right then resize (drop x n) w signed
        else take (Array.replicate n ff ++ x) w) x
  return x

/-- Restoring division. A signed quotient rounds toward zero. -/
def divide (x y : Word) (signed := false) : M (Word × Word) := do
  let a ← if signed then select (msb x) (← negate x) x else pure x
  let b ← if signed then select (msb y) (← negate y) y else pure y
  let mut q := #[]
  -- One more bit holds the shifted remainder of a divisor with a high bit.
  let mut rem := bits (a.size + 1) 0
  let den := resize b (a.size + 1)
  for bit in a.reverse do
    rem := #[bit] ++ take rem a.size
    let (reduced, borrow) ← adder rem den tt
    q := q.push borrow.not
    rem ← select borrow rem reduced
  let mut quotient := q.reverse
  rem := take rem a.size
  if signed then
    quotient ← select (← Bit.xor (msb x) (msb y)) (← negate quotient) quotient
    rem ← select (msb x) (← negate rem) rem
  return (← select (← anyB y) quotient (bits x.size 0), rem)

/-! ## Solver -/

/-- The bundled solver runs without its local search and its random decisions. -/
def options : Array String := #["-q", "--plain", "--walk=false", "--walknonstable=false",
  "--warmup=false", "--lucky=false", "--luckyearly=false", "--luckylate=false",
  "--luckyassumptions=false", "--randec=false", "--randecfocused=false", "--randecstable=false",
  "--rephase=0", "--shuffle=false", "--shufflequeue=false", "--shufflescores=false",
  "--shufflerandom=false", "--sweep=false", "--sweeprand=false"]

abbrev Model := Array Bool

def Model.lit (m : Model) (l : Lit) : Bool := (m[l.natAbs]?.getD false) != decide (l < 0)
def Model.word (m : Model) (x : Word) : Nat :=
  x.foldr (fun b n => 2 * n + (if m.lit b.v then 1 else 0)) 0

structure Problem where
  size : Nat
  count : Nat
  body : String

def problem (s : State) : Problem where
  size := s.size
  count := s.clauses.size
  body := s.clauses.foldl (init := "") fun text c =>
    c.foldl (fun text l => text ++ toString l ++ " ") text ++ "0\n"

/-- An exhausted conflict budget and an unsatisfiable query both give no model. -/
def Problem.solve (p : Problem) (facts : Array Lit) (conflicts := 400000) : IO (Option Model) :=
  IO.FS.withTempFile fun file path => do
    file.putStr s!"p cnf {p.size} {p.count + facts.size}\n"
    file.putStr p.body
    file.putStr (facts.foldl (fun text l => text ++ s!"{l} 0\n") "")
    file.flush
    let solver := ((← IO.appPath).parent.getD ".") / "cadical"
    -- The driver reads this text and reports it as the reason of the verdict.
    unless ← solver.pathExists do
      throw <| IO.userError s!"solver cadical not found at {solver}"
    let found ← IO.Process.output
      { cmd := solver.toString, args := options ++ #["-c", toString conflicts, path.toString] }
    if found.exitCode != 10 then
      if found.exitCode == 20 || found.exitCode == 0 then return none
      throw <| IO.userError s!"SAT solver: {found.exitCode} {found.stderr}"
    let mut model := Array.replicate (p.size + 1) false
    for line in found.stdout.splitOn "\n" do
      if line.startsWith "v " then
        for item in (line.drop 2).toString.splitOn " " do
          if let some n := item.toNat? then model := model.set! n true
    return some model

/-- The least value of the bits of one word, high bits first. `failed` says that
    not all of the bits can be zero. A query without an answer keeps the model. -/
def Problem.lower (p : Problem) (bits : Array Lit) (failed : Bool) :
    StateT (Model × Array Lit × Nat) IO Unit := do
  let (model, facts, queries) ← get
  if !bits.any model.lit || queries == 0 then
    set (model, facts ++ bits.map fun l => if model.lit l then l else -l, queries)
    return
  let zero ← if failed then pure none else p.solve (facts ++ bits.map (- ·)) 4000
  let queries := if failed then queries else queries - 1
  if let some m := zero then
    set (m, facts ++ bits.map (- ·), queries)
  else if h : bits.size ≤ 1 then
    set (model, facts ++ bits, queries)
  else
    set (model, facts, queries)
    let half := bits.size / 2
    p.lower (bits.extract half bits.size) false
    let high := (bits.extract half bits.size).any (← get).1.lit
    p.lower (bits.extract 0 half) !high
termination_by bits.size

/-- Reduce the model to the least one in the order of `keys`. When each step has
    an answer, the result does not depend on the decisions of the solver. The
    limit of queries depends on the size of the circuit only. A bit without an
    answer keeps its value in the last model, so such a result is not always the
    least one. The solver options make it the same in each run. -/
def Problem.leastModel (p : Problem) (facts : Array Lit) (keys : Array (Array Lit)) :
    IO (Option Model) := do
  let some first ← p.solve facts | return none
  let queries := min 400 (24000000 / (p.count + 1))
  let reduce : StateT (Model × Array Lit × Nat) IO Unit := keys.forM (p.lower · false)
  let (_, model, _) ← reduce (first, facts, queries)
  return some model

end GMIR.Separate
