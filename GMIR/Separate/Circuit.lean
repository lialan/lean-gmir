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
  deriving BEq, Hashable, Inhabited, Repr

abbrev Word := Array Bit

/-- A word that is `nan` if `bad` holds, and else `number`, which is no NaN in the
    format with `frac` fraction bits. -/
structure Split where
  frac : Nat
  bad : Bit
  nan : Word
  number : Word

/-- A `flip` of the old side can make two paths, one for each sign of the zero (`each`, and `few` with a small limit). With
    `loose`, it makes the sign a free bit and no second path. With `apart`, a flip that only the claim of a counterexample has
    (`isAddedFlip`) reads no zero, so it does nothing. With `numbers`, each other `flip` of the old side also reads no zero, unless
    it reads a constant zero. `short` is `each` with a smaller limit of conflicts. -/
inductive Signs
  | each | few | loose | short | apart | numbers
  deriving BEq

structure State where
  size : Nat := 1
  frees : Nat := 0
  gates : Std.HashMap (Int × Int) Lit := {}
  clauses : Array (Array Lit) := #[#[1]]
  /-- The parts of the results of floating-point operations. -/
  splits : Std.HashMap Word Split := {}
  signs : Signs := .each

/-- The conflicts of the first query. If no entry exists, a query can use all its conflicts, and 400000 take more than a minute.
    The smaller limits are about five times the conflicts that the known wrong pairs need, or more: 4417 with `loose`, 3176 with
    `each` and 6018 with `numbers`. -/
def State.conflicts (s : State) : Nat := match s.signs with
  | .few | .each => 400000
  | .loose => 23000
  | .short => 20000
  | .apart | .numbers => 30000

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

/-- `unknown` is the result of a query that used all its conflicts. -/
inductive Found
  | model (m : Model)
  | none
  | unknown

def Problem.solve (p : Problem) (facts : Array Lit) (conflicts : Nat) : IO Found :=
  IO.FS.withTempFile fun file path => do
    file.putStr s!"p cnf {p.size} {p.count + facts.size}\n"
    file.putStr p.body
    file.putStr (facts.foldl (fun text l => text ++ s!"{l} 0\n") "")
    file.flush
    let solver := ((← IO.appPath).parent.getD ".") / "cadical"
    -- The driver reads this text. A solver that does not start is an error of the installation.
    let missing (cause : String) :=
      IO.userError s!"solver cadical did not start: {solver}: {cause}"
    let found ← match ← (IO.Process.output
        { cmd := solver.toString, args := options ++ #["-c", toString conflicts, path.toString] }).toBaseIO with
      | .ok found => pure found
      | .error e => throw (missing (((toString e).splitOn "\n").headD ""))
    -- The system gives these two if it cannot load the program.
    if found.exitCode == 126 || found.exitCode == 127 then
      throw (missing s!"exit status {found.exitCode}")
    if found.exitCode != 10 then
      if found.exitCode == 20 then return .none
      if found.exitCode == 0 then return .unknown
      throw <| IO.userError s!"SAT solver: {found.exitCode} {found.stderr}"
    let mut model := Array.replicate (p.size + 1) false
    for line in found.stdout.splitOn "\n" do
      if line.startsWith "v " then
        for item in (line.drop 2).toString.splitOn " " do
          if let some n := item.toNat? then model := model.set! n true
    return .model model

/-! ## Models of a search

The driver starts a search and the check of its answer in two processes. The
first process prints each model that it finds. So the driver has the last model
also if the time limit ends the search. The second process gets this model as a
number and makes no query. The kernel checks the claim there.
-/

/-- The reason why a model is not proved to be the least one. -/
inductive Stop
  | queries
  | conflicts

inductive Mode
  /-- Solve and go on with the claim. -/
  | solve
  /-- Print each model and end the process after the search. The number is the
      limit of the queries that make the model smaller. -/
  | propose (queries : Option Nat)
  /-- Use this model of a query with `size` variables. -/
  | record (size model : Nat)
  deriving Inhabited

initialize mode : IO.Ref Mode ← IO.mkRef .solve

def propose {m : Type → Type} [MonadLiftT IO m] (queries : Option Nat) : m Unit :=
  (mode.set (.propose queries) : IO Unit)
def record {m : Type → Type} [MonadLiftT IO m] (size model : Nat) : m Unit :=
  (mode.set (.record size model) : IO Unit)

/-- Print a line at once. Lean keeps the output of a command until the command
    ends, but only in the thread of the command. -/
def printNow (line : String) : IO Unit := do
  let task ← IO.asTask (prio := .dedicated) do
    let out ← IO.getStdout
    out.putStrLn line
    out.flush
  IO.ofExcept task.get

/-- The model that the search has now. -/
def found (size model : Nat) : IO Unit := do
  if let .propose _ := ← mode.get then
    printNow s!"MODEL {size} 0x{String.ofList (Nat.toDigits 16 model)}"

/-- The end of the search. The process of a search has no other task. -/
def finish (stop : Option Stop) : IO Unit := do
  if let .propose _ := ← mode.get then
    printNow <| "SEARCH " ++ match stop with
      | none => "least"
      | some .queries => "queries"
      | some .conflicts => "conflicts"
    IO.Process.exit 0

/-- The variables that no gate defines have all the information of a model. -/
def State.free (s : State) : Array Nat := Id.run do
  let mut gate := Array.replicate (s.size + 1) false
  for (_, z) in s.gates do gate := gate.set! z.natAbs true
  return (Array.range (s.size + 1)).filter fun n => n > 1 && !gate[n]!

/-- The number of a model. `free` is `State.free`, which takes much more time. -/
def encode (free : Array Nat) (m : Model) : Nat :=
  free.foldr (fun n x => 2 * x + (if m[n]?.getD false then 1 else 0)) 0

/-- Execute the gates. A gate comes after its operands. -/
def State.decode (s : State) (model : Nat) : Model := Id.run do
  let mut gates := Array.replicate (s.size + 1) (none : Option (Lit × Lit))
  for (ab, z) in s.gates do gates := gates.set! z.natAbs (some ab)
  let mut m : Model := (Array.replicate (s.size + 1) false).set! 1 true
  let mut rest := model
  for n in [2:s.size + 1] do
    if let some (a, b) := gates[n]! then
      m := m.set! n (m.lit a && m.lit b)
    else
      m := m.set! n (rest % 2 == 1)
      rest := rest / 2
  return m

/-- The state of the reduction. `stop` is empty while each query had an answer.
    `patience` is the number of the queries without an answer that can follow.
    Such a query is slow, because it uses all its conflicts. -/
structure Reduction where
  model : Model
  facts : Array Lit
  queries : Nat
  patience : Option Nat
  stop : Option Stop := none

/-- The least value of the bits of one word, high bits first. `failed` says that
    not all of the bits can be zero. A query without an answer keeps the model. -/
def Problem.lower (p : Problem) (report : Model → IO Unit) (bits : Array Lit) (failed : Bool) :
    StateT Reduction IO Unit := do
  let r ← get
  if !bits.any r.model.lit || r.queries == 0 || r.patience == some 0 then
    set { r with
      facts := r.facts ++ bits.map fun l => if r.model.lit l then l else -l
      stop := if bits.any r.model.lit && r.patience != some 0 then some .queries else r.stop }
    return
  let zero ← if failed then pure .none else p.solve (r.facts ++ bits.map (- ·)) 4000
  let r := if failed then r else { r with queries := r.queries - 1 }
  if let .model m := zero then
    report m
    set { r with model := m, facts := r.facts ++ bits.map (- ·) }
    return
  let r := if let .unknown := zero then
    { r with stop := some (r.stop.getD .conflicts), patience := r.patience.map (· - 1) } else r
  if h : bits.size ≤ 1 then
    set { r with facts := r.facts ++ bits }
  else
    set r
    let half := bits.size / 2
    p.lower report (bits.extract half bits.size) false
    let high := (bits.extract half bits.size).any (← get).model.lit
    p.lower report (bits.extract 0 half) !high
termination_by bits.size

/-- Reduce the model to the least one in the order of `keys`. When each step has
    an answer, the result does not depend on the decisions of the solver. The
    default limit of queries depends on the size of the circuit only, and the
    default search ends after some queries without an answer. A bit without an
    answer keeps its value in the last model, so such a result is not proved to be
    the least one. -/
def leastModel (s : State) (goal : Lit) (keys : Array (Array Lit)) : IO (Option Model) := do
  let limit ← match ← mode.get with
    | .record size model =>
      let m := s.decode model
      return if size == s.size && m.lit goal then some m else none
    | .propose limit => pure limit
    | .solve => pure none
  let p := problem s
  let first ← match ← p.solve #[goal] s.conflicts with
    | .model m => pure m
    | .none => return none
    | .unknown => throw (IO.userError "conflicts")
  let free := s.free
  let report (m : Model) := found s.size (encode free m)
  report first
  let queries := limit.getD (min 400 (24000000 / (p.count + 1)))
  let patience := if limit.isSome then none else some 8
  let (_, r) ← (keys.forM (p.lower report · false)) { model := first, facts := #[goal], queries, patience }
  finish r.stop
  return some r.model

end GMIR.Separate
