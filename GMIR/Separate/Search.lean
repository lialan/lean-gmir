import GMIR.Separate.Path
import GMIR.Quote
import GMIR.ResultFacts
import GMIR.EntryContract
import GMIR.FPMemory

/-!
The queries of the generated refutations. Each one states the inequality of the
two complete sides over the entry state, takes the least model and returns the
entry state and the choices of the new side. A generated file must prove its
claim for this state with the original definitions, in the kernel.

`none` of the queries has a verdict. An unsatisfiable query, an exhausted
conflict budget and an operation without a circuit all give an error, and the
claim stays open.
-/

namespace GMIR.Separate
open Lean GMIR.Separate.Bit

def nothing := "no separating entry"

def missing {α : Type} (why := nothing) : IO α := throw (IO.userError why)

/-- Build the query, solve it and read the model. `keys` orders the least model. -/
def answer {α : Type} (build : S (Lit × Array (Array Lit) × (Model → α))) (signs := Signs.each) : IO α := do
  match build {} { signs } with
  | .error why => missing why
  | .ok (((goal, keys, read), _), s) =>
    if goal == -1 then missing
    let keys := keys.map (·.filter fun l => l.natAbs > 1)
    let some model ← leastModel s goal keys | missing
    return read model

def literals (x : Word) : Array Lit := x.map (·.v)

/-- The old side has a `flip` for each read of a value with `nsz`, and each one can double the paths. If there are many, look
    first for an entry whose difference does not depend on the sign of a zero (`Signs.loose`), and then use all paths. If these
    forms stop at a limit, look for an entry where no added flip reads a zero (`Signs.apart`): there the flips do nothing. If the
    flips of the operands still make too many paths, they read no zero either (`Signs.numbers`). If `loose` used all its conflicts,
    the query with all paths has a small limit too (`Signs.short`), and the forms after it follow. Another query that used all its
    conflicts has no repetition in another form. The error names the limit of the queries with the flips. -/
def withSigns {α : Type} (signs : Bool) (query : Signs → IO α) : IO α := do
  unless signs do return ← query .each
  let mut why := nothing
  let mut last := nothing
  for next in [Signs.few, .loose, .each, .apart, .numbers] do
    if next == .each && why != "paths" || next == .numbers && last != "paths" then continue
    let form := if next == .each && last == "conflicts" then .short else next
    match ← (query form).toBaseIO with
    | .ok x => return x
    | .error e =>
      let text := toString e
      unless [nothing, "paths", "conflicts", "circuit size"].contains text do throw e
      if text == "conflicts" && form != .loose && form != .short then throw e
      last := text
      match form with
      | .few | .each | .short =>
        if text == nothing then throw e
        why := text
      | _ => pure ()
  missing why

/-- An entry register. The contract can give its greatest value. -/
structure Entry where
  w : Nat
  reg : Nat
  most : Option Nat := none

structure Inputs where
  file : File
  absent : Array Lit
  words : Array (Entry × Lit × Word)

/-- `notNullB`: no pointer in the units of the target is `-k`, for each offset `k`. -/
def assumeNotNull (words : Array (Entry × Lit × Word)) (P : PointerPremise) : M Unit := do
  for k in P.all do
    let null := (2 ^ 64 - k % 2 ^ 64) % 2 ^ 64
    match P.units with
    | .whole => for (a, _, x) in words do
        if a.w == 64 then clause #[-(← isValue x null).v]
    | .words =>
      let units := words.flatMap fun (a, _, x) =>
        if a.w == 64 then #[x.extract 0 32, x.extract 32 64] else if a.w == 32 then #[x] else #[]
      let rows ← units.mapM fun x => return ((← isValue x (null % 2 ^ 32)).v, (← isValue x (null / 2 ^ 32)).v)
      for (low, _) in rows, i in [0:rows.size] do
        for (_, high) in rows, j in [0:rows.size] do
          if i != j then clause #[-low, -high]

/-- Unknown registers. With `poison`, the query can leave a register undefined. -/
def inputs (entries : List Entry) (poison : Bool) (pointers : Option PointerPremise := none) : M Inputs := do
  let mut out : Inputs := ⟨{}, #[], #[]⟩
  for e in entries do
    let x ← variables e.w
    if let some n := e.most then clause #[(← below x (n + 1)).v]
    let gone ← if poison then fresh else pure (-1)
    out := ⟨out.file.insertIfNew (e.w, e.reg) ⟨of (-gone), x⟩, out.absent.push gone, out.words.push (e, gone, x)⟩
  if let some P := pointers then assumeNotNull out.words P
  return out

def Inputs.keys (i : Inputs) : Array (Array Lit) :=
  #[i.absent] ++ i.words.map fun (_, _, x) => literals x

/-- The defined registers. A register that the list does not have is poison. -/
def Inputs.regs (i : Inputs) (m : Model) : List (Nat × Nat × Nat) :=
  (i.words.filter fun (_, gone, _) => !m.lit gone).toList.map fun (e, _, x) => (e.w, e.reg, m.word x)

/-! ## Rewrites -/

/-- The operands that must be numbers before a mismatch of an output counts. -/
structure Numbers where
  subject : Rule
  finite : List Nat
  groups : List (List Nat)

/-- The value and the index of each poison input. The proof of a source choice
    has the premise that each input in `quiet` is a quiet NaN. With `lanes`, output
    0 must differ at the index of output 1, and the index must be below `lanes`. -/
def rewrite (r : Rule) (poison : Bool) (numbers : Option Numbers := none) (quiet : List Nat := [])
    (lanes : Option Nat := none) :
    IO (List Nat × List Nat) := answer do
  let i ← inputs (r.inputs.zipIdx.map fun (w, k) => { w, reg := k }) poison
  for k in quiet do
    let some (e, gone, x) := i.words[k]? | throw "input index"
    let f ← ieeeFormat e.w
    clause #[-gone]
    clause #[(← isNaN f x).v]
    clause #[(quietBit f x).v]
  let value : Reader := i.file.read
  let word (w k : Nat) : M Word := return (← value w k).x
  let guard ← guardHolds value word r.guard
  let mut bad := -1
  for (o, k) in r.outputs.zipIdx.take (if lanes.isSome then 1 else r.outputs.length) do
    let d ← compareValue (← expr value o.src) (← expr value o.dst) {}
    let mut here := d.bad
    if let some n := numbers then
      let some group := n.groups[k]? | throw "operand groups"
      for j in group do
        let some o := n.subject.outputs[j]? | throw "operand index"
        let v ← expr value o.src
        let f ← ieeeFormat o.width
        let nan ← isNaN f v.x
        let inf ← isInf f v.x
        let special := if n.finite.contains j then #[nan, inf] else #[nan]
        here ← andL here (← Bit.or v.ok.not (← anyB special).not).v
    bad ← orL bad here
  if let some n := lanes then
    let some o := r.outputs[1]? | throw "insert index"
    let a ← expr value o.src
    let b ← expr value o.dst
    bad ← allL #[bad, ← a.ok.must, ← b.ok.must, ← (← equal a.x b.x).must, ← (← below a.x n).must]
  return (← andL guard.v bad, i.keys, fun m =>
    (i.words.toList.map fun (_, _, x) => m.word x,
     (List.range i.absent.size).filter fun k => m.lit i.absent[k]!))

/-! ## Choices, floating-point sites and memory -/

abbrev Registers := List (Nat × Nat × Nat)
abbrev Coins := List (List Nat)

/-- One row for each step, and one number for each instruction. A row ends with its last nonzero number. -/
def coinsOf (s : Shared) (rows count : Nat) (m : Model) : Coins :=
  (List.range rows).map fun t =>
    let row := (List.range count).map fun i => s.coins.fold (init := 0) fun n (r, j, k) l =>
      if r == t && i == j && m.lit l then n + 2 ^ k else n
    (row.reverse.dropWhile (· == 0)).reverse

def coinKeys (s : Shared) : Array (Array Lit) := Id.run do
  let before (a b : Nat × Nat × Nat) : Bool :=
    a.1 < b.1 || a.1 == b.1 && (a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.2.2 < b.2.2)
  let mut out : Array ((Nat × Nat) × Array Lit) := #[]
  for ((r, i, _), l) in s.coins.toArray.qsort fun a b => before a.1 b.1 do
    if out.back?.any (·.1 == (r, i)) then out := out.modify (out.size - 1) fun (k, ls) => (k, ls.push l)
    else out := out.push ((r, i), #[l])
  return out.map (·.2)

def longest (blocks : List Straight) : Nat := (blocks.map (·.items.length)).foldl max 0

/-- The bits of the outputs that differ for each choice of the old side. The
    first literal is for an output that only the new side leaves undefined. -/
def plainBits (old new : Path) : S (Lit × Array (Array Lit)) := do
  let (some (.ret _ xs), some (.ret _ ys)) := (old.ended, new.ended) | return (-1, #[])
  let mut gone := -1
  let mut out := #[]
  for ((w, r), (w', r')) in xs.zip ys do
    let a ← old.regs.read w r
    let b ← new.regs.read w' r'
    let shown ← a.ok.must
    gone ← orL gone (← andL shown (← b.ok.not.must))
    let both ← andL shown (← b.ok.must)
    out := out.push (← (a.x.zip b.x).mapM fun (x, y) => do
      allL #[both, x.k, y.k, ← xorL x.v y.v])
  return (gone, out)

/-- With `plain`, one output must differ for each choice of the old side. The
    last number is a position of a bit that differs. -/
def flows (old new : List Straight) (entries : List Entry) (poison : Bool) (fuel : Nat)
    (plain := false) (pointers : Option PointerPremise := none) (signs := Signs.each) :
    IO (Registers × Coins × Nat) := answer (signs := signs) do
  let i ← inputs entries poison pointers
  let after ← walkPaths true new i.file fuel
  let before ← walkPaths false old i.file fuel
  let mut goal ← separated before after
  let mut places : Array (Array Lit) := #[]
  if plain then
    let (#[p], #[q]) := (before, after) | throw "paths"
    let (gone, here) ← plainBits p q
    goal ← andL goal (← orL gone (← anyL here.flatten))
    places := here
  let s ← get
  let found := places
  return (goal, i.keys ++ coinKeys s, fun m =>
    (i.regs m, coinsOf s fuel (longest new) m,
     (found.findSome? fun ls => ls.findIdx? m.lit).getD 0))

def choice (old new : ChoiceProgram) (entries : List Entry) (poison := false) (fuel := 1)
    (pointers : Option PointerPremise := none) : IO (Registers × Coins × Nat) := do
  let form (p : ChoiceProgram) := p.blocks.map fun b => ⟨b.insts.map .choice, b.term⟩
  try flows (form old) (form new) entries poison fuel true pointers
  catch _ => flows (form old) (form new) entries poison fuel false pointers

def floating (old new : FPProgram) (entries : List Entry) (fuel := 1) (pointers : Option PointerPremise := none)
    (signs := false) : IO (Registers × Coins × Nat) :=
  let form (p : FPProgram) := p.blocks.map fun b => ⟨b.insts.map .site, b.term⟩
  withSigns signs fun signs => flows (form old) (form new) entries false fuel false pointers signs

def memoryItem : MemoryInst → Item
  | .pure i => .choice i
  | .access e => .access e

/-- Registers, permissions, bytes, choices of the new side and written bytes. -/
abbrev MemoryAnswer :=
  Registers × List (Nat × Nat × Nat × Nat) × List (Nat × Nat × Nat) × Coins × List (Nat × Nat)

def MemoryAnswer.witness : MemoryAnswer → MemoryWitness
  | (regs, rows, cells, coins, probes) => ⟨regs, rows, cells, coins.length, coins, probes⟩

/-- Join adjacent bytes with one permission. -/
def joinRows (rows : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) :=
  rows.foldr (init := []) fun (st, a, level) out => match out with
    | (st', b, n, level') :: rest =>
      if st == st' && a + 1 == b && level == level' then (st, a, n + 1, level) :: rest
      else (st, a, 1, level) :: out
    | [] => [(st, a, 1, level)]

def ordered (xs : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  (xs.eraseDups.toArray.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1).toList

/-- With `normal`, the new side has no undefined behavior. With `blocks`, it can read the block of each load of the old
    side. With `origins`, it can access the bytes between the accesses of one group of the old side. With `object`, the state
    has an object for the pointer, and the accesses are at `places`. `widths` has the index width of a group. -/
def memoryForms (old new : List Straight) (entries : List Entry) (normal := false) (fuel := 1)
    (hidden : List Nat := []) (blocks := false) (pointers : Option PointerPremise := none)
    (signs := Signs.each) (origins widths : List (Nat × Nat) := []) (object : Option ObjectPremise := none)
    (places : List Place := []) : IO MemoryAnswer :=
  answer (signs := signs) do
    let i ← inputs entries false pointers
    let after ← walkPaths true new i.file fuel
    let before ← walkPaths false old i.file fuel
    let mut goal ← separated before after hidden
    if normal then
      for p in after do goal ← andL goal (← orL (-p.cond) (← p.trap.not.must))
    if blocks then
      for p in before do
        for q in after do goal ← andL goal (← grantsBlocks p q)
    unless origins.isEmpty do
      for p in before do
        for q in after do goal ← andL goal (← grantsSpans origins widths p q)
    if let some P := object then goal ← andL goal (← objectState P places i.file before after)
    let s ← get
    let writes := (before ++ after).flatMap (·.stores.map fun x => (x.store, x.addr))
    let place (m : Model) (a : Address) : Nat := (m.word s.words[a.1]! + a.2) % 2 ^ 64
    -- The other bytes of the object. The first row with a byte counts.
    let whole (m : Model) : List (Nat × Nat × Nat × Nat) := match object with
      | none => []
      | some P =>
        let bound (r : Nat) := (i.words.find? fun (e, _, _) => e.reg == r).elim 0 fun (_, _, x) => m.word x
        let lo := bound P.object.lo
        (places.map Place.store).eraseDups.map fun st => (st, lo, bound P.object.hi - lo, 1)
    let keys := i.keys ++ s.cells.map (fun c => #[c.reads.v, c.writes.v]) ++
      s.cells.map (fun c => literals c.byte) ++ coinKeys s
    return (goal, keys, fun m =>
      let cells := s.cells.toList
      (i.regs m,
       joinRows (ordered (cells.filterMap fun c =>
         if m.lit c.reads.v then some (c.store, place m c.addr, if m.lit c.writes.v then 2 else 1)
         else none)) ++ whole m,
       ordered (cells.map fun c => (c.store, place m c.addr, m.word c.byte)),
       coinsOf s fuel (longest new) m,
       (writes.toList.map fun (st, a) => (st, place m a)).eraseDups))

def memory (old new : MemoryProgram) (entries : List Entry) (normal := false) (fuel := 1)
    (hidden : List Nat := []) (blocks := false) (origins widths : List (Nat × Nat) := [])
    (pointers : Option PointerPremise := none) (object : Option ObjectPremise := none) : IO MemoryAnswer :=
  let form (p : MemoryProgram) (code : List MemoryInst → List MemoryInst := id) :=
    p.blocks.map fun b => ⟨(code b.insts).map memoryItem, b.term⟩
  memoryForms (form old) (form new (object.elim id (·.keep))) entries normal fuel hidden blocks pointers
    (origins := origins) (widths := widths) (object := object)
    (places := (accessPlaces (old.blocks ++ new.blocks)).eraseDups)

def floatingMemoryItem : FPMemoryInst → Item
  | .fp i => .site i
  | .access e => .access e

def floatingMemory (old new : FPMemoryProgram) (entries : List Entry) (normal := false) (fuel := 1)
    (hidden : List Nat := []) (pointers : Option PointerPremise := none) (signs := false) : IO MemoryAnswer :=
  let form (p : FPMemoryProgram) := p.blocks.map fun b => ⟨b.insts.map floatingMemoryItem, b.term⟩
  withSigns signs fun signs => memoryForms (form old) (form new) entries normal fuel hidden false pointers signs

/-! ## Control flow -/

/-- One state for each block and step. The conditions of two states exclude
    each other, because a program without choices has one execution. -/
structure Visit where
  step : Nat
  cond : Lit
  file : File

structure Ends where
  undef : Lit := -1
  returns : Array (Lit × File × Jump) := #[]
  /-- The condition, the first step and the period of a repeated state. -/
  cycles : Array (Lit × Nat × Nat) := #[]

def joinFiles (c : Lit) (a b : File) : M File := do
  let mut out : File := {}
  for (k, x) in (a.toArray.qsort fun x y => x.1.1 < y.1.1 || x.1.1 == y.1.1 && x.1.2 < y.1.2) do
    if let some y := b[k]? then out := out.insert k (← Val.mux (of c) x y)
    else out := out.insert k (← x.when (of c))
  for (k, y) in (b.toArray.qsort fun x y => x.1.1 < y.1.1 || x.1.1 == y.1.1 && x.1.2 < y.1.2) do
    unless a.contains k do out := out.insert k (← y.when (of (-c)))
  return out

/-- `Program.fate` for each entry within `fuel` steps. -/
def walk (p : Program) (keep : Option (List (Nat × Nat))) (start : File) (fuel : Nat := 32) : M Ends := do
  let mut ends : Ends := {}
  let mut states : Std.HashMap Nat (Lit × File) := ({} : Std.HashMap Nat (Lit × File)).insert 0 (1, start)
  let mut history : Std.HashMap Nat (Array Visit) := {}
  for t in [0:fuel] do
    let mut next : Std.HashMap Nat (Lit × File) := {}
    for (pc, cond, file) in states.toArray.qsort (·.1 < ·.1) do
      let some b := p.blocks[pc]? | throw "block"
      if let some keep := keep then
        let seen := history.getD pc #[]
        let mut live := cond
        for v in seen do
          let mut same ← andL live v.cond
          for (w, r) in keep do
            let x ← file.read w r
            let y ← v.file.read w r
            let agree ← Bit.or (← Bit.and x.ok.not y.ok.not)
              (← allB #[x.ok, y.ok, ← equal x.x y.x])
            same ← andL same agree.v
          if same != -1 then
            ends := { ends with cycles := ends.cycles.push (same, v.step, t - v.step) }
            live ← andL live (-same)
        history := history.insert pc (seen.push ⟨t, cond, file⟩)
      let mut r := file
      let mut go := cond
      for i in b.insts do
        let trap ← traps r.read i.e
        ends := { ends with undef := ← orL ends.undef (← andL go trap.v) }
        go ← andL go (-trap.v)
        r := r.insert (i.w, i.dst) (← expr r.read i.e)
      let mut edges : Array (Lit × Nat × List Inst) := #[]
      match b.term with
      | .ret .. => ends := { ends with returns := ends.returns.push (go, r, b.term) }
      | .br t xs => edges := #[(go, t, xs)]
      | .brcond c t xs f ys =>
        let v ← r.read 1 c
        ends := { ends with undef := ← orL ends.undef (← andL go (-v.ok.v)) }
        go ← andL go v.ok.v
        edges := #[(← andL go v.x[0]!.v, t, xs), (← andL go (-v.x[0]!.v), f, ys)]
      for (l, target, phis) in edges do
        if l != -1 then
          let file ← assign phis r
          let (l', other) := next.getD target (-1, {})
          let joined ← if l' == -1 then pure file else joinFiles l file other
          next := next.insert target (← orL l l', joined)
    states := next
  return ends

/-- The clash of `Fate.clash`, or the failure of `Program.refutesTotal`. -/
def endsClash (old new : Ends) (total : Bool) : M Lit := do
  let loops (e : Ends) : M Lit := anyL (e.cycles.map (·.1))
  let returns (e : Ends) : M Lit := anyL (e.returns.map (·.1))
  let known ← anyL #[new.undef, ← loops new, ← returns new]
  let mut bad ← andL (← returns old) (← orL new.undef (← loops new))
  if total then bad ← orL bad (← andL (← orL old.undef (← loops old)) known)
  else bad ← orL bad (← andL (← loops old) (← orL new.undef (← returns new)))
  for (l, r, j) in old.returns do
    for (l', r', j') in new.returns do
      let both ← andL l l'
      if both != -1 then
        let differs ← match ← compareSeen r r' j j' with
          | none => pure 1
          | some d => d.lit
        bad ← orL bad (← andL both differs)
  return bad

/-- `ResultFacts.holds` for a return of the old side. -/
def keptAt (facts : ResultFacts) (file : File) : Jump → M Lit
  | .ret _ xs => do
    let values ← xs.mapM fun (w, r) => file.read w r
    let mut kept := 1
    if facts.defined then
      for v in values do kept ← andL kept v.ok.v
    if facts.ranges.isEmpty && facts.align == 1 then return kept
    let [v] := values | return -1
    let x := take v.x facts.bits
    let mut fits := (← isValue (← modulo x facts.align) 0).v
    for (lo, hi) in facts.ranges do
      let first := (← below x lo).v
      let last := (← below x hi).v
      fits ← andL fits (← if lo ≤ hi then andL (-first) last else orL (-first) last)
    andL kept (← orL (-v.ok.v) fits)
  | _ => throw "control flow"

/-- The ends of the old side that keep the facts. -/
def Ends.kept (old : Ends) (facts : ResultFacts) : M Ends :=
  return { old with
    returns := ← old.returns.mapM fun (l, r, j) => return (← andL l (← keptAt facts r j), r, j)
    cycles := if facts.returns then #[] else old.cycles }

/-- The entry values, and the lead and the period of each side that diverges.
    `keep` has the registers that control the cycles of the two sides. -/
def program (old new : Program) (entries : List (Nat × Nat)) (total : Bool)
    (keep : Option (List (Nat × Nat) × List (Nat × Nat)) := none) (facts : ResultFacts := {})
    (pointers : Option PointerPremise := none) : IO (List Nat × (Nat × Nat) × (Nat × Nat)) := answer do
  let i ← inputs (entries.map fun (w, r) => { w, reg := r }) false pointers
  let before ← walk old (keep.map (·.1)) i.file
  let after ← walk new (keep.map (·.2)) i.file
  let mut goal ← endsClash (← before.kept facts) after total
  if keep.isSome then
    goal ← andL goal (← anyL ((before.cycles ++ after.cycles).map (·.1)))
  let repeated (e : Ends) (m : Model) : Nat × Nat :=
    ((e.cycles.find? fun (l, _) => m.lit l).map (·.2)).getD (0, 0)
  return (goal, i.keys, fun m =>
    (i.words.toList.map fun (_, _, x) => m.word x, repeated before m, repeated after m))

end GMIR.Separate
