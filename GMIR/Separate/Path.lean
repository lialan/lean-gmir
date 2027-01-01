import GMIR.Separate.Site
import GMIR.MemoryRefute
import GMIR.MemoryObjects

/-!
Symbolic executions of one block with choices and memory, and the test that no
execution of the old side allows the execution of the new side.
-/

namespace GMIR.Separate
open GMIR.Separate.Bit

abbrev File := Std.HashMap (Nat × Nat) Val
def File.read (r : File) : Reader := fun w i => return r.getD (w, i) (.poison w)

/-- A byte address: a number for the address word and a distance from it. -/
abbrev Address := Nat × Nat

structure Cell where
  store : Nat
  addr : Address
  byte : Word
  reads : Bit
  writes : Bit

/-- What both sides share: the entry memory, the address words and the choices of the new side. -/
structure Shared where
  words : Array Word := #[]
  cells : Array Cell := #[]
  /-- A choice bit of the new side: its step, its instruction and its position. -/
  coins : Std.HashMap (Nat × Nat × Nat) Lit := {}

abbrev S := StateT Shared M

/-- An address word has enough bits for the end of each access. -/
def addressBits : Nat := 66

def sameAddress (a b : Address) : S Bit := do
  if a.1 == b.1 then return ofBool (a.2 == b.2)
  let words := (← get).words
  isValue (← sub words[a.1]! words[b.1]!) (((b.2 : Int) - a.2) % (2 ^ addressBits : Nat)).toNat

def addressWord (x : Word) : S Nat := do
  let x := (resize x addressBits).map fun b => of b.v
  let words := (← get).words
  if let some i := words.idxOf? x then return i
  modify fun s => { s with words := words.push x }
  return words.size

/-- The byte and the permission at the entry. Equal addresses have equal contents. -/
def entryCell (store : Nat) (addr : Address) : S Cell := do
  let cells := (← get).cells
  if let some c := cells.find? fun c => c.store == store && c.addr == addr then return c
  let bits ← variables 10
  let c : Cell := ⟨store, addr, take bits 8, bits[8]!, bits[9]!⟩
  clause #[-c.writes.v, c.reads.v]
  for d in cells do
    if d.store == store then
      let e ← sameAddress addr d.addr
      if e != ff then
        for (a, b) in ((c.byte.push c.reads).push c.writes).zip ((d.byte.push d.reads).push d.writes) do
          clause #[-e.v, -a.v, b.v]
          clause #[-e.v, a.v, -b.v]
  modify fun s => { s with cells := s.cells.push c }
  return c

structure Stored where
  store : Nat
  addr : Address
  byte : Val
  deriving Inhabited

structure Path where
  /-- The execution or the environment can select this path. -/
  cond : Lit := 1
  trap : Bit := ff
  /-- Each load reads defined bytes. -/
  clean : Bit := tt
  regs : File := {}
  stores : Array Stored := #[]
  accesses : Array (Address × MemoryEffect) := #[]
  pc : Nat := 0
  /-- The return that ended this path. -/
  ended : Option Jump := none

def Path.loads (p : Path) : Array (Address × MemoryEffect) := p.accesses.filter (·.2.kind == .load)

def Path.byte (p : Path) (store : Nat) (addr : Address) : S Val := do
  let written := p.stores.filter (·.store == store)
  let known := (written.toList.reverse.findIdx? (·.addr == addr)).map (written.size - 1 - ·)
  let mut v ← match known with
    | some i => pure written[i]!.byte
    | none => pure (.defined (← entryCell store addr).byte)
  for s in written.extract (known.map (· + 1) |>.getD 0) written.size do
    v ← Val.mux (← sameAddress addr s.addr) s.byte v
  return v

/-- The permission of a byte for `e`. -/
def permitted (e : MemoryEffect) (c : Cell) : S Bit :=
  if e.place.view == 4 then Bit.and c.reads c.writes.not
  else return if e.kind == .load then c.reads else c.writes

def access (new : Bool) (e : MemoryEffect) (p : Path) : S Path := do
  let .space _ := e.place | throw "frame object"
  unless e.supported do throw "memory effect"
  let store := e.place.store
  let a ← p.regs.read e.aw e.addr
  let fixed ← allL (a.x.map (·.k))
  let word ← addressWord a.x
  let mut fine ← allB #[a.ok, of fixed, (← anyB (← modulo a.x e.align)).not,
    ← below a.x (2 ^ e.aw - e.size + 1), ← anyB a.x]
  for i in [0:e.size] do
    let c ← entryCell store (word, i)
    fine ← Bit.and fine (← permitted e c)
  let p := { p with trap := ← Bit.or p.trap fine.not, accesses := p.accesses.push ((word, 0), e) }
  if e.kind == .load then
    let bytes ← (Array.range e.size).mapM fun i => p.byte store (word, slot e.big e.size i)
    let ok ← allB (bytes.map Val.ok)
    let v : Val := ⟨ok, resize (bytes.foldl (fun x b => x ++ b.x) #[]) e.w⟩
    let clean ← if new then Bit.and p.clean (← Bit.or p.trap ok) else pure p.clean
    return { p with regs := p.regs.insert (e.w, e.reg) v, clean }
  let v ← p.regs.read e.w e.reg
  let bytes := (Array.range e.size).map fun i =>
    ⟨store, (word, i), ⟨v.ok, resize (drop v.x (8 * slot e.big e.size i)) 8⟩⟩
  return { p with stores := p.stores ++ bytes }

/-- `MemoryProgram.grantsBlocks` for two executions. The old side reads its own bytes, so only the other bytes of the block need
    the permission. -/
def grantsBlocks (old new : Path) : S Lit := do
  let mut all := 1
  for (a, e) in old.loads do
    for j in [e.size:e.block] do
      for (b, f) in new.loads do
        if f.order == .plain && e.place == f.place then
          for i in [0:f.size] do
            let same ← sameAddress (a.1, a.2 + j) (b.1, b.2 + i)
            if same != ff then
              let reads ← permitted f (← entryCell f.place.store (b.1, b.2 + i))
              all ← andL all (← orL (-(← same.must)) (← reads.must))
  return all

/-- The word of an address plus a number of bytes. -/
def Address.plus (a : Address) (n : Nat) : S Word := do
  GMIR.Separate.plus (← get).words[a.1]! (a.2 + n : Nat)

/-- `MemoryProgram.grantsSpans` for two executions. -/
def grantsSpans (origins widths : List (Nat × Nat)) (old new : Path) : S Lit := do
  let used ← andL old.cond new.cond
  let known := old.accesses.filterMap fun (a, e) => (origins.lookup e.origin).map fun group => ((group, e.place), a, e)
  let mut all := 1
  for (group, a, e) in known do
    for (group', a', e') in known do
      -- One access does not wrap, and neither do the lanes of one vector.
      if group == group' && e.origin != e'.origin then
        let last ← a.plus e.size
        let first ← a'.plus 0
        let near ← anyB #[← less last first, ← below (← sub last first) (2 ^ ((widths.lookup group.1).getD e.aw - 1))]
        all ← andL all (← orL (-old.cond) (← near.must))
  for (b, f) in new.accesses do
    if f.order == .plain then
      for group in (known.map (·.1)).toList.eraseDups do
        let near := known.filter (·.1 == group)
        if group.2 == f.place && (f.kind == .load || near.any (·.2.2.kind == .store)) then
          for i in [0:f.size] do
            let byte ← b.plus i
            let first ← anyB (← near.mapM fun (_, a, _) => return (← less byte (← a.plus 0)).not)
            let last ← anyB (← near.mapM fun (_, a, e) => do less byte (← a.plus e.size))
            let c ← entryCell f.place.store (b.1, b.2 + i)
            let fine ← permitted { f with size := 1 } c
            all ← andL all (← anyL #[-used, -(← (← Bit.and first last).must), ← fine.must])
  return all

/-- The object of `MemoryProgram.objectState`. The kernel looks at each byte of the object, so the query asks for less than `limit`
    bytes. -/
structure ObjectPremise where
  object : ObjectOf
  kept : List Nat
  blocks : Bool
  limit : Nat

/-- The checks of the accesses write to the registers of the sums. So each sum of `kept` also goes to a register that no other
    instruction uses. -/
def ObjectPremise.copies : Nat := 2 ^ 24

def ObjectPremise.keep (P : ObjectPremise) (code : List MemoryInst) : List MemoryInst :=
  code.flatMap fun i => match i with
    | .pure (.det d) => if d.w == P.object.w && P.kept.contains d.dst && !d.isGuard then
        [i, .pure (.det ⟨d.w, copies + d.dst, .input d.dst⟩)] else [i]
    | _ => [i]

/-- `ObjectOf.Legal` and `MemoryProgram.objectState` for the executions. `places` has the places of all accesses. -/
def objectState (P : ObjectPremise) (places : List Place) (file : File) (old new : Array Path) : S Lit := do
  let o := P.object
  let lo := (← file.read o.w o.lo).x
  let hi := (← file.read o.w o.hi).x
  let mut all ← allL #[← (← anyB lo).must, ← (← less hi lo).not.must, ← (← below (← sub hi lo) P.limit).must]
  for p in new do
    for r in P.kept do all ← andL all (← orL (-p.cond) (← (← p.regs.read o.w (ObjectPremise.copies + r)).ok.must))
  let lo := resize lo addressBits
  let hi := resize hi addressBits
  if P.blocks then
    for p in old do
      for (a, e) in p.loads do
        let last ← plus (← get).words[a.1]! (a.2 + e.block : Nat)
        all ← andL all (← orL (-p.cond) (← (← less hi last).not.must))
  for c in (← get).cells do
    let a ← plus (← get).words[c.addr.1]! c.addr.2
    let mine ← andL (← (← less a lo).not.must) (← (← less a hi).must)
    for p in places do
      let reads ← permitted { kind := .load, place := p, aw := 0, addr := 0, size := 0, align := 1, w := 0, reg := 0 } c
      all ← andL all (← orL (-mine) (← reads.must))
  return all

/-! ## The precision of the kernel test

`FPProgram.refutes` keeps a value of the old side as a list of literals. It
gives up the value where an operation has no rule for literals. The query must
give up the same values. Else the kernel does not accept its answer. -/

/-- The kernel test has a constant or poison for this value. -/
def isConstant (v : Val) : M Lit := do
  andL v.ok.k (← orL (-v.ok.v) (← allL (v.x.map (·.k))))

/-- Each register that `e` reads is constant. -/
def constantReads (r : File) {w : Nat} (e : Expr w) : M Lit := do
  unless e.monoOn (fun _ _ => true) do return -1
  let mut all := 1
  for (key, v) in r.toArray.qsort fun x y => x.1.1 < y.1.1 || x.1.1 == y.1.1 && x.1.2 < y.1.2 do
    let c ← isConstant v
    if c != 1 && !e.monoOn (fun v i => (v, i) != key) then all ← andL all c
  return all

/-- `symBits` and `symArm` of GMIR/FPRefute.lean have a rule for `e`. -/
partial def followed (r : File) : {w : Nat} → Expr w → M Lit
  | _, .input _ | _, .lit _ => return 1
  | _, .bin .xor a b | _, .bin .and a b | _, .bin .or a b => do
    let x ← expr r.read a
    let y ← expr r.read b
    -- One bit is known, or both are the same free bit.
    let one ← (x.x.zip y.x).mapM fun (p, q) =>
      if p.id == q.id && p.id != 0 && p.ph == q.ph then return 1 else orL p.k q.k
    allL #[← followed r a, ← followed r b, ← allL one]
  | _, .resize false a => followed r a
  | _, .lshr a n | _, .shl a n => do andL (← followed r a) (← constantReads r n)
  | _, .select (.input c) (.input _) (.input _) => do isConstant (← r.read 1 c)
  | _, _ => return -1

/-- A quiet NaN with free bits, or a constant that is not a signaling NaN. -/
def settled (f : FPFormat) (v : Val) : M (Lit × Lit) := do
  let c ← isConstant v
  let quiet ← allL (← (v.x.extract (f.frac - 1) (f.width - 1)).mapM Bit.must)
  let loud ← andL (← isNaN f v.x).v (-(quietBit f v.x).v)
  return (c, ← orL quiet (← andL c (-loud)))

/-- `FPInst.alts` has a rule for the operands of `i`. -/
def ruled (r : File) (i : FPInst) : M Lit := do
  let one (quiet : Bool) (f : FPFormat) (regs : List Nat) : M Lit := do
    let mut constants := 1
    let mut silent := 1
    for x in regs do
      let (c, q) ← settled f (← r.read f.width x)
      constants ← andL constants c
      silent ← andL silent q
    if quiet then orL constants silent else return constants
  match i with
  | .cast a _ _ s | .castIn _ _ _ _ a _ _ s => one true a [s]
  | .canon f _ s | .canonIn _ _ f _ s | .root f _ s | .mark (.flip f) _ s => one true f [s]
  | .arith _ f _ a b => one true f [a, b]
  | .int _ v _ _ s => isConstant (← r.read v s)
  | .wide o _ a b c => match o with
    | .fma _ | .extreme .. => one true o.format [a, b, c]
    | _ => one false o.format [a, b, c]
  | .base (.use _ _ _ f) => isConstant (← r.read 1 f)
  | .base _ | .mark (.hole ..) .. | .rewrite .. => return 1

/-- Give up the constants and the names of the free bits without `rule`. -/
def Val.under (rule : Lit) (v : Val) : M Val := do
  if rule == 1 then return v
  let weak (b : Bit) : M Bit := return { b with k := ← andL b.k rule, id := 0 }
  let x ← v.x.mapM weak
  -- The next operation can use the parts of the word. Without `rule`, it has no
  -- rule for this operand either, so it gives up its own result.
  if let some parts := (← get).splits[v.x]? then
    modify fun s => { s with splits := s.splits.insert x parts }
  return ⟨← weak v.ok, x⟩

inductive Item where
  | choice (i : ChoiceInst)
  | site (i : FPInst)
  | access (e : MemoryEffect)

/-- The step and the index of an instruction. -/
abbrev Spot := Nat × Nat

def coinBit (spot : Spot) (index : Nat) : S Bit := do
  if let some l := (← get).coins[(spot.1, spot.2, index)]? then return of l
  let l ← fresh
  modify fun s => { s with coins := s.coins.insert (spot.1, spot.2, index) l }
  return of l

/-- The value of a choice site. `choice` gives the bits from a position upwards. -/
def chosen (choice : Nat → Nat → S Word) (r : File) : ChoiceInst → S Val
  | .det i => expr r.read i.e
  | .pick w _ => return .defined (← choice 0 w)
  | .freeze w _ s => do
    let x ← r.read w s
    if x.ok == tt then return x
    return .defined (← select x.ok x.x (← choice 0 w))
  | .anyext v w _ s => do
    let x ← r.read v s
    return ⟨x.ok, take x.x w ++ (← choice (min v w) w)⟩
  | .use w _ s f => do
    let flag ← r.read 1 f
    (← Val.mux flag.x[0]! (.defined (← choice 0 w)) (← r.read w s)).when flag.ok
  | .call name .. | .call₂ name .. | .call₃ name .. => throw s!"choice site {name}"

/-- The new side asks the query for each choice bit. An FP site adds its own bits. -/
def step (new : Bool) (index : Spot) (item : Item) (p : Path) : S (Array Path) := do
  let choice (lo hi : Nat) : S Word :=
    if new then (Array.range (hi - lo)).mapM fun i => coinBit index (lo + i) else choices (hi - lo)
  let one (i : ChoiceInst) : S (Array Path) := do
    let trap ← match i with | .det i => traps p.regs.read i.e | _ => pure ff
    let v ← chosen choice p.regs i
    return #[{ p with trap := ← Bit.or p.trap trap, regs := p.regs.insert i.def v }]
  match item with
  | .access e => return #[← access new e p]
  | .choice i => one i
  | .site (.base (.pick 1 d)) =>
    if new then one (.pick 1 d)
    -- The kernel test looks at the two values of one bit in turn. Each of them must clash.
    else return #[0, 1].map fun b => { p with regs := p.regs.insert (1, d) (.defined (bits 1 b)) }
  | .site (.base (.det i)) =>
    let constants ← constantReads p.regs i.e
    let rule ← orL constants (← followed p.regs i.e)
    let trap ← traps p.regs.read i.e
    let trap := { trap with k := ← andL trap.k (← orL constants (if i.e.canTrap then -1 else 1)) }
    let v ← (← expr p.regs.read i.e).under rule
    return #[{ p with trap := ← Bit.or p.trap trap, regs := p.regs.insert (i.w, i.dst) v }]
  | .site i =>
    let rule ← ruled p.regs i
    if let .base j := i then
      return ← (← one j).mapM fun q => do
        let v ← (← File.read q.regs i.def.1 i.def.2).under rule
        return { q with regs := q.regs.insert i.def v }
    let count := if new then 5 + i.def.1 else 0
    let known ← (Array.range count).mapM fun k =>
      return ((← get).coins[(index.1, index.2, k)]?).map of
    -- A site reads few bits of its choice number. Only those become unknowns.
    let coin : Coin := if new then some fun k => do
        match known[k]? with
        | some (some b) => return b
        | _ => throw s!"choice bit {k}"
      else none
    if let .mark (.flip f) d s := i then
      let zero ← isZero f (← p.regs.read f.width s).x
      if !new && (← needsNumber d zero) then clause #[-p.cond, -(← zero.may)]
    let results ← siteResults i p.regs.read coin
    (← results.mapM fun (l, v) => return { p with
      cond := ← andL p.cond l, regs := p.regs.insert i.def (← v.under rule) }).filterM fun q => return q.cond != -1

/-- The bits of the choice number that a site can read. -/
def siteBits : FPInst → List Nat
  | .base _ | .int .. | .rewrite .. | .mark (.hole ..) .. => []
  | .mark (.flip _) .. => [0]
  | .wide o .. => match o with
    | .extreme _ f => [0, 1, 2, 3, 4, f.coins]
    | .extremeIn _ _ _ f | .moded _ _ _ f => [0, 1, 2, 3, 4, f.coins, f.coins + 1]
    | _ => [0, 1, 2, 3, 4]
  | _ => [0, 1, 2, 3, 4]

def runLine (new : Bool) (row : Nat) (items : List Item) (start : Path) : S (Array Path) := do
  let mut paths : Array Path := #[start]
  let mut index := 0
  let most := if (← (get : M State)).signs == .few then 16 else 256
  for item in items do
    if new then
      if let .site i := item then
        for k in siteBits i do discard <| coinBit (row, index) k
    paths := (← paths.mapM (step new (row, index) item)).flatten
    if paths.size > most then throw "paths"
    index := index + 1
  return paths

def assign (xs : List Inst) (r : File) : M File :=
  xs.foldlM (init := r) fun out i => return out.insert (i.w, i.dst) (← expr r.read i.e)

structure Straight where
  items : List Item
  term : Jump

/-- Take the terminator. A free bit of the old side can select each edge. -/
def leave (term : Jump) (p : Path) : S (Array Path) := do
  match term with
  | .ret .. => return #[{ p with ended := some term }]
  | .br t xs => return #[{ p with pc := t, regs := ← assign xs p.regs }]
  | .brcond c t xs f ys =>
    let v ← p.regs.read 1 c
    let b := v.x[0]!
    let p := { p with trap := ← Bit.or p.trap v.ok.not }
    let yes ← andL p.cond (← orL (-b.k) b.v)
    let no ← andL p.cond (← orL (-b.k) (-b.v))
    let mut out := #[]
    if yes != -1 then out := out.push { p with cond := yes, pc := t, regs := ← assign xs p.regs }
    if no != -1 then out := out.push { p with cond := no, pc := f, regs := ← assign ys p.regs }
    return out

/-- The executions of a program within `fuel` steps. A path without a return
    refutes nothing. -/
def walkPaths (new : Bool) (blocks : List Straight) (start : File) (fuel : Nat) : S (Array Path) := do
  let mut paths : Array Path := #[{ regs := start }]
  for row in [0:fuel] do
    let mut next := #[]
    for p in paths do
      if p.ended.isSome then next := next.push p
      else
        let some b := blocks[p.pc]? | throw "block"
        for q in ← runLine new row b.items p do next := next ++ (← leave b.term q)
        if next.size > 256 then throw "paths"
    paths := next
  return paths

/-! ## Joint observation -/

/-- The value of a free bit of the old side that each observation demands. -/
abbrev Needs := Std.HashMap Nat (Lit × Lit)

structure Difference where
  bad : Lit := -1
  needs : Needs := {}

/-- Compare one old value and one new value. A free bit can agree with one
    observation, but not with two observations that demand different values. -/
def compareValue (a b : Val) (d : Difference) : M Difference := do
  let shown ← a.ok.must
  let both ← andL shown (← b.ok.must)
  let mut bad ← orL d.bad (← andL shown (← b.ok.not.must))
  let mut needs := d.needs
  for (x, y) in a.x.zip b.x do
    if x == y then continue
    let known ← andL x.k y.k
    bad ← orL bad (← allL #[both, known, ← xorL x.v y.v])
    for (free, other) in [(x, y), (y, x)] do
      if free.id != 0 && free.k != 1 then
        let active ← allL #[both, -free.k, other.k]
        let value ← xorL other.v free.ph
        let (t, f) := needs.getD free.id (-1, -1)
        needs := needs.insert free.id
          (← orL t (← andL active value), ← orL f (← andL active (-value)))
  return ⟨bad, needs⟩

def Difference.lit (d : Difference) : M Lit := do
  let mut bad := d.bad
  for (_, t, f) in d.needs.toArray.qsort (·.1 < ·.1) do bad ← orL bad (← andL t f)
  return bad

def compareSeen (old new : File) : Jump → Jump → M (Option Difference)
  | .ret tag xs, .ret tag' ys => do
    if tag != tag' || xs.length != ys.length then return none
    let mut d : Difference := {}
    for ((w, r), (w', r')) in xs.zip ys do
      if w != w' || place r != place r' then return none
      d ← compareValue (← old.read w r) (← new.read w' r') d
    return some d
  | _, _ => throw "control flow"

/-- The old path returns, and its result does not allow the new path. The final bytes of a hidden store are no result. -/
def clash (old new : Path) (hidden : List Nat := []) : S Lit := do
  let (some jo, some jn) := (old.ended, new.ended) | return -1
  let differs ← match ← compareSeen old.regs new.regs jo jn with
    | none => pure 1
    | some d => do
      let mut d := d
      let mut seen : Array (Nat × Address) := #[]
      for s in old.stores ++ new.stores do
        unless hidden.contains s.store || seen.contains (s.store, s.addr) do
          seen := seen.push (s.store, s.addr)
          d ← compareValue (← old.byte s.store s.addr) (← new.byte s.store s.addr) d
      d.lit
  let ends ← orL (← new.trap.must) (← andL (← new.trap.not.must) differs)
  allL #[← old.trap.not.must, ← new.clean.must, ends]

/-- Each pair of an old path and a new path clashes. -/
def separated (old new : Array Path) (hidden : List Nat := []) : S Lit := do
  if old.size * new.size > 1024 then throw "paths"
  let mut all := 1
  for p in old do
    for q in new do
      let used ← andL p.cond q.cond
      all ← andL all (← orL (-used) (← clash p q hidden))
      if all == -1 then return -1
  return all

end GMIR.Separate
