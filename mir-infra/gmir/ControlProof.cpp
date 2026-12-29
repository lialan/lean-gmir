#include "Control.h"
#include "Projection.h"
namespace mir {
namespace {
void triples(raw_ostream &s, const A &items) {
  s << "[";
  unsigned n = 0;
  for (auto &v : items) {
    if (n++)
      s << ",";
    auto &a = arr(v);
    s << "(" << a[0] << "," << a[1] << ",";
    if (auto hex = a[2].getAsString())
      s << "0x" << *hex;
    else
      s << a[2];
    s << ")";
  }
  s << "]";
}
void code(raw_ostream &s, const A &body) {
  s << "[";
  unsigned n = 0;
  for (auto &v : body) {
    if (n++)
      s << ",";
    emitInstruction(s, arr(v));
  }
  s << "]";
}
} // namespace

void emitJump(raw_ostream &OS, const A &Edges, unsigned Condition,
              const A *Order, const A *Observations) {
  if (Edges.empty()) {
    require(Observations, "missing control observations");
    OS << ",.ret \"S_ENDPGM 0\" [";
    interleaveComma(*Observations, OS, [&](const V &Item) {
      OS << "(" << arr(Item)[0] << "," << arr(Item)[1] << ")";
    });
    OS << "]";
    return;
  }
  if (Edges.size() == 1)
    OS << ",.br";
  else
    OS << ",.brcond " << Condition;
  for (auto &Edge : Edges) {
    const auto &Target = arr(Edge)[0];
    OS << " " << (Order ? (*Order)[integer(Target)] : Target) << " ";
    code(OS, arr(arr(Edge)[1]));
  }
}

static void emitBlock(raw_ostream &OS, const O &B, bool Old,
                      const A *Order = nullptr) {
  OS << "⟨";
  code(OS, array(B, Old ? "old" : "new"));
  auto &Edges = array(B, Old ? "oldEdges" : "newEdges");
  emitJump(OS, Edges, num(B, Old ? "oldCondition" : "newCondition"), Order,
           B.getArray("observations"));
  OS << "⟩";
}

// The certificate uses aligned labels. The actual target program has the
// original block order and the original destinations on every jump.
static void emitTarget(raw_ostream &OS, const A &Blocks, const A &Order) {
  OS << "def afterP : Program := ⟨[";
  interleaveComma(Order, OS, [&](const V &I) {
    emitBlock(OS, obj(Blocks[integer(I)]), false);
  });
  OS << "],by decide +kernel⟩\n";
}

// Close branch conditions over both block definitions and parallel PHI
// transfers. The kernel checks the slice on every step of a proposed cycle,
// including the dependencies of any potentially trapping instruction.
static void emitControlSlice(raw_ostream &OS, const A &Blocks, bool Old) {
  using Reg = std::pair<unsigned, unsigned>;
  std::map<Reg, std::vector<Reg>> Dependencies;
  std::set<Reg> Keep;
  auto Collect = [&](const A &Body) {
    for (const auto &Value : Body) {
      const auto &Inst = arr(Value);
      Reg Dst{integer(Inst[1]), integer(Inst[2])};
      if (isDivision(Inst[3].getAsString()->split('!').first))
        Keep.insert(Dst);
      for (const auto &Arg : arr(Inst[4])) {
        const auto &Operand = arr(Arg);
        if (Operand[0] == "read")
          Dependencies[Dst].emplace_back(integer(Operand[1]),
                                         integer(Operand[2]));
      }
    }
  };
  for (const auto &Value : Blocks) {
    const auto &B = obj(Value);
    const auto &Edges = array(B, Old ? "oldEdges" : "newEdges");
    // A return cannot be on a cycle. Its writeback can alias an entry
    // register and would pull unrelated accumulators into the slice.
    if (Edges.empty())
      continue;
    if (Edges.size() == 2)
      Keep.emplace(1, num(B, Old ? "oldCondition" : "newCondition"));
    Collect(array(B, Old ? "old" : "new"));
    for (const auto &Edge : Edges)
      Collect(arr(arr(Edge)[1]));
  }
  std::vector<Reg> Work(Keep.begin(), Keep.end());
  while (!Work.empty()) {
    Reg Dst = Work.back();
    Work.pop_back();
    for (Reg Src : Dependencies[Dst])
      if (Keep.insert(Src).second)
        Work.push_back(Src);
  }
  OS << "def " << (Old ? "beforeKeep" : "afterKeep")
     << " : List (Nat × Nat) := [";
  interleaveComma(
      Keep, OS, [&](Reg R) { OS << "(" << R.first << "," << R.second << ")"; });
  OS << "]\n";
}
// A failing local rewrite or a failure to match PHIs does not establish
// a program error. Execute the complete programs including all edge copies.
// Totality also requires a normal return on the source side.
std::string programRefutation(const O &Binding, bool Cycles, bool Total) {
  std::string code;
  raw_string_ostream s(code);
  s << R"(import GMIR
import GMIR.Refute
open GMIR
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
)";
  auto Reads = entryRegisters(Binding, Total);
  if (auto *Blocks = Binding.getArray("blocks")) {
    for (bool old : {true, false}) {
      if (!old && Binding.getArray("blockOrder")) {
        emitTarget(s, *Blocks, array(Binding, "blockOrder"));
        continue;
      }
      s << "def " << (old ? "beforeP" : "afterP") << " : Program := ⟨[";
      for (unsigned I = 0; I < Blocks->size(); ++I) {
        if (I)
          s << ",";
        emitBlock(s, obj((*Blocks)[I]), old);
      }
      s << "],by decide +kernel⟩\n";
    }
  } else {
    auto &Programs = array(Binding, "programs");
    emitProgram(s, "beforeP", obj(Programs[0]));
    emitProgram(s, "afterP", obj(Programs[1]));
  }
  s << "def entry (xs : List Nat) : Regs := entryRegs [";
  unsigned k = 0;
  for (auto [w, i] : Reads) {
    if (k)
      s << ",";
    s << "(" << w << "," << i << ",(xs[" << k << "]?.getD 0))";
    ++k;
  }
  s << "]\ndef arity := " << k << "\n";
  s << R"(def candidates : List (List Nat) :=
  [(List.range arity).map (· + 1)] ++
  )";
  // Vary a short trip count independently of an accumulator operand.
  // Equal inputs and one-hot seeds miss overflow after repeated additions.
  if (Binding.getArray("blocks") && Reads.size() == 2)
    s << R"(([2,3].flatMap fun count =>
    [2147483647,2147483648,4294967295].flatMap fun value =>
      [[count,value],[value,count]]) ++
  )";
  constexpr StringLiteral Seeds =
      "[1,0,2,3,15,16,255,256,65535,2147483647,2147483648,4294967295]";
  if (Total && !Binding.getArray("blocks"))
    s << "(" << Seeds << " ++ (List.range 32).map (fun i => 2^i))";
  else
    s << Seeds;
  s << R"(.flatMap fun n =>
    (List.range (arity+1)).map fun i =>
      (List.range arity).map fun j => if i == j || i == arity then n else 0
)";
  StringRef Predicate = Total ? "refutesTotal" : "refutes";
  if (Cycles) {
    const auto &Blocks = array(Binding, "blocks");
    emitControlSlice(s, Blocks, true);
    emitControlSlice(s, Blocks, false);
    // Materialize a concrete lead and period before kernel reduction. Search
    // failure or an exhausted trace cannot certify divergence.
    s << R"(abbrev TraceEnd := Nat × Nat
def evidence (keep : List (Nat × Nat)) (e : TraceEnd) : Ending :=
  if e.2 == 0 then .stop 32 else .cycle e.1 e.2 keep
def detect (p : Program) (z : Regs) (keep : List (Nat × Nat)) : Option TraceEnd := Id.run do
  let mut seen : List (Nat × Config) := []
  let mut c := Program.init z
  for i in [:32] do
    for (lead, d) in seen do
      if c.pc == d.pc && keep.all (fun (w,r) => (c.regs w r).same (d.regs w r)) &&
         p.cycles keep (i-lead) d then
        return some (lead, i-lead)
    seen := (i,c) :: seen
    match p.step c with
    | .next d => c := d
    | _ => return some (0,0)
  return none
def search (xs : List Nat) : Option (List Nat × TraceEnd × TraceEnd) := do
  let z := entry xs
  let a ← detect beforeP z beforeKeep
  let b ← detect afterP z afterKeep
  guard (a.2 != 0 || b.2 != 0)
  guard (beforeP.)"
      << Predicate
      << R"( afterP z (evidence beforeKeep a) (evidence afterKeep b))
  return (xs,a,b)
def found : List Nat × TraceEnd × TraceEnd := by_elab
  let some x := candidates.findSome? search | throwError "no witness"
  return Lean.toExpr x
def inputs := found.1
def oldEnd := evidence beforeKeep found.2.1
def newEnd := evidence afterKeep found.2.2
)";
    if (!Total)
      s << R"(theorem programVerified : ¬beforeP.Refines afterP :=
  Program.not_refines_of_refutes (z:=entry inputs) (eo:=oldEnd) (en:=newEnd) (by decide +kernel)
)";
    s << R"(#eval IO.println ("CYCLE " ++ (Lean.toJson found.2).compress)
def describe (p : Program) (e : Ending) : String × List (Option Nat) :=
  match p.fate (entry inputs) e with
  | some (.returns o) => ("returns", o.values.map fun x =>
    match x.value with
    | .val v => some v.toNat
    | .poison => none)
  | some .undefined => ("undefined", [])
  | some .diverges => ("diverges", [])
  | none => ("unresolved", [])
def left := describe beforeP oldEnd
def right := describe afterP newEnd
#eval IO.println ("ENDS " ++ (Lean.toJson (left.1, right.1)).compress)
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (inputs, (left.2, right.2))).compress)
)";
  } else {
    s << R"(def ending := Ending.stop 32
def bad (xs : List Nat) := beforeP.)"
      << Predicate << R"( afterP (entry xs) ending ending
)";
    if (Total || Binding.getArray("blocks"))
      s << R"(def inputs : List Nat := by_elab
  let some x := candidates.find? bad | throwError "no witness"
  return Lean.toExpr x
)";
    else
      s << "def inputs := (candidates.find? bad).getD []\n";
    if (!Total)
      s << R"(theorem programVerified : ¬beforeP.Refines afterP :=
  Program.not_refines_of_refutes (z:=entry inputs) (eo:=ending) (en:=ending) (by decide +kernel)
)";
    s << R"(def endingName (p : Program) : String :=
  match p.fate (entry inputs) ending with
  | some (.returns _) => "returns"
  | some .undefined => "undefined"
  | some .diverges => "diverges"
  | none => "unresolved"
#eval IO.println ("ENDS " ++ (Lean.toJson (endingName beforeP, endingName afterP)).compress)
def observation (p : Program) : List (Option Nat) :=
  match p.fate (entry inputs) ending with
  | some (.returns o) => o.values.map fun x =>
    match x.value with
    | .val v => some v.toNat
    | .poison => none
  | _ => []
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (inputs, (observation beforeP).zip (observation afterP))).compress)
)";
  }
  if (!Total)
    s << R"(open Lean
run_cmd do
  for ax in (← collectAxioms ``programVerified) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return code;
}
static std::string branchSource(const O &Binding) {
  std::string Source;
  raw_string_ostream OS(Source);
  OS << R"(import GMIR
open GMIR
set_option linter.unusedSimpArgs false
inductive Destination where
  | inactive
  | undefined
  | next (block : Nat)
abbrev Word := Value )"
     << num(Binding, "width") << R"(
def route (p : Pred) (t f : Nat) (active : Bool) (x y : Word) : Destination :=
  if active then
    match compareVal p x y with
    | .poison => .undefined
    | .val bit => .next (if bit = 1 then t else f)
  else .inactive
)";
  for (const auto *Key : {"old", "new"}) {
    const auto &Edge = array(Binding, Key);
    OS << "def " << (StringRef(Key) == "old" ? "before" : "after")
       << " := route ." << *Edge[0].getAsString() << " " << Edge[1] << " "
       << Edge[2] << "\n";
  }
  OS << R"(theorem verified : before = after := by
  funext active x y
  cases active <;> cases x <;> cases y <;> try rfl
  simp only [before, after, route, compareVal, BitVec.ofBool]
  simp [BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule]
  all_goals split <;> split <;> first | rfl | omega
abbrev Route := Bool → Word → Word → Destination
def dispatch {n : Nat} (r : Route) (active : Fin n → Bool) (x y : Fin n → Word) :=
  fun i => r (active i) (x i) (y i)
theorem programVerified {n : Nat} {α : Type} (context : ((Fin n → Bool) →
    (Fin n → Word) → (Fin n → Word) → Fin n → Destination) → α) :
    context (dispatch before) = context (dispatch after) := by rw [verified]
open Lean
run_cmd do
  for ax in (← collectAxioms ``programVerified) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return Source;
}

// Reverse claims swap the raw operands first. Always complement the source
// of the current direction, leaving the captured instructions untouched.
static V flipCondition(const O &DAG) {
  A Nodes = array(DAG, "nodes"), Outputs = array(DAG, "outputs");
  auto &Pair = *Outputs.back().getAsArray();
  Nodes.push_back(A{"G_XOR", A{1}, A{Pair[0], A{"lit", 1, "1"}}});
  Pair[0] = A{"n", Nodes.size() - 1, 0};
  return Canonical{Nodes}.dag(array(DAG, "inputs"), Outputs);
}

std::string controlSource(const O &binding) {
  if (binding.getString("kind") == "Branch")
    return branchSource(binding);
  auto &blocks = array(binding, "blocks");
  const auto *Order = binding.getArray("blockOrder");
  std::string source;
  raw_string_ostream s(source);
  s << R"(import GMIR
import GMIR.Simulation
open GMIR RegionCore
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
abbrev Edges := List (Nat × Nat × Nat)
def ca : Edges := )";
  triples(s, array(binding, "oldConst"));
  s << "\ndef cb : Edges := ";
  triples(s, array(binding, "newConst"));
  // Share the proof combinator and identical DAGs, but check the link to
  // each actual pair of instruction lists and its frame independently.
  s << R"(
def invariant (xs : Edges) : Rel :=
  {kill := 2^4096-1, pairs := xs, oldConst := ca, newConst := cb}
def post (d : Rel) (outs : Edges) := invariant (d.pairs ++ outs)
def rule (a b : Block) (d : Rel) (ins outs : Edges) :=
  regionRule a.insts b.insts ins d.oldConst d.newConst outs
theorem checked (a b : Block) (d : Rel) (ins outs : Edges) (r : Rule)
    (link : rule a b d ins outs = r) (valid : r.Valid)
    (ok : regionOK d a.insts b.insts ins d.oldConst d.newConst outs (post d outs) = true) :
    InstsSim d a.insts b.insts (post d outs) := by
  unfold rule at link
  exact InstsSim.region (link ▸ valid) ok
)";
  std::map<std::string, unsigned> Rules;
  for (unsigned I = 0; I < blocks.size(); ++I) {
    const auto &B = obj(blocks[I]);
    const auto &Outputs = array(B, "outputs");
    bool Flip = B.getBoolean("flip").value_or(false);
    bool Guarded = B.getObject("reverseDag");
    V Flipped = Flip && !Guarded ? flipCondition(object(B, "dag")) : V(nullptr);
    const auto &DAG = Flip && !Guarded ? obj(Flipped) : object(B, "dag");
    s << "namespace B" << I << "\n";
    auto [It, Inserted] = Rules.emplace(bytes(V(O(DAG))), I);
    if (Inserted) {
      emitRewrite(s, DAG);
      emitValid(s, DAG);
    }
    auto Prefix = Inserted ? "" : "B" + std::to_string(It->second) + ".";
    s << "def a : Block := ";
    emitBlock(s, B, true);
    s << "\ndef b : Block := ";
    emitBlock(s, B, false, Order);
    s << "\ndef ins : Edges := ";
    triples(s, array(B, "inputs"));
    s << "\ndef outs : Edges := ";
    triples(s, Outputs);
    if (I)
      s << "\ndef pre := invariant ins";
    else
      s << "\ndef pre : Rel := {kill := 2^4096-1}";
    if (Flip) {
      s << R"(
def marked := (outs.dropLast.map fun o => (false, o)) ++ [(true, 1,)"
        << num(B, "oldCondition") << "," << num(B, "newCondition") << R"()]
def result : Rel := { invariant (pre.pairs ++ plainOuts marked) with flips := flipOuts marked }
)";
    } else
      s << "\n";
    if (Guarded)
      s << R"(def cs := oldConds a.insts ins pre.oldConst
def ct := newConds b.insts ins pre.newConst
theorem link : guardRule (pick cs (List.range cs.length)) ct )";
    else
      s << "theorem link : ";
    s << (Flip ? "(flipRule a.insts b.insts ins pre.oldConst pre.newConst "
                 "marked)"
               : "(rule a b pre ins outs)")
      << " = " << Prefix << "rewrite := rfl\n"
      << "theorem body : InstsSim pre a.insts b.insts "
      << (Flip ? "result" : "(post pre outs)") << " :=\n";
    if (Guarded)
      s << "  InstsSim." << (Flip ? "flipTraps" : "traps")
        << " (ins:=ins) (ca:=pre.oldConst) (cb:=pre.newConst) (outs:="
        << (Flip ? "marked" : "outs") << R"() (ct:=ct)
    (is:=List.range cs.length) (us:=[]) (ks:=List.range ct.length)
    (guardRule_valid.mp (link ▸ )"
        << Prefix << "verified)) rfl";
    else if (Flip)
      s << "  InstsSim.flipRegion (link ▸ " << Prefix << "verified)";
    else
      s << "  checked a b pre ins outs _ link " << Prefix << "verified";
    s << " (by decide +kernel)\nend B" << I << "\n";
  }
  s << "def invariantAt : Nat → Rel\n";
  for (unsigned i = 0; i < blocks.size(); i++)
    s << "  | " << i << " => B" << i << ".pre\n";
  s << "  | _ => {}\n";
  for (bool old : {true, false}) {
    s << "def "
      << (old     ? "beforeP"
          : Order ? "alignedP"
                  : "afterP")
      << " : Program := ⟨[";
    for (unsigned i = 0; i < blocks.size(); i++) {
      if (i)
        s << ",";
      s << "B" << i << (old ? ".a" : ".b");
    }
    s << "],by decide +kernel⟩\n";
  }
  s << (Order ? "theorem aligned : beforeP.Refines alignedP :=\n"
              : "theorem programVerified : beforeP.Refines afterP :=\n")
    << "  Program.refines_of_blocks invariantAt (by decide +kernel)\n";
  for (unsigned i = 0; i < blocks.size(); i++)
    s << "    (.cons (.mk B" << i << ".body (by decide +kernel))\n";
  s << "      (.nil " << blocks.size() << ")" << std::string(blocks.size(), ')')
    << "\n";
  if (Order) {
    emitTarget(s, blocks, *Order);
    A Positions = *Order;
    for (unsigned I = 0; I < Order->size(); ++I)
      Positions[integer((*Order)[I])] = I;
    s << "theorem programVerified : beforeP.Refines afterP :=\n"
      << "  Program.Refines.relabel (order := " << V(A(*Order))
      << ") (inv := " << V(std::move(Positions))
      << ") aligned (by decide +kernel)\n";
  }
  s << R"(open Lean
run_cmd do
  for ax in (← collectAxioms ``programVerified) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return source;
}
} // namespace mir
