#include "Control.h"
#include "Projection.h"
namespace mir {
namespace {
constexpr unsigned first = 1 << 20;
// Align the deterministic tail backwards from the return. Every value
// crossing the cut becomes an output in the prefix theorem. The choice
// itself remains a ChoiceInst, never an interned pure expression.
bool cutChoice(O &b, A &streams, const A &widths, const A &origins,
               const A &nodes) {
  auto &l = array(obj(streams[0]), "insts");
  auto &r = *streams[1].getAsObject()->getArray("insts");
  auto find = [](const A &code) -> unsigned {
    unsigned at = code.size();
    for (unsigned i = 0; i < code.size(); i++) {
      auto &ins = arr(code[i]);
      if (ins.size() != 5 && !(ins.size() == 6 && ins[3] == "G_UNMERGE_VALUES"))
        return code.size();
      if (ins[3] == "G_IMPLICIT_DEF" || ins[3] == "G_ANYEXT" ||
          ins[3] == "G_FREEZE") {
        if (at != code.size())
          return code.size();
        at = i;
      }
    }
    return at;
  };
  unsigned x = find(l), y = find(r);
  if (x == l.size() || y == r.size() || l.size() - x != r.size() - y)
    return false;
  std::map<unsigned, unsigned> rename;
  std::set<unsigned> used;
  A roots, outs, kills;
  // Program expands an unmerge into two writes with the same MI index.
  auto Origin = [&](unsigned Side, const A &Inst) -> const V & {
    unsigned Slot = Inst.size() == 6 ? integer(Inst[5]) : 0;
    return arr(arr(origins[Side])[integer(Inst[0])])[2 + 2 * Slot];
  };
  auto pair = [&](unsigned a, unsigned c) {
    if (a >= first || c >= first)
      return a == c;
    if ((a < x) != (c < y))
      return false;
    auto [it, fresh] = rename.emplace(c, a);
    if (!fresh)
      return it->second == a;
    if (!used.insert(a).second || a >= l.size() || c >= r.size() ||
        arr(l[a])[1] != arr(r[c])[1])
      return false;
    if (a < x) {
      roots.push_back(A{Origin(0, arr(l[a])), Origin(1, arr(r[c]))});
      outs.push_back(A{arr(l[a])[1], a, a});
    }
    return true;
  };
  for (unsigned i = x, j = y; i < l.size(); ++i, ++j) {
    auto &a = arr(l[i]), &c = arr(r[j]);
    if (a.size() != c.size() || a[1] != c[1] || a[3] != c[3] ||
        !pair(integer(a[2]), integer(c[2])))
      return false;
    auto &as = arr(a[4]), &cs = arr(c[4]);
    if (as.size() != cs.size())
      return false;
    for (unsigned k = 0; k < as.size(); k++) {
      auto &u = arr(as[k]), &v = arr(cs[k]);
      if (u[0] != v[0] || u[1] != v[1] ||
          (u[0] == "read" ? !pair(integer(u[2]), integer(v[2])) : u != v))
        return false;
    }
  }
  if (roots.empty() || roots.size() > 4)
    return false;
  for (unsigned j = 0; j < r.size(); ++j) {
    auto &c = *r[j].getAsArray();
    if (integer(c[2]) < first)
      c[2] = rename.emplace(j, l.size() + j).first->second;
    for (auto &arg : *c[4].getAsArray()) {
      auto &v = *arg.getAsArray();
      if (v[0] == "read" && integer(v[2]) < first)
        v[2] = rename.at(integer(v[2]));
    }
    if (j >= y &&
        !std::equal(c.begin() + 1, c.end(), arr(l[x + j - y]).begin() + 1))
      return false;
  }
  for (unsigned i = 0; i < x; i++)
    kills.push_back(i);
  for (unsigned j = 0; j < y; j++)
    if (rename.at(j) >= l.size())
      kills.push_back(rename.at(j));
  b["cuts"] = A{x, y};
  b["kill"] = std::move(kills);
  b["outputs"] = std::move(outs);
  b["dag"] = Canonical{nodes}.dag(widths, roots);
  return array(object(b, "dag"), "nodes").size() <= 64;
}
void choiceProof(raw_ostream &s, const O &b) {
  auto &d = object(b, "dag");
  s << "def rewrite : Rule := gmir% r#\"" << V(O(d)) << "\"#\n";
  emitValid(s, d);
  auto &streams = array(b, "effects");
  auto &p = obj(streams[0]);
  auto &cuts = array(b, "cuts");
  auto &choice = arr(array(p, "insts")[integer(cuts[0])]);
  bool Pick = choice[3] == "G_IMPLICIT_DEF";
  bool Extend = choice[3] == "G_ANYEXT";
  StringRef Site = Pick ? "pick" : Extend ? "anyext" : "freeze";
  auto list = [&](StringRef name, const A &a, unsigned begin, unsigned end) {
    s << "def " << name << " : List Inst := [";
    for (unsigned i = begin; i < end; i++) {
      if (i != begin)
        s << ",\n";
      emitInstruction(s, arr(a[i]));
    }
    s << "]\n";
  };
  list("suffixCode", array(p, "insts"), integer(cuts[0]) + 1,
       array(p, "insts").size());
  for (unsigned k : {0u, 1u}) {
    auto name = k ? "after" : "before";
    list(name, array(obj(streams[k]), "insts"), 0, integer(cuts[k]));
    s << "def " << name << "P : ChoiceProgram := ⟨[⟨" << name
      << ".map ChoiceInst.det ++ ([." << Site << " ";
    if (Extend)
      s << arr(arr(choice[4])[0])[1] << " ";
    s << choice[1] << " " << choice[2];
    if (!Pick)
      s << " " << arr(arr(choice[4])[0])[2];
    s << "] ++ suffixCode.map ChoiceInst.det), ";
    emitReturn(s, p);
  }
  s << "def ins : List (Nat × Nat × Nat) := [";
  unsigned i = 0;
  for (auto &w : array(d, "inputs")) {
    if (i)
      s << ",";
    s << "(" << w << "," << first + i << "," << first + i << ")";
    ++i;
  }
  s << "]\ndef outs : List (Nat × Nat × Nat) := [";
  i = 0;
  for (auto &t : array(b, "outputs")) {
    if (i++)
      s << ",";
    s << "(" << arr(t)[0] << "," << arr(t)[1] << "," << arr(t)[2] << ")";
  }
  s << "]\ndef pre : Rel := {}\ndef post : Rel := {kill := 0";
  for (auto &k : array(b, "kill"))
    s << " + 2^" << k;
  s << ", pairs := outs}\n"
    << R"(theorem link : regionRule before after ins [] [] outs = rewrite := rfl
theorem front : InstsSim pre before after post :=
  InstsSim.region (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs) (link ▸ verified) (by decide +kernel)
theorem tailSim : InstsSim post suffixCode suffixCode post := InstsSim.same (by decide +kernel)
theorem programVerified : beforeP.Refines afterP :=
  ChoiceProgram.refines_of_blocks (fun _ => pre) (by decide)
    (.cons (.mk ((ChoicesSim.det front).append ((ChoicesSim.)"
    << Site << " (D':=post) " << (Pick ? "" : "(by decide +kernel) ")
    << R"((by decide +kernel)).append
       (ChoicesSim.det tailSim))) (by decide +kernel)) (.nil 1))
)";
}
void memoryProof(raw_ostream &s, const O &b) {
  auto &streams = array(b, "effects");
  for (unsigned k : {0u, 1u}) {
    auto &p = obj(streams[k]);
    s << "def " << (k ? "afterP" : "beforeP") << " : MemoryProgram := ⟨[⟨[";
    unsigned i = 0;
    for (auto &v : array(p, "insts")) {
      if (i++)
        s << ",\n";
      auto &a = arr(v);
      if (a[3] == "G_STORE") {
        s << ".access {kind := .store, place := .space 1, aw := 64, addr := "
          << a[4] << ", size := " << integer(a[1]) / 8
          << ", align := " << *a[5].getAsString() << ", w := " << a[1]
          << ", reg := " << a[2] << ", origin := " << a[0] << "}";
      } else {
        s << ".pure (.det ";
        emitInstruction(s, a);
        s << ")";
      }
    }
    s << "],.ret \"" << str(p, "terminal") << "\" [(" << num(p, "width") << ","
      << num(p, "location") << ")]⟩],by decide +kernel,by decide +kernel⟩\n";
  }
  // The permission table is keyed by storage, not pointer space.
  s << "def contract : MemoryContract := ⟨[]⟩\ndef witness : MemoryWitness := "
       "⟨[";
  unsigned i = 0;
  for (auto &w : array(b, "widths")) {
    if (i)
      s << ",";
    s << "(" << w << "," << first + i << ","
      << (integer(w) == 64 ? 4096 : i + 1) << ")";
    ++i;
  }
  s << R"(],[(0,4096,8,2)],[],1,[[]],(List.range 8).map (fun i => (0,4096+i))⟩
theorem returnsNormally : MemoryProgram.traps contract afterP witness = false := by decide +kernel
theorem programVerified : ¬beforeP.Refines contract afterP :=
  MemoryProgram.not_refines_of_refutes (w:=witness) (by decide +kernel)
def byteAt (p : MemoryProgram) (k : Nat × Nat) : Option Nat :=
  match p.follow witness.coins (MemoryProgram.init (witness.entry contract)) with
  | .done o => match o.mem.bytes k.1 k.2 with
    | .val b => some b.toNat
    | .poison => none
  | _ => none
def probed := witness.probes.map fun k => (k, byteAt beforeP k, byteAt afterP k)
#eval IO.println ("WITNESS " ++ (Lean.toJson (witness.regs, probed)).compress)
)";
}
} // namespace
V effectBinding(bool choice, A &streams, const A &inputs, const A &widths,
                const A &origins, const A &nodes, StringRef Exit) {
  auto &l = obj(streams[0]), &r = obj(streams[1]);
  for (auto k : {"terminal", "location", "width"})
    if (field(l, k) != field(r, k))
      return nullptr;
  if (l.get("observations") || r.get("observations"))
    if (!l.get("observations") || !r.get("observations") ||
        field(l, "observations") != field(r, "observations"))
      return nullptr;
  O b{{"kind", choice ? "Choice" : "Memory"},
      {"direction", "new_refines_old"},
      {"entry", A(inputs)},
      {"widths", A(widths)},
      {"exit", Exit.str()}};
  if (choice) {
    if (!cutChoice(b, streams, widths, origins, nodes))
      return nullptr;
  } else {
    b["memory"] = O{{"model", "sequential"},
                    {"scope", "one-execution-context"},
                    {"interference", "no-other-agent"},
                    {"spaces", A{1}}};
  }
  b["effects"] = std::move(streams);
  return b;
}
std::string effectSource(const O &b, bool negative) {
  bool memory = str(b, "kind") == "Memory";
  if (negative != memory)
    return {};
  std::string source;
  raw_string_ostream s(source);
  s << "import GMIR\nopen GMIR RegionCore\nset_option maxRecDepth "
       "4096\nset_option maxHeartbeats 2000000\nset_option "
       "linter.unusedSimpArgs false\n";
  if (memory)
    memoryProof(s, b);
  else
    choiceProof(s, b);
  s << "open Lean\nrun_cmd do\n  for theoremName in [``programVerified, "
    << (memory ? "``returnsNormally" : "``verified") << R"(] do
    for ax in (← collectAxioms theoremName) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return source;
}
} // namespace mir
