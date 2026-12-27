#include "Control.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/SmallString.h"
namespace mir {
namespace {
void triples(raw_ostream &s, const A &rows) {
  s << "[";
  unsigned count = 0;
  for (auto &v : rows) {
    auto &t = arr(v);
    if (count++)
      s << ",";
    s << "(" << t[0] << "," << t[1] << ",";
    if (auto str = t[2].getAsString())
      s << "0x" << *str;
    else
      s << t[2];
    s << ")";
  }
  s << "]";
}
void list(raw_ostream &s, const A &code, unsigned begin, unsigned end) {
  s << "[";
  for (unsigned i = begin; i < end; i++) {
    if (i != begin)
      s << ",";
    emitInstruction(s, arr(code[i]));
  }
  s << "]";
}
} // namespace
// Each theorem names its precise old and new lists. A local proof may be
// shared but every frame, list, and link to regionRule is independently
// kernel checked. Balanced concatenation bounds elaboration depth.
std::string sequenceSource(const O &binding) {
  auto &plan = object(binding, "slice");
  auto &steps = array(plan, "segments"), &ps = array(binding, "programs");
  auto &old = obj(ps[0]), &now = obj(ps[1]);
  auto &a = array(old, "insts"), &b = array(now, "insts");
  for (auto key : {"width", "location", "terminal"})
    require(field(old, key) == field(now, key), "inconsistent sequence return");
  require(!old.get("observations") && !now.get("observations"),
          "tuple in sequence");
  std::string code;
  raw_string_ostream s(code);
  s << R"(import GMIR
import GMIR.Simulation
open GMIR RegionCore
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
abbrev Ports := List (Nat × Nat × Nat)
structure Piece where
  common : List Inst
  a : List Inst
  b : List Inst
  ins : Ports
  outs : Ports
def Piece.l (p : Piece) := p.common ++ p.a
def Piece.r (p : Piece) := p.common ++ p.b
def Piece.rule (p : Piece) (d : Rel) :=
  regionRule p.a p.b p.ins d.oldConst d.newConst p.outs
theorem Piece.sim (p : Piece) (d e : Rel) {r : Rule} (v : r.Valid)
    (link : p.rule d = r)
    (ok : chunkOK d p.common && regionOK d p.a p.b p.ins d.oldConst d.newConst p.outs e = true) :
    InstsSim d p.l p.r e :=
  (InstsSim.same (Bool.and_eq_true_iff.mp ok).1).append
    (InstsSim.region (ins:=p.ins) (ca:=d.oldConst) (cb:=d.newConst) (outs:=p.outs)
      (show (p.rule d).Valid from link ▸ v) (Bool.and_eq_true_iff.mp ok).2)
)";
  APInt mask(a.size() + b.size() + 1, 0);
  for (auto &v : array(plan, "kill"))
    mask.setBit(integer(v));
  SmallString<256> digits;
  mask.toString(digits, 16, false, false);
  s << "def d0 : Rel := {kill := 0x" << digits
    << "}\ndef d : Rel := {d0 with oldConst := ";
  triples(s, array(plan, "oldConstants"));
  s << ", newConst := ";
  triples(s, array(plan, "newConstants"));
  s << "}\n";
  std::map<std::string, unsigned> proofs;
  unsigned i = 0, j = 0, k = 0;
  for (auto &v : steps) {
    auto &cut = obj(v);
    auto &l = array(cut, "old"), &r = array(cut, "new");
    auto x = integer(l[0]), y = integer(r[0]);
    require(x >= i && y >= j && x - i == y - j, "unpaired common prefix");
    auto &dag = object(cut, "dag");
    auto [pos, fresh] = proofs.emplace(bytes(field(cut, "dag")), proofs.size());
    auto q = pos->second;
    if (fresh) {
      s << "namespace Q" << q << "\ndef rewrite : Rule := gmir% r#\""
        << pos->first << "\"#\n";
      emitValid(s, dag);
      s << "end Q" << q << "\n";
    }
    s << "def c" << k << " : Piece := ⟨";
    list(s, a, i, x);
    s << ",";
    i = integer(l[1]);
    j = integer(r[1]);
    list(s, a, x, i);
    s << ",";
    list(s, b, y, j);
    s << ",";
    triples(s, array(cut, "inputs"));
    s << ",";
    triples(s, A{field(cut, "output")});
    auto d = k ? "d" : "d0";
    s << "⟩\ntheorem t" << k << " : InstsSim " << d << " c" << k << ".l c" << k
      << ".r d := c" << k << ".sim " << d << " d Q" << q
      << ".verified rfl (by decide +kernel)\n";
    ++k;
  }
  require(a.size() - i == b.size() - j, "unpaired final context");
  s << "def ending : List Inst := ";
  list(s, a, i, a.size());
  s << "\ntheorem tailOK : InstsSim d ending ending d := InstsSim.same (by "
       "decide +kernel)\n";
  auto tree = [&](auto &&self, unsigned first, unsigned end,
                  unsigned side) -> void {
    if (first + 1 == end) {
      if (first == k)
        s << (side == 2 ? "tailOK" : "ending");
      else if (side == 2)
        s << "t" << first;
      else
        s << "c" << first << (side ? ".r" : ".l");
      return;
    }
    auto mid = (first + end) / 2;
    s << "(";
    if (side == 2)
      s << "InstsSim.append ";
    self(self, first, mid, side);
    s << (side == 2 ? " " : " ++ ");
    self(self, mid, end, side);
    s << ")";
  };
  s << "def pack (body : List Inst) : Program := ⟨[⟨body,.ret \""
    << str(old, "terminal") << "\" [(" << num(old, "width") << ","
    << num(old, "location") << ")]⟩],by rfl⟩\n";
  s << "theorem wrap {a b : List Inst} (ok : InstsSim d0 a b d) : (pack "
       "a).Refines (pack b) :=\n"
       "  Program.refines_of_blocks (fun _ => d0) (by decide +kernel)\n"
       "    (.cons (.mk ok (by decide +kernel)) (.nil 1))\n";
  s << "def beforeP := pack ";
  tree(tree, 0, k + 1, 0);
  s << "\ndef afterP := pack ";
  tree(tree, 0, k + 1, 1);
  s << "\ntheorem programVerified : beforeP.Refines afterP := wrap ";
  tree(tree, 0, k + 1, 2);
  s << R"(
open Lean
run_cmd do
  for ax in (← collectAxioms ``programVerified) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return code;
}
} // namespace mir
