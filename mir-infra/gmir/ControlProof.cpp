#include "Control.h"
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
void block(raw_ostream &s, const O &b, bool old) {
  s << "⟨";
  code(s, array(b, old ? "old" : "new"));
  auto &edges = array(b, old ? "oldEdges" : "newEdges");
  if (edges.empty())
    s << ",.ret \"S_ENDPGM 0\" [(32,1048576)]";
  else {
    if (edges.size() == 1)
      s << ",.br";
    else
      s << ",.brcond " << num(b, old ? "oldCondition" : "newCondition");
    for (auto &edge : edges) {
      s << " " << arr(edge)[0] << " ";
      code(s, arr(arr(edge)[1]));
    }
  }
  s << "⟩";
}
} // namespace
std::string controlSource(const O &binding) {
  auto &blocks = array(binding, "blocks");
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
  for (unsigned i = 0; i < blocks.size(); i++) {
    auto &b = obj(blocks[i]);
    auto &dag = object(b, "dag");
    s << "\nnamespace B" << i << "\ndef rewrite : Rule := gmir% r#\""
      << V(O(dag)) << "\"#\n";
    emitValid(s, dag);
    s << "def before : Block := ";
    block(s, b, true);
    s << "\ndef afterB : Block := ";
    block(s, b, false);
    s << "\ndef ins : Edges := ";
    triples(s, array(b, "inputs"));
    s << "\ndef outs : Edges := ";
    triples(s, array(b, "outputs"));
    s << "\ndef carry : Edges := ";
    triples(s, array(b, "carry"));
    s << "\ndef pre : Rel := {kill := 2^256-1, pairs := carry";
    if (i)
      s << ", oldConst := ca, newConst := cb";
    s << "}\ndef post : Rel := {kill := 2^256-1, pairs := carry ++ outs, "
         "oldConst := ca, newConst := cb}\n"
      << "theorem link : regionRule before.insts afterB.insts ins pre.oldConst "
         "pre.newConst outs = rewrite := rfl\n"
      << "theorem body : InstsSim pre before.insts afterB.insts post :=\n"
      << "  InstsSim.region (ins:=ins) (ca:=pre.oldConst) (cb:=pre.newConst) "
         "(outs:=outs) (link ▸ verified) (by decide +kernel)\n"
      << "end B" << i << "\n";
  }
  s << "def invariantAt : Nat → Rel\n";
  for (unsigned i = 0; i < blocks.size(); i++)
    s << "  | " << i << " => B" << i << ".pre\n";
  s << "  | _ => {}\n";
  for (bool old : {true, false}) {
    s << "def " << (old ? "beforeP" : "afterP") << " : Program := ⟨[";
    for (unsigned i = 0; i < blocks.size(); i++) {
      if (i)
        s << ",";
      s << "B" << i << (old ? ".before" : ".afterB");
    }
    s << "],by decide +kernel⟩\n";
  }
  s << "theorem programVerified : beforeP.Refines afterP :=\n"
    << "  Program.refines_of_blocks invariantAt (by decide +kernel)\n";
  for (unsigned i = 0; i < blocks.size(); i++)
    s << "    (.cons (.mk B" << i << ".body (by decide +kernel))\n";
  s << "      (.nil " << blocks.size() << ")" << std::string(blocks.size(), ')')
    << "\n";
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
