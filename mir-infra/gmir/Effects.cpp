#include "FloatFlow.h"
#include "Licence.h"
#include "Projection.h"
namespace mir {
namespace {
constexpr unsigned first = EntryBase;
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
  bool SetPC = p.get("undefPC");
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
    s << "] ++ ";
    if (SetPC)
      s << "(suffixCode.map ChoiceInst.det ++ [.pick 64 "
        << arr(array(p, "observations").back())[1] << "])";
    else
      s << "suffixCode.map ChoiceInst.det";
    s << "), ";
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
theorem )"
    << (b.getObject("wave") ? "sourceVerified" : "programVerified")
    << R"( : beforeP.Refines afterP :=
  ChoiceProgram.refines_of_blocks (fun _ => pre) (by decide)
    (.cons (.mk ((ChoicesSim.det front).append ((ChoicesSim.)"
    << Site << " (D':=post) " << (Pick ? "" : "(by decide +kernel) ")
    << R"((by decide +kernel)).append
       ()";
  if (SetPC)
    s << "(ChoicesSim.det tailSim).append (ChoicesSim.pick (D':=post) (by "
         "decide +kernel))";
  else
    s << "ChoicesSim.det tailSim";
  s << "))) (by decide +kernel)) (.nil 1))\n";
}
} // namespace
static void emitLoadEffect(raw_ostream &S, const A &Load, const V &Address) {
  unsigned W = integer(Load[3]), Count = integer(Load[4]);
  S << "{kind := .load, place := .space " << Load[6] << ", aw := " << Load[7]
    << ", addr := " << Address << ", size := " << W * Count / 8
    << ", align := " << *Load[5].getAsString() << ", w := " << W * Count
    << ", lanes := " << Count << ", reg := " << Load[2]
    << ", origin := " << Load[0] << "}";
}
static void emitReads(raw_ostream &S, const O &Old) {
  if (!Old.get("loads")) {
    S << "def reads : List MemoryInst := []\n";
    return;
  }
  unsigned Temp = first + 1024;
  S << "def reads : List MemoryInst := ";
  for (auto &Item : array(Old, "loads")) {
    const auto &Load = arr(Item);
    unsigned W = integer(Load[3]), Count = integer(Load[4]);
    V Address = Load[1];
    if (auto *Words = Load[1].getAsArray()) {
      Address = Temp++;
      S << "[.pure (.det ";
      emitInstruction(
          S, A{Load[0], 64, Address, "G_MERGE_VALUES",
               A{A{"read", 32, (*Words)[0]}, A{"read", 32, (*Words)[1]}}});
      S << ")] ++ ";
    }
    S << "let e : MemoryEffect := ";
    emitLoadEffect(S, Load, Address);
    S << "\n  ";
    if (Count == 1) {
      S << "[.access e]";
    } else {
      // The range check prevents a vector from wrapping at the address
      // boundary. Separate lane loads preserve per-lane poison.
      S << "(e.vector " << W / 8 << " [";
      for (unsigned K = 0; K < Count; ++K) {
        if (K)
          S << ",";
        S << "(" << Temp++ << "," << integer(Load[2]) + K << ")";
      }
      S << "] (some " << Temp++ << ")).get (by decide +kernel)";
    }
    S << " ++ (";
  }
  S << "[]" << std::string(array(Old, "loads").size(), ')') << "\n";
}
// The pure computation receives raw loaded values immediately after
// the physical inputs, in the same locations as the ordered reads.
static void emitInputs(raw_ostream &S, const O &Dag, const A &Widths) {
  S << "def ins : List (Nat × Nat × Nat) := [";
  unsigned I = 0;
  for (auto &W : array(Dag, "inputs")) {
    if (I)
      S << ",";
    unsigned Loc = first + (I < Widths.size() ? I : 512 + I - Widths.size());
    S << "(" << W << "," << Loc << "," << Loc << ")";
    ++I;
  }
  S << "]\n";
}
static void emitBodyRule(raw_ostream &S, const O &Dag, const A &Widths) {
  emitRewrite(S, Dag);
  emitValid(S, Dag);
  emitInputs(S, Dag, Widths);
}
static void emitObservations(raw_ostream &S, const O &Old) {
  S << "def obs : List (Nat × Nat) := [";
  if (auto *Obs = Old.getArray("observations")) {
    unsigned I = 0;
    for (auto &Slot : *Obs) {
      if (I++)
        S << ",";
      S << "(" << arr(Slot)[0] << "," << arr(Slot)[1] << ")";
    }
  } else
    S << "(" << num(Old, "width") << "," << num(Old, "location") << ")";
  S << "]\n";
}
static void emitBodySimulation(raw_ostream &S, const O &Binding,
                               unsigned Kill) {
  emitBodyRule(S, object(Binding, "dag"), array(Binding, "widths"));
  S << "def post : Rel := {kill := 2^" << Kill << " - 1}\n"
    << R"(def outs := obs.map fun p => (p.1, p.2, p.2)
theorem link : regionRule before after ins [] [] outs = rewrite := rfl
theorem tailSim : InstsSim {} before after post :=
  InstsSim.region (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs) (link ▸ verified) (by decide +kernel)
)";
}
namespace {
// Track the returned lanes backwards through copies. Each extension needs
// its own witness. Never select two different high words for a shared site.
struct ReturnedExtension {
  const A *Site;
  unsigned Slot, Location, ReturnWidth;
  const A *Outer = nullptr;
  SmallVector<StringRef, 2> Assertions;
};
} // namespace
static SmallVector<ReturnedExtension> returnedExtensions(const O &Stream) {
  SmallVector<ReturnedExtension> Sites;
  std::map<unsigned, std::pair<unsigned, unsigned>> Live;
  if (const auto *Obs = Stream.getArray("observations")) {
    if (Obs->size() > 32)
      return {};
    for (auto [Slot, Entry] : llvm::enumerate(*Obs)) {
      unsigned Loc = integer(arr(Entry)[1]);
      Live.emplace(Loc, std::make_pair(Slot, Loc));
    }
  } else {
    unsigned Loc = num(Stream, "location");
    Live.emplace(Loc, std::make_pair(0, Loc));
  }
  const auto &Code = array(Stream, "insts");
  std::set<const A *> Seen;
  for (const auto &Item : llvm::reverse(Code)) {
    const auto &MI = arr(Item);
    auto It = Live.find(integer(MI[2]));
    if (It == Live.end())
      continue;
    auto Output = It->second;
    Live.erase(It);
    if ((MI[3] == "COPY" || MI[3] == "llvm.amdgcn.readfirstlane" ||
         MI[3] == "llvm.amdgcn.readlane") &&
        !Live.emplace(integer(arr(arr(MI[4])[0])[2]), Output).second)
      return {};
    if (MI[3] != "G_ANYEXT")
      continue;
    // Follow SSA reads through nested extensions. A shared choice cannot
    // take independent witnesses from two different observations.
    ReturnedExtension Site{&MI, Output.first, Output.second, integer(MI[1])};
    const A *Def = &MI;
    while (true) {
      if ((*Def)[3] == "G_ANYEXT") {
        if (!Seen.insert(Def).second)
          return {};
        Site.Site = Def;
        Sites.push_back(Site);
        Site.Outer = Def;
        Site.Assertions.clear();
      } else if (isAssertion((*Def)[3].getAsString()->split(':').first)) {
        Site.Assertions.push_back(*(*Def)[3].getAsString());
      } else if ((*Def)[3] != "COPY") {
        break;
      }
      unsigned Src = integer(arr(arr((*Def)[4])[0])[2]);
      if (Src >= integer((*Def)[2]) || Src >= Code.size())
        break;
      Def = &arr(Code[Src]);
      if ((*Def)[2] != Src)
        return {};
    }
  }
  if (!Live.empty() || llvm::any_of(Code, [&](const V &Item) {
        return arr(Item)[3] == "G_ANYEXT" && !Seen.count(&arr(Item));
      }))
    return {};
  return Sites;
}

// Trace the sole observation through copies. An unrelated instruction may
// separate the freeze from the return, but no arithmetic may change its value.
static bool returnsFreeze(const O &Stream) {
  if (Stream.get("observations"))
    return false;
  unsigned Location = num(Stream, "location");
  for (const auto &Item : llvm::reverse(array(Stream, "insts"))) {
    const auto &MI = arr(Item);
    if (MI[2] != Location)
      continue;
    if (MI[3] != "COPY")
      return MI[3] == "G_FREEZE";
    Location = integer(arr(arr(MI[4])[0])[2]);
  }
  return false;
}

static void emitSourceFixes(raw_ostream &S, const O &Binding) {
  S << R"(def fixes := beforeSites.map fun i => match i with
  | .pick .. => Fix.lit 0
  | .anyext .. => Fix.extend )"
    << (Binding.getString("fixExtensions") == "sign" ? "true" : "false") << R"(
  | _ => Fix.keep
def before := (fixAll beforeSites fixes).get (by decide +kernel)
)";
}

// A widened result can supply all the bits of a returned ANYEXT. The
// plan owes a refinement of the low bits as well as the full observation.
// Lean reconstructs both obligations from the original instruction streams.
static void emitChoicePlan(raw_ostream &S, const O &Binding, unsigned Kill) {
  const auto &Old = obj(array(Binding, "effects")[0]);
  const auto *Masks = Binding.getArray("freezeMasks");
  const auto *SourceFreezes = Binding.getArray("sourceFreezes");
  bool ReturnedFreeze = Binding.getString("fixChoices") == "returned-freeze";
  bool Freeze = !Masks && Binding.getString("fixChoices") == "freeze";
  auto Sites =
      Freeze ? SmallVector<ReturnedExtension>() : returnedExtensions(Old);
  const auto &Dag = object(Binding, "dag");
  const auto &Outputs = array(Dag, "outputs");
  const auto &Inputs = array(Dag, "inputs");
  const auto &Widths = array(Binding, "widths");
  A Nodes(array(Dag, "nodes")), Claims;
  bool Picks = Binding.getString("fixChoices") == "paired";
  bool Paired = Masks || Freeze || Picks ||
                Binding.getString("fixExtensions") == "paired";
  if (Paired) {
    const auto &New = obj(array(Binding, "effects")[1]);
    if (Freeze) {
      S << "def middle := afterSites.map ChoiceInst.beforeFreeze\n"
        << "def middleP : ChoiceProgram := ⟨[⟨middle, ";
      emitReturn(S, New);
    }
    S << "def target := " << (Freeze ? "middle" : "afterSites")
      << ".map fun i => (i, match i with\n";
    unsigned I = 0;
    for (const auto &Item : array(New, "insts")) {
      const auto &MI = arr(Item);
      if (MI[3] == "G_ANYEXT")
        S << "  | .anyext _ _ " << MI[2] << " _";
      else if (Masks && MI[3] == "G_FREEZE")
        S << "  | .freeze _ " << MI[2] << " _";
      else if (MI[3] == "G_IMPLICIT_DEF")
        S << "  | .pick _ " << MI[2];
      else
        continue;
      S << " => " << first + 512 + I++ << "\n";
    }
    require(Widths.size() + I == Inputs.size(), "target choice count");
    S << "  | _ => 0)\ndef after := target.map coined\n";
  } else {
    S << "def target := after.map fun i => (ChoiceInst.det i, 0)\n";
  }
  // Work from each returned word down to its narrowest source. Each
  // intermediate witness is a truncation of the same target word. Replay
  // intervening assertions on that witness, preserving their poison.
  std::map<const A *, V> LowBits;
  for (const auto &Site : Sites) {
    const auto &Root = arr(Outputs[Site.Slot]);
    V Ref = Site.Outer ? LowBits.at(Site.Outer) : Root[0];
    auto Operand = [&](StringRef Op, unsigned Index) -> V {
      const auto &Node = arr(Nodes[integer(arr(Ref)[1])]);
      require(Node[0] == Op, "missing extension candidate");
      return arr(Node[2])[Index];
    };
    for (unsigned I = 0; I < Site.Assertions.size(); ++I)
      Ref = Operand("require", 1);
    LowBits.emplace(Site.Site, Operand("G_ZEXT", 0));
    if (Site.Outer) {
      A Width{(*Site.Site)[1]};
      V Witness = appendScalar(Nodes, "G_TRUNC", Width, A{Root[1]});
      for (StringRef Op : llvm::reverse(Site.Assertions))
        Witness = appendScalar(Nodes, Op, Width, A{Witness});
      LowBits.at(Site.Outer) = std::move(Witness);
    }
  }
  // A strict AND with zero refines zero only if the witness is defined.
  auto AddDefined = [&](unsigned W, const V &Witness) {
    V Zero = A{"lit", W, std::string((W + 3) / 4, '0')};
    auto Masked = appendScalar(Nodes, "G_AND", A{W}, A{Witness, Zero});
    Claims.push_back(A{Zero, std::move(Masked)});
  };
  // planRule orders obligations by source instruction. A pick before
  // a returned extension must establish definedness before the low bits.
  unsigned Pick = 0, Frozen = 0;
  std::string ChoicePlan;
  raw_string_ostream PlanText(ChoicePlan);
  for (const auto &Item : array(Old, "insts")) {
    const auto &MI = arr(Item);
    if (ReturnedFreeze && MI[3] == "G_FREEZE") {
      // The old output is the unfrozen operand. Planned.freeze requires
      // the target word to be defined and to refine that operand.
      const auto &Output = arr(Outputs.front());
      AddDefined(integer(MI[1]), Output[1]);
      Claims.push_back(Outputs.front());
      PlanText << "  | .freeze w d r => some (.freeze w d r "
                  "(symExec after (fun _ j => .input j) w "
               << num(Old, "location") << ") 0)\n";
    } else if (SourceFreezes && MI[3] == "G_FREEZE") {
      // Planned.freeze needs both a defined witness and refinement of
      // the original operand under the matching target freeze track.
      const auto &Site = arr((*SourceFreezes)[Frozen++]);
      unsigned Index = integer(Site[0]), W = integer(MI[1]);
      AddDefined(W, A{"in", Index, W});
      Claims.push_back(A{Site[2], Site[2]});
      PlanText << "  | .freeze w " << MI[2] << " r => some (.freeze w " << MI[2]
               << " r (.input " << first + 512 + Index - Widths.size() << ") "
               << Site[1] << ")\n";
    } else if ((Picks || !Paired) && MI[3] == "G_IMPLICIT_DEF") {
      unsigned W = integer(MI[1]);
      V Witness = A{"lit", W, std::string((W + 3) / 4, '0')};
      if (Picks) {
        const auto &Witnesses = array(Binding, "pickWitnesses");
        require(Pick < Witnesses.size(), "missing source pick witness");
        Witness = Witnesses[Pick++];
        const auto &Ref = arr(Witness);
        PlanText << "  | .pick w " << MI[2] << " => some (.pick w " << MI[2];
        if (Ref[0] == "lit") {
          PlanText << " (.lit 0x" << *Ref[2].getAsString() << ")";
        } else {
          unsigned Index = integer(Ref[1]);
          require(Index >= Widths.size() && Index < Inputs.size(),
                  "missing target choice");
          unsigned Loc = first + 512 + Index - Widths.size();
          if (Inputs[Index] != W) {
            PlanText << " (.resize false (.input (n:=" << Inputs[Index] << ") "
                     << Loc << "))";
            Witness = appendScalar(
                Nodes, integer(Inputs[Index]) < W ? "G_ZEXT" : "G_TRUNC", A{W},
                A{Witness});
          } else {
            PlanText << " (.input " << Loc << ")";
          }
        }
        PlanText << ")\n";
      }
      AddDefined(W, Witness);
    } else if (!Sites.empty() && MI[3] == "G_ANYEXT") {
      auto *It = llvm::find_if(
          Sites, [&](const auto &Site) { return Site.Site == &MI; });
      require(It != Sites.end(), "missing returned extension");
      const auto &Root = arr(Outputs[It->Slot]);
      V Witness = Root[1];
      if (It->Outer)
        Witness = appendScalar(Nodes, "G_TRUNC", A{MI[1]}, A{Witness});
      auto Trunc =
          appendScalar(Nodes, "G_TRUNC", A{arr(arr(MI[4])[0])[1]}, A{Witness});
      Claims.push_back(A{LowBits.at(&MI), Trunc});
    }
  }
  // A returned freeze or extension takes the target word as its witness.
  // Other outputs still owe the original source-to-target refinement.
  for (unsigned Slot = 0; Slot < Outputs.size(); ++Slot) {
    const auto &Pair = Outputs[Slot];
    bool Planned = ReturnedFreeze ||
                   llvm::any_of(Sites, [&](const ReturnedExtension &Site) {
                     return Site.Slot == Slot;
                   });
    Claims.push_back(A{arr(Pair)[Planned ? 1 : 0], arr(Pair)[1]});
  }
  auto Plan = Canonical{Nodes}.dag(Inputs, Claims);
  V Guard = nullptr;
  for (unsigned I = Inputs.size(); I-- > Widths.size();) {
    V Atom = A{"defined", Inputs[I], I};
    Guard = Guard.getAsArray() ? V(A{"and", Atom, Guard}) : Atom;
  }
  unsigned CoinCount = Inputs.size() - Widths.size();
  if (CoinCount)
    (*Plan.getAsObject())["guard"] = std::move(Guard);
  emitRewrite(S, obj(Plan), Binding.get("frexp"));
  const auto *FreezeInputs = Binding.getArray("freezeInputs");
  emitInputs(S, obj(Plan), Widths);
  emitValid(S, obj(Plan), CoinCount, FreezeInputs);
  S << "def post : Rel := {kill := 2^" << Kill << " - 1}\n";
  // Internal extensions need no target word as a witness. Specialize
  // the source and keep every target choice universally quantified.
  auto EmitOutputs = [&] {
    if (Masks)
      S << "def outs := List.zipWith (fun m p => (m, false, p.1, p.2, p.2)) "
        << V(A(*Masks)) << " obs\n";
    else
      S << "def outs := obs.map fun p => (0, false, p.1, p.2, p.2)\n";
    S << "theorem link : planRule planned target ins [] [] outs = rewrite := "
         "rfl\n";
  };
  if (Freeze || (Paired && !Picks && Sites.empty() && !SourceFreezes)) {
    emitSourceFixes(S, Binding);
    S << "def planned := before.map Planned.det\n";
    EmitOutputs();
    S << "theorem body : ChoicesSim {} beforeSites "
      << (Freeze ? "middle" : "afterSites") << R"( post :=
  ChoicesSim.fixSource (fs:=fixes) (A':=before) (by rfl)
    (ChoicesSim.planned (ps:=planned) (bs:=target) (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs)
      (link ▸ verified) (by decide +kernel))
theorem )"
      << (Freeze                      ? "intermediate"
          : Binding.getObject("wave") ? "sourceVerified"
                                      : "programVerified")
      << " : beforeP.Refines " << (Freeze ? "middleP" : "afterP") << R"( :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide +kernel)
    (.cons (.mk body (by decide +kernel)) (.nil 1))
)";
    if (Freeze)
      S << R"(theorem frozen : middleP.Refines afterP :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide +kernel)
    (.cons (.mk (ChoicesSim.insertFreezes (code:=afterSites) (by decide +kernel)) (by decide +kernel)) (.nil 1))
theorem programVerified : beforeP.Refines afterP := intermediate.trans frozen
)";
    return;
  }
  S << "def plan : ChoiceInst → Option Planned\n" << ChoicePlan;
  for (const auto &Site : Sites) {
    S << "  | .anyext v w " << (*Site.Site)[2] << " r => some (.anyext v w "
      << (*Site.Site)[2] << " r ";
    if (Site.Outer)
      S << "(.resize false (symExec after (fun _ j => .input j) "
        << Site.ReturnWidth << " " << Site.Location << "))";
    else
      S << "(symExec after (fun _ j => .input j) w " << Site.Location << ")";
    S << " 0)\n";
  }
  if (!Paired && Binding.getString("fixChoices") == "zero")
    S << "  | .pick w d => some (.pick w d (.lit 0))\n";
  S << R"(  | .det i => some (.det i)
  | _ => none
def planned := (beforeSites.mapM plan).get (by decide +kernel)
)";
  EmitOutputs();
  S << "theorem body : ChoicesSim {} beforeSites "
    << (Paired ? "afterSites" : "(after.map ChoiceInst.det)") << " post :=\n  "
    << (FreezeInputs ? "ChoicesSim.plannedWithTracks" : "ChoicesSim.planned")
    << R"( (ps:=planned) (bs:=target) (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs)
    (link ▸ verified) (by decide +kernel)
theorem )"
    << (Binding.getObject("wave") ? "sourceVerified" : "programVerified")
    << R"( : beforeP.Refines afterP :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide +kernel)
    (.cons (.mk body (by decide +kernel)) (.nil 1))
)";
}
// When both sides return defined words, a differing low bit can rule out
// every choice of high bits in a source extension.
static void emitSeparateReturns(raw_ostream &S, const Twine &After) {
  S << "    simp (disch := decide) only [beforeP, afterP, beforeSites, "
    << After << R"(, input, regs, coins,
      ChoiceProgram.next, ChoiceProgram.follow, Program.init, List.getElem?_cons_zero,
      Jump.after, Jump.exec, ↓runWith_det, runWith, ChoiceInst.run, Inst.exec, Expr.traps,
      Expr.eval, Pieces.eval, Regs.env, Regs.set_same, Regs.set_other, Nat.reduceBEq,
      ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, entryRegs, List.find?, List.headD, List.tail,
      Bool.and_self, Bool.false_and, Bool.and_false, List.map_cons, List.map_nil,
      Op.eval, strict, resizeVal, ChoiceProgram.separateReturns, Obs.refinesB, seenAllB,
      Seen.refinesB, Bool.and_eq_true, Value.refinesB, GMIR.anyext, extractBits, freeze, band, bor, choose]
    all_goals simp +ground -failIfUnchanged [BitVec.setWidth_and]
    all_goals
      intro he
      have := congrArg (fun x => x.getLsbD separatingBit) he
      simp [separatingBit] at this
)";
}

// Only the source can be specialized to a particular choice. In the
// opposite direction prove refinement for arbitrary target choices, or
// refute it with a concrete run checked against every source run.
static bool emitFixedProof(raw_ostream &S, const O &Binding, bool Negative) {
  const auto &Streams = array(Binding, "effects");
  const auto &Old = obj(Streams[0]);
  const auto &Before = array(Old, "insts");
  bool ReturnedFreeze = Binding.getString("fixChoices") == "returned-freeze";
  bool Returned =
      ReturnedFreeze || Binding.getString("fixExtensions") == "return";
  bool SourceChoice =
      ReturnedFreeze || llvm::any_of(Before, [](const V &I) {
        return arr(I)[3] == "G_ANYEXT" || arr(I)[3] == "G_IMPLICIT_DEF";
      });
  bool Picks = Binding.getString("fixChoices") == "paired";
  bool Freeze = Binding.getString("fixChoices") == "freeze";
  bool Paired = Binding.get("cuts") || Freeze || Picks ||
                Binding.getString("fixExtensions") == "paired";
  if (SourceChoice && Negative && !Paired && !Returned)
    return false;
  emitObservations(S, Old);
  unsigned Kill = 0;
  for (unsigned Side : {0u, 1u}) {
    const auto &P = obj(Streams[Side]);
    const auto &Code = array(P, "insts");
    Kill = std::max<unsigned>(Kill, Code.size());
    bool HasSites = Paired || Side == unsigned(!SourceChoice);
    StringRef Name = Side ? "after" : "before";
    S << "def " << Name
      << (HasSites ? "Sites : List ChoiceInst" : " : List Inst") << " := [";
    unsigned I = 0;
    for (const auto &Item : Code) {
      const auto &MI = arr(Item);
      if (I++)
        S << ",\n";
      if (MI[3] == "G_IMPLICIT_DEF") {
        S << ".pick " << MI[1] << " " << MI[2];
      } else if (MI[3] == "G_FREEZE") {
        S << ".freeze " << MI[1] << " " << MI[2] << " "
          << arr(arr(MI[4])[0])[2];
      } else if (MI[3] == "G_ANYEXT") {
        const auto &Src = arr(arr(MI[4])[0]);
        S << ".anyext " << Src[1] << " " << MI[1] << " " << MI[2] << " "
          << Src[2];
      } else {
        if (HasSites)
          S << ".det ";
        emitInstruction(S, MI);
      }
    }
    S << "]\ndef " << Name << "P : ChoiceProgram := ⟨[⟨" << Name
      << (HasSites ? "Sites" : ".map ChoiceInst.det") << ", ";
    emitReturn(S, P);
  }
  if (Negative) {
    const auto *Wave = Binding.getObject("wave");
    S << "def entries : List (Nat × Nat) := [";
    unsigned Index = 0;
    for (const auto &Width : array(Binding, "widths")) {
      if (Index)
        S << ",";
      S << "(" << Width << "," << first + Index << ")";
      ++Index;
    }
    // An extension of a word read from a VGPR has arbitrary high bits on both
    // sides. The entry then has only defined registers.
    const auto &After = array(obj(Streams[1]), "insts");
    bool FreeHigh = false;
    if (Wave && Binding.getString("fixExtensions") == "paired") {
      std::set<unsigned> Extensions;
      for (const auto &I : After) {
        const auto &MI = arr(I);
        if (MI[3] == "G_ANYEXT")
          Extensions.insert(integer(MI[2]));
        if (MI[3] == "G_IMPLICIT_DEF" ||
            (MI[3] == "G_AMDGPU_READANYLANE" &&
             Extensions.count(integer(arr(arr(MI[4])[0])[2]))))
          FreeHigh = true;
      }
    }
    // The query keeps each choice of the source free. Only an input of a
    // virtual interface can be poison.
    bool Defined = Binding.getString("entryPolicy") == EntryPolicy;
    bool Poison = !Defined && !FreeHigh &&
                  (SourceChoice || Binding.get("freezeMasks") != nullptr);
    auto Premise = inputPremise(Binding, "⟨entries⟩", /*Entries=*/true);
    S << "]\nrun_cmd GMIR.Separate.solveChoice beforeP afterP entries "
      << (Poison ? "true" : "false") << (Defined ? Premise.Query : "") << "\n";
    std::string Claim = "¬beforeP.Refines afterP", Domain = "fun _ => True",
                Legal = "trivial";
    if (Defined) {
      Claim = "¬beforeP.RefinesOn afterP (" + Premise.Holds + ")";
      Domain = Premise.Holds;
      Legal = "legal";
      S << "theorem legal : " << Domain << " (entryRegs regs) :=\n  "
        << Premise.Evidence << "\n";
    }
    S << R"(def input := entryRegs regs
theorem returnsNormally : (match afterP.follow coins (Program.init input) with
    | .done _ => true | _ => false) = true := by decide +kernel
)";
    if (Wave) {
      // A local mismatch refutes a wave claim only when the same entry
      // selects an active lane and excludes every source choice.
      emitWaveClaim(S, *Wave, /*Choice=*/true, /*Negative=*/true);
      S << R"( by
  intro h
  have hr := AMDGPU.WaveRead.onSplat h (by decide) input (by decide +kernel)
  refine ChoiceProgram.not_refinesOn_of_returns (p:=beforeP) (q:=afterP)
    (A:=fun z => z = input) (z:=input) (coins:=coins) rfl ?_ ?_
  · intro ns
)";
      if (FreeHigh)
        emitSeparateReturns(S, "afterSites");
      else
        S << "    exact Bool.false_ne_true\n";
      S << R"(  · rintro z rfl
    exact hr
)";
    } else if (SourceChoice) {
      // The old side keeps its choices, so the goal can contain them.
      std::string After = Paired ? "afterSites" : "after";
      auto Bits = Binding.getInteger("resultBits");
      if (Bits) {
        // One run of the old side is not sufficient for a narrow result. Each
        // choice must give a difference in the bits that the caller reads.
        S << "theorem resultDiffers (ns : List Nat) : "
          << "ChoiceProgram.separateBelow " << *Bits
          << " (beforeP.next ns (Program.init input))\n"
          << "    (afterP.follow coins (Program.init input)) := by\n";
        emitSeparateReturns(S, After + ", ChoiceProgram.separateBelow, "
                                       "ChoiceProgram.differsBelow");
      }
      S << "theorem programVerified : " << Claim
        << " := by\n  apply ChoiceProgram.not_refinesOn_of_returns (A:="
        << Domain << ") (z:=input) (coins:=coins) " << Legal
        << "\n  intro ns\n";
      if (Bits) {
        S << "  exact (resultDiffers ns).returns\n";
      } else {
        S << "  try exact Bool.false_ne_true\n  all_goals\n";
        emitSeparateReturns(S, After);
      }
    } else {
      S << "theorem programVerified : " << Claim
        << " :=\n  ChoiceProgram.not_refinesOn_of_refutes (A:=" << Domain
        << ") (z:=input) (fuel:=1) (coins:=coins) " << Legal
        << " (by decide +kernel)\n";
    }
    S << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ((regs, coins),
  (beforeP.traceEnd [[]] input, afterP.traceEnd coins input))).compress)
)";
    return true;
  }
  if (Paired) {
    emitChoicePlan(S, Binding, Kill);
    return true;
  }
  if (!SourceChoice) {
    // An old poison result allows every target value. Keep the target
    // coins universally quantified and check every output in the frame.
    const auto &Widths = array(Binding, "widths");
    S << "def ins : List (Nat × Nat × Nat) := [";
    for (unsigned I = 0; I < Widths.size(); ++I) {
      if (I)
        S << ",";
      S << "(" << Widths[I] << "," << first + I << "," << first + I << ")";
    }
    S << "]\ndef post : Rel := {kill := 2^" << Kill << " - 1}\n"
      << R"(def outs := obs.map fun p => (p.1, p.2, p.2)
theorem verified : ChoiceValid (before.map ChoiceInst.det) afterSites ins outs := by
  apply ChoiceValid.of_coins
  intro so sn hin _ _ ns
  refine ⟨[], ?_⟩
  simp only [↓runWith_det, before, afterSites, List.map, runWith, ChoiceInst.run, Inst.exec, Expr.traps,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp (config := { maxSteps := 200000 }) (disch := decide) only [outs, obs, List.map,
    List.forall_mem_cons, List.not_mem_nil, and_true, ↓Regs.set_same, ↓Regs.set_other, Regs.env, Expr.eval, Pieces.eval]
  all_goals )";
    for (unsigned I : referencedInputs(object(Binding, "dag")))
      S << "cases h" << I << " : so " << Widths[I] << " " << first + I
        << " <;> ";
    S << R"(simp [*, ins, List.forall_mem_cons, refines_iff, eq_comm (a := Value.val _)] at hin
  all_goals simp (disch := decide +kernel) [*, shift, Refines.refl, FPBits.copySign, FPBits.signOp,
    Op.eval, strict, add, sub, extractBits, band, bor, compareVal, requireBit, resizeVal, choose, anyext,
    reverseVal, Count.eval,
    Flags.maskedDisjoint, BitVec.ofBool, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
)";
    auto Has = [&](std::initializer_list<StringRef> Ops) {
      return llvm::any_of(Before, [&](const V &MI) {
        return llvm::is_contained(Ops, *arr(MI)[3].getAsString());
      });
    };
    // Without another proof below, compare the low bits of the narrow values.
    bool Words = Has({"G_AND", "G_BITREVERSE", "G_BSWAP", "G_SMIN", "G_SMAX"});
    if (Words || Has({"G_UNMERGE_VALUES", "G_FCOPYSIGN"}))
      S << "  all_goals simp [Refines]\n";
    else
      S << "  all_goals try simp [Refines]\n  all_goals narrowWords\n";
    if (Has({"G_UNMERGE_VALUES"}))
      S << R"(  all_goals repeat' apply And.intro
  all_goals
    congr 1 <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi] <;> grind
)";
    if (Has({"G_FCOPYSIGN"}))
      emitSignBits(S);
    else if (Words)
      emitWordProof(S, object(Binding, "dag"), array(obj(Streams[1]), "insts"));
    S << R"(theorem programVerified : beforeP.Refines afterP :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide +kernel)
    (.cons (.mk (ChoicesSim.region (D':=post) verified (by decide +kernel)) (by decide +kernel)) (.nil 1))
)";
    return true;
  }
  if (Returned) {
    emitChoicePlan(S, Binding, Kill);
    return true;
  }
  emitSourceFixes(S, Binding);
  emitBodySimulation(S, Binding, Kill);
  S << R"(theorem programVerified : beforeP.Refines afterP :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide +kernel)
    (.cons (.mk (ChoicesSim.fixed (fs:=fixes) (by rfl) tailSim) (by decide +kernel)) (.nil 1))
)";
  return true;
}
static bool hasAnyExt(const O &Stream) {
  return llvm::any_of(array(Stream, "insts"),
                      [](const V &MI) { return arr(MI)[3] == "G_ANYEXT"; });
}
static bool hasPick(const O &Stream) {
  return llvm::any_of(array(Stream, "insts"), [](const V &MI) {
    return arr(MI)[3] == "G_IMPLICIT_DEF";
  });
}

// The entry registers that the observed values of one side depend on.
static void addLiveEntries(const O &Stream,
                           std::set<std::pair<unsigned, unsigned>> &Entries) {
  std::set<std::pair<unsigned, unsigned>> Live;
  if (const auto *Observed = Stream.getArray("observations"))
    for (const auto &Entry : *Observed)
      Live.emplace(integer(arr(Entry)[0]), integer(arr(Entry)[1]));
  else
    Live.emplace(num(Stream, "width"), num(Stream, "location"));
  for (const auto &Item : llvm::reverse(array(Stream, "insts"))) {
    const auto &MI = arr(Item);
    if (!Live.erase({integer(MI[1]), integer(MI[2])}))
      continue;
    for (const auto &Arg : arr(MI[4]))
      if (const auto *Read = Arg.getAsArray();
          Read && Read->size() == 3 && (*Read)[0] == "read")
        Live.emplace(integer((*Read)[1]), integer((*Read)[2]));
  }
  for (auto Entry : Live)
    if (Entry.second >= first && Entry.second < first + 512)
      Entries.insert(Entry);
}

// A repeated load reads the same bytes, but extending loads can choose
// different high bits. Match source extensions to target choices and check that
// the resulting execution accounts for every observation.
static void emitRepeatedReadProof(raw_ostream &S, const O &Binding,
                                  unsigned Kill, bool Split) {
  const auto &Streams = array(Binding, "effects");
  const auto &Old = obj(Streams[0]), &New = obj(Streams[1]);
  if (Old.get("store")) {
    // Retain the first read only if the store preserves its bytes.
    S << R"(def loaded := ({} : MemRel).loaded beforeRead
theorem front : MemorySim {} {} [.access beforeRead, .access beforeStore]
    [.access afterRead, .access afterStore] {} loaded :=
  (MemorySim.load (eo:=beforeRead) (en:=afterRead) (D':={}) (J':=loaded) (by decide +kernel)).append
    (MemorySim.store (eo:=beforeStore) (en:=afterStore) (J':=loaded) (by decide +kernel))
)";
  } else {
    S << R"(def loaded := ({} : MemRel).loaded beforeRead
theorem front : MemorySim {} {} [.access beforeRead] [.access afterRead] {} loaded :=
  MemorySim.load (by decide +kernel)
)";
  }
  S << R"(def shared : Rel := {kill := 2^extraRead.reg, pairs := [(extraRead.w, )"
    << (Split ? "beforeRead.reg, extraRead.reg"
              : "extraRead.reg, afterRead.reg")
    << ")]}\ntheorem duplicate : MemorySim {} loaded ";
  if (Split)
    S << R"([] [.access extraRead] shared {} :=
  MemorySim.newLoad (g:=beforeRead) (v:=beforeRead.reg) (by decide +kernel)
)";
  else
    S << R"([.access extraRead] [] shared {} :=
  MemorySim.oldLoad [(beforeRead.reg, afterRead.reg)] (by decide +kernel)
)";
  S << "def post : Rel := {kill := shared.kill ||| (2^" << Kill << " - 1)}\n"
    << "def outs := obs.map fun p => (p.1, p.2, p.2)\n"
    << "def ins := (beforeRead.w, beforeRead.reg, afterRead.reg) :: "
       "shared.pairs";
  std::set<std::pair<unsigned, unsigned>> Entries;
  addLiveEntries(Old, Entries);
  addLiveEntries(New, Entries);
  for (auto [Width, Loc] : Entries)
    S << " ++ [(" << Width << ", " << Loc << ", " << Loc << ")]";
  S << "\n"
    << "theorem verified : ChoiceValid "
    << (hasAnyExt(Old) ? "beforeSites" : "(before.map ChoiceInst.det)")
    << (hasAnyExt(New) ? " afterSites" : " (after.map ChoiceInst.det)")
    << " ins outs := by\n  apply ChoiceValid.of_coins\n  intro so sn h _ _ "
       "ns\n  refine ⟨[";
  // Match the last extensions in order. Splitting the uses of an extending
  // load can leave its original extension unused before the fresh choices.
  SmallVector<unsigned> Coins;
  for (auto [Index, MI] : enumerate(array(New, "insts")))
    if (arr(MI)[3] == "G_ANYEXT")
      Coins.push_back(Index);
  unsigned Remaining = llvm::count_if(array(Old, "insts"), [](const V &MI) {
    return arr(MI)[3] == "G_ANYEXT";
  });
  for (auto [I, MI] : enumerate(array(Old, "insts"))) {
    if (I)
      S << ",";
    if (arr(MI)[3] == "G_ANYEXT" && !Coins.empty()) {
      unsigned Index =
          Coins[Coins.size() - std::min<size_t>(Remaining, Coins.size())];
      S << "ns[" << Index << "]?.getD 0";
      --Remaining;
    } else {
      S << "0";
    }
  }
  S << "], ?_⟩\n  simp only [" << (hasAnyExt(Old) ? "beforeSites" : "before")
    << ", " << (hasAnyExt(New) ? "afterSites" : "after")
    << R"(, List.map, runWith, ChoiceInst.run, Inst.exec,
    Expr.traps, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp [ins, shared, beforeRead, afterRead, extraRead, List.forall_mem_cons, refines_iff] at h
  simp [outs, obs, Regs.set, Regs.env, Expr.eval, Op.eval]
)";
  if (!Entries.empty()) {
    // The old loads come first. Two of them agree with the one new load.
    std::vector<std::pair<unsigned, unsigned>> Values;
    for (const auto &Item : array(Old, "loads"))
      Values.emplace_back(integer(arr(Item)[3]), integer(arr(Item)[2]));
    llvm::append_range(Values, Entries);
    S << "  ";
    for (unsigned I = 0; I < Values.size(); ++I)
      S << "cases h" << I << " : so " << Values[I].first << " "
        << Values[I].second << " <;>\n    ";
    S << R"(simp_all [refines_iff, eq_comm (a := Value.val _)] <;>
    simp_all [refines_iff, add, sub, band, bor, bxor, strict, shift, anyext, resizeVal])"
      << (Split ? ""
                : " <;>\n    (have same := h.1.symm.trans h.2.1; simp_all)")
      << "\n";
  } else if (Split) {
    const auto &Read = arr(array(Old, "loads")[0]);
    S << "  cases hs : so " << Read[3] << " " << Read[2] << R"( with
  | poison => simp [refines_iff, anyext, sub, strict, resizeVal]
  | val x =>
    simp [hs] at h
    try rw [← h.1]
    try rw [← h.2]
    simp [refines_iff, anyext, sub, strict, resizeVal]
)";
  } else {
    S << R"(  rcases h with ⟨h1|h1,h2|h2⟩ <;> simp_all [refines_iff] <;>
    simp_all [refines_iff, anyext, sub, strict, resizeVal]
)";
    if (Coins.size() > 1) {
      const auto &Read = arr(array(New, "loads")[0]);
      S << "  all_goals cases sn " << Read[3] << " " << Read[2]
        << " <;> simp <;> bv_decide\n";
    }
  }
  S << R"(theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk ((front.append duplicate).append (MemorySim.pure (J':={})
      (ChoicesSim.region (D':=post) verified (by decide +kernel)) (by decide +kernel)))
      (by decide +kernel)) (.nil 1))
)";
}

// Avoid enumerating arbitrary high bits only when the kernel proves that
// fixing them preserves every possible source result.
static void emitFixedReadSource(raw_ostream &S, const O &Old) {
  const auto &Read = arr(array(Old, "loads")[0]);
  S << R"(def fixes := beforeSites.map fun i => match i with
  | .anyext .. => Fix.extend false
  | _ => Fix.keep
def fixed := (fixAll beforeSites fixes).get (by decide +kernel)
def mid : MemoryProgram := ⟨[⟨.access beforeRead :: (fixed.map ChoiceInst.det).map MemoryInst.pure, .ret ")"
    << str(Old, "terminal") << R"(" obs⟩], by decide +kernel, by decide +kernel⟩
def ins := [(beforeRead.w, beforeRead.reg, beforeRead.reg)]
def outs := obs.map fun p => (p.1, p.2, p.2)
def post : Rel := {kill := 2^)"
    << array(Old, "insts").size() << R"( - 1}
theorem verified : ChoiceValid (fixed.map ChoiceInst.det) beforeSites ins outs := by
  apply ChoiceValid.of_coins
  intro so sn h _ _ ns
  refine ⟨[], ?_⟩
  simp only [fixed, fixes, ChoiceInst.fix, fixAll, beforeSites, List.map, runWith, ChoiceInst.run, Inst.exec,
    Expr.traps, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp [ins, beforeRead, List.forall_mem_cons, refines_iff] at h
  simp [outs, obs, Regs.set, Regs.env, Expr.eval, Op.eval]
  rcases h with h|h <;> rw [h] <;> cases sn )"
    << Read[3] << " " << Read[2] << R"( <;>
    simp [refines_iff, anyext, sub, strict, resizeVal]
theorem allows : mid.Refines contract beforeP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk ((MemorySim.load (eo:=beforeRead) (en:=beforeRead) (D':={}) (J':={}) (by decide +kernel)).append
      (MemorySim.pure (J':={}) (ChoicesSim.region (D':=post) verified (by decide +kernel))
        (by decide +kernel))) (by decide +kernel)) (.nil 1))
)";
}

// Define the witness by a query over the complete programs. `Normal` excludes
// undefined behavior of the new side.
static void emitMemoryQuery(raw_ostream &S, const O &Binding, StringRef Source,
                            bool Normal) {
  const auto *X = Binding.getObject("workitemX");
  bool Joins = joinsAccesses(Binding);
  std::string Short;
  raw_string_ostream Sizes(Short);
  if (Joins) {
    S << "def origins : List (Nat × Nat) := [";
    for (auto [I, Row] :
         llvm::enumerate(arr(array(Binding, "objectAccesses")[0])))
      S << (I ? ", " : "") << "(" << arr(Row)[0] << ", " << arr(Row)[1] << ")";
    S << "]\n";
    // The index width of a group, if a row has it.
    std::map<int64_t, int64_t> Widths;
    for (const auto &Row : arr(array(Binding, "objectAccesses")[0]))
      if (arr(Row).size() == 3)
        Widths.emplace(integer(arr(Row)[1]), integer(arr(Row)[2]));
    for (auto [I, Item] : llvm::enumerate(Widths))
      Sizes << (I ? ", (" : "(") << Item.first << ", " << Item.second << ")";
  }
  S << "run_cmd GMIR.Separate.solveMemory contract " << Source << " afterP [";
  for (auto [I, W] : llvm::enumerate(array(Binding, "widths"))) {
    S << (I ? "," : "") << "⟨" << W << "," << first + I << ",";
    // The launch limits the packed work-item field.
    if (X && I == num(*X, "input"))
      S << "some " << num(*X, "max");
    else
      S << "none";
    S << "⟩";
  }
  const auto *Object = Binding.getObject("object");
  if (Object)
    for (unsigned Bound : {ObjectBase, ObjectBase + 1})
      S << ",⟨" << num(*Object, "width") << "," << Bound << ",none⟩";
  bool Blocks = !Normal && readsBlocks(Binding);
  S << "] " << (Normal ? "true" : "false") << (Blocks ? " true" : "");
  if (Binding.getString("entryPolicy") == EntryPolicy)
    S << inputPremise(Binding, "entryContract", /*Entries=*/true).Query;
  if (Object)
    S << " (object := some ⟨object, afterKept, "
      << (readsBlocks(Binding) ? "true" : "false") << ", " << ObjectLimit
      << "⟩)";
  if (Joins)
    S << " (origins := origins)";
  if (!Short.empty())
    S << " (widths := [" << Short << "])";
  S << "\n";
  if (Joins)
    S << "theorem spansPermitted : MemoryProgram.grantsSpans contract origins "
         "beforeP afterP witness"
      << (Short.empty() ? "" : " [" + Short + "]")
      << " = true := by decide +kernel\n";
  if (Blocks)
    S << "theorem blocksReadable : MemoryProgram.grantsBlocks contract beforeP "
         "afterP witness = true := by decide +kernel\n";
}

void emitContract(raw_ostream &S, const A &Hidden) {
  S << "def contract : MemoryContract := {frames := []";
  for (auto [I, Space] : llvm::enumerate(Hidden))
    S << (I ? "," : ", hidden := [") << Space;
  S << (Hidden.empty() ? "}\n" : "]}\n");
}

static void emitTargetEnding(raw_ostream &S) {
  S << R"(theorem targetEnding : MemoryProgram.traps contract afterP witness = targetTraps := by decide +kernel
#eval IO.println ("ENDS " ++ (Lean.toJson ("returns",
  if MemoryProgram.traps contract afterP witness then "undefined" else "returns")).compress)
)";
}

// The kernel checks that the witness satisfies the entry contract.
static void emitMemoryRefutation(raw_ostream &S, const O &Binding,
                                 bool Through) {
  if (Binding.getString("entryPolicy") != EntryPolicy) {
    S << R"(theorem programVerified : ¬beforeP.Refines contract afterP :=
  )" << (Through ? "MemoryProgram.not_refines_through allows (" : "")
      << "MemoryProgram.not_refines_of_refutes (w:=witness) (by decide +kernel)"
      << (Through ? ")\n" : "\n");
    return;
  }
  emitEntryContract(S, array(Binding, "widths"));
  auto Premise = inputPremise(Binding, "entryContract", /*Entries=*/true);
  // The statement has the conditions of the object, and the kernel checks them.
  if (Binding.get("object")) {
    StringRef Blocks = readsBlocks(Binding) ? "true" : "false";
    S << "theorem programVerified : (¬beforeP.RefinesOn contract afterP fun z "
         "=> ("
      << Premise.Holds << ") z ∧ object.Legal z) ∧\n"
      << "    MemoryProgram.objectState contract object afterKept " << Blocks
      << " beforeP afterP witness = true :=\n"
      << "  MemoryProgram.refuted_in_object (A := " << Premise.Holds
      << ") object afterKept " << Blocks << "\n    (" << Premise.Evidence
      << ") (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
      << R"(#eval IO.println ("OBJECT " ++ (Lean.toJson ([object.lo, object.hi].map fun r =>
  match GMIR.entryRegs witness.regs object.w r with
  | .val v => toString v.toNat
  | .poison => "poison")).compress)
)";
    return;
  }
  S << "theorem programVerified : ¬beforeP.RefinesOn contract afterP ("
    << Premise.Holds << ") :=\n  "
    << (Through ? "MemoryProgram.not_refinesOn_through allows (" : "")
    << "MemoryProgram.not_refinesOn_of_refutes (w:=witness) ("
    << Premise.Evidence << ") (by decide +kernel)" << (Through ? ")\n" : "\n");
}

static void emitObserved(raw_ostream &S) {
  S << R"(def observed (p : MemoryProgram) : List (Option Nat) :=
  match p.follow witness.coins (MemoryProgram.init (witness.entry contract)) with
  | .done o => o.seen.values.map fun v => match v.value with
    | .val bits => some bits.toNat
    | .poison => none
  | _ => []
)";
}

static void emitFinalBytes(raw_ostream &S) {
  S << R"(def byteAt (p : MemoryProgram) (k : Nat × Nat) : Option Nat :=
  match p.follow witness.coins (MemoryProgram.init (witness.entry contract)) with
  | .done o => match o.mem.bytes k.1 k.2 with
    | .val b => some b.toNat
    | .poison => none
  | _ => none
def finalBytes := witness.probes.map fun k => (k, byteAt beforeP k, byteAt afterP k)
)";
}

// The check introduced by a padded load shares its instruction origin.
// Use the sign bit or a padding bit as a candidate, never as a premise.
static unsigned paddedWidth(const O &P) {
  auto *Loads = P.getArray("loads");
  if (!Loads || Loads->size() != 1)
    return 0;
  for (auto &MI : array(P, "insts")) {
    auto &Inst = arr(MI);
    unsigned Bits;
    StringRef Op = *Inst[3].getAsString();
    if (Inst[0] == arr((*Loads)[0])[0] && Op.consume_front("G_ASSERT_ZEXT:") &&
        !Op.getAsInteger(10, Bits))
      return Bits;
  }
  return 0;
}

static void emitExtensions(raw_ostream &S, StringRef Name, ArrayRef<V> Code,
                           bool Sites) {
  S << "def " << Name << (Sites ? "Sites : List ChoiceInst" : " : List Inst")
    << " := [";
  unsigned I = 0;
  for (const auto &MI : Code) {
    if (I++)
      S << ",\n";
    const auto &Inst = arr(MI);
    if (Inst[3] == "G_ANYEXT") {
      const auto &Src = arr(arr(Inst[4])[0]);
      S << ".anyext " << Src[1] << " " << Inst[1] << " " << Inst[2] << " "
        << Src[2];
    } else {
      if (Sites)
        S << ".det ";
      emitInstruction(S, Inst);
    }
  }
  S << "]\n";
}

// The last operation before the returned copy is a G_ANYEXT, or a G_ZEXT of a
// G_ANYEXT. Return the number of the G_ANYEXT in the program.
static unsigned returnedOpenBits(const O &Side) {
  const auto &Code = array(Side, "insts");
  if (Side.get("observations") || Code.size() < 2)
    return 0;
  const auto &Copy = arr(Code.back()), &Last = arr(Code[Code.size() - 2]);
  if (Copy[3] != "COPY" || integer(Copy[2]) != num(Side, "location") ||
      arr(arr(Copy[4])[0])[2] != Last[2])
    return 0;
  auto Extends = [](const V &I) { return arr(I)[3] == "G_ANYEXT"; };
  bool Returned = Last[3] == "G_ANYEXT" ||
                  (Last[3] == "G_ZEXT" && llvm::any_of(Code, [&](const V &I) {
                     return Extends(I) && arr(I)[2] == arr(arr(Last[4])[0])[2];
                   }));
  return Returned ? llvm::count_if(Code, Extends) : 0;
}

// Common reads share a prefix. Keep distinct accesses in their respective
// programs so the kernel checks both permissions and returned values.
static bool emitReadProof(raw_ostream &S, const O &Binding, bool Negative) {
  const auto &Streams = array(Binding, "effects");
  const auto &Old = obj(Streams[0]);
  const auto &Widths = array(Binding, "widths");
  bool Volatile = str(object(Binding, "memory"), "model") == "volatile-read";
  bool SourceChoice = hasAnyExt(Old);
  bool TargetChoice = hasAnyExt(obj(Streams[1]));
  bool Choices = SourceChoice || TargetChoice;
  bool Separate = Binding.get("separateReads");
  bool Mixed = Old.get("store");
  bool Added = !Old.get("loads");
  bool Removed = !obj(Streams[1]).get("loads");
  bool Split =
      Separate && !Removed && array(obj(Streams[1]), "loads").size() == 2;
  bool Repeated =
      Split || (Separate && !Added && array(Old, "loads").size() == 2);
  unsigned OldBits = paddedWidth(Old), NewBits = paddedWidth(obj(Streams[1]));
  bool FixedSource = Negative && SourceChoice && !Separate && NewBits;
  bool Through = (Split && Negative && SourceChoice) || FixedSource;
  if (Added && !Negative)
    return false;
  // MemoryProgram.refutes enumerates every source execution. Bound the
  // search to eight free bits across the whole instruction stream.
  if (Negative && SourceChoice && !Through) {
    if (Volatile)
      return false;
    unsigned Bits = 0;
    for (const auto &MI : array(Old, "insts")) {
      const auto &Inst = arr(MI);
      if (Inst[3] == "G_ANYEXT")
        Bits += integer(Inst[1]) - integer(arr(arr(Inst[4])[0])[1]);
      if (Bits > 8)
        return false;
    }
  }
  if (Separate && !Negative && !Mixed && !Removed && !Added) {
    const auto &From = arr(array(Old, "loads")[0]);
    const auto &To = arr(array(obj(Streams[1]), "loads")[0]);
    unsigned Align, NewAlign;
    if (From[5].getAsString()->getAsInteger(10, Align) ||
        To[5].getAsString()->getAsInteger(10, NewAlign))
      return false;
    // A stronger alignment or a wider access can fault on the new side only.
    if (NewAlign > Align || integer(To[3]) > integer(From[3]))
      return false;
  }
  emitObservations(S, Old);
  if (!Volatile) {
    emitContract(S, Negative ? hiddenSpaces(Binding) : A{});
    if (!Separate)
      emitReads(S, Old);
  }
  unsigned Kill = 0;
  for (unsigned K : {0u, 1u}) {
    const auto &P = obj(Streams[K]);
    const auto *Name = K ? "after" : "before";
    bool Sites = K ? TargetChoice : SourceChoice;
    const auto &CodeInsts = array(P, "insts");
    emitExtensions(S, Name, CodeInsts, Sites);
    Kill = std::max<unsigned>(Kill, CodeInsts.size());
    if (Sites && !K && !TargetChoice && !Negative && !Repeated)
      S << "def fixes := beforeSites.map fun i => match i with\n"
        << "  | .anyext .. => Fix.extend "
        << (Binding.get("loadFix") ? "true" : "false") << R"(
  | _ => Fix.keep
def before := (fixAll beforeSites fixes).get (by decide +kernel)
)";
    std::string Code =
        std::string(Name) + (Sites ? "Sites" : ".map ChoiceInst.det");
    if (Volatile) {
      const auto &Read = arr(array(P, "loads")[0]);
      S << "def " << Name << "Read : VolatileRead := ⟨" << Read[1] << ","
        << *Read[5].getAsString() << "," << Read[3] << "," << Read[4] << ","
        << Read[2] << "⟩\ndef " << Name
        << "P : " << (Choices ? "ChoiceProgram" : "Program") << " := ⟨[⟨"
        << (Choices ? Code : Name) << ", .ret \"" << str(P, "terminal")
        << "\" obs⟩], by decide +kernel⟩\n";
      continue;
    }
    const auto *Store = P.getArray("store");
    if (Store) {
      const auto &Write = *Store;
      S << "def " << Name
        << "Store : MemoryEffect := {kind := .store, place := .space "
        << Write[6] << ", aw := " << Write[7] << ", addr := " << Write[1]
        << ", size := " << integer(Write[3]) / 8
        << ", align := " << *Write[5].getAsString() << ", w := " << Write[3]
        << ", reg := " << Write[2] << ", origin := " << Write[0] << "}\n";
    }
    if (Separate && P.get("loads")) {
      const auto &Read = arr(array(P, "loads")[0]);
      S << "def " << Name << "Read : MemoryEffect := ";
      emitLoadEffect(S, Read, Read[1]);
      if (array(P, "loads").size() == 2) {
        const auto &Extra = arr(array(P, "loads")[1]);
        S << "\ndef extraRead : MemoryEffect := ";
        emitLoadEffect(S, Extra, Extra[1]);
      }
      S << "\n";
    }
    S << "def " << Name << "P : MemoryProgram := ⟨[⟨";
    if (!Separate)
      S << "reads ++ ";
    else if (P.get("loads")) {
      unsigned Count = array(P, "loads").size();
      for (unsigned J = 0; J <= Count; ++J) {
        if (Store && integer((*Store)[4]) == J)
          S << ".access " << Name << "Store :: ";
        if (J < Count)
          S << ".access " << (J ? "extra" : Name) << "Read :: ";
      }
    }
    S << "(";
    S << Code << ").map MemoryInst.pure, .ret \"" << str(P, "terminal")
      << "\" obs⟩], by decide +kernel, by decide +kernel⟩\n";
  }
  if (Mixed && !Negative) {
    const auto &New = obj(Streams[1]);
    // Only match a store after the first read. Other orderings still
    // participate in refutation with their original access order.
    if (array(Old, "store")[4] != 1 || array(New, "store")[4] != 1 ||
        (!Repeated && !Binding.get("dag")))
      return false;
    if (!Repeated) {
      emitBodySimulation(S, Binding, Kill);
      S << R"(theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk ((MemorySim.load (eo:=beforeRead) (en:=afterRead) (D':={}) (J':={}) (by decide +kernel)).append
      ((MemorySim.store (eo:=beforeStore) (en:=afterStore) (J':={}) (by decide +kernel)).append
       (MemorySim.pure (J':={}) (.det tailSim) (by decide +kernel)))) (by decide +kernel)) (.nil 1))
)";
      return true;
    }
  }
  if (Repeated && !Negative) {
    emitRepeatedReadProof(S, Binding, Kill, Split);
    return true;
  }
  if (FixedSource) {
    // Discarding the source's free high bits is valid only if the
    // continuation is independent of them for every possible choice.
    S << R"(def fixes := beforeSites.map fun i => match i with
  | .anyext .. => Fix.extend false
  | _ => Fix.keep
def fixed := (fixAll beforeSites fixes).get (by decide +kernel)
def mid : MemoryProgram := ⟨[⟨reads ++ (fixed.map ChoiceInst.det).map MemoryInst.pure, .ret ")"
      << str(Old, "terminal")
      << R"(" obs⟩], by decide +kernel, by decide +kernel⟩
def outs := obs.map fun p => (p.1, p.2, p.2)
def post : Rel := {kill := 2^)"
      << Kill << R"( - 1}
theorem allows : mid.Refines contract beforeP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk ((MemorySim.sameReads (xs:=reads) (by decide +kernel)).append
      (MemorySim.pure (J':={}) (ChoicesSim.readResults (D':=post) outs (by decide +kernel))
        (by decide +kernel))) (by decide +kernel)) (.nil 1))
)";
  } else if (Through) {
    emitFixedReadSource(S, Old);
  }
  if (Removed && !Negative) {
    emitBodySimulation(S, Binding, Kill);
    S << R"(def hidden := 2^beforeRead.reg
theorem front : MemorySim {} {} [.access beforeRead] [] {kill := hidden} {} :=
  MemorySim.oldLoad [] (by decide +kernel)
theorem bodySim : ChoicesSim {kill := hidden} )"
      << (SourceChoice ? "beforeSites" : "(before.map ChoiceInst.det)")
      << " (after.map ChoiceInst.det) {kill := post.kill ||| hidden} :=\n  "
      << (SourceChoice ? "ChoicesSim.fixed (fs:=fixes) (by rfl)"
                       : "ChoicesSim.det")
      << R"( (InstsSim.hideInputs tailSim (by decide +kernel))
theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk (front.append (MemorySim.pure (J':={}) bodySim (by decide +kernel)))
      (by decide +kernel)) (.nil 1))
)";
    return true;
  }
  if (Separate && !Negative) {
    S << R"(def frame : Rel := {kill := killSet (beforeRead.reg :: (before ++ after).map Inst.dst)}
def loaded := ({} : MemRel).loaded beforeRead
def mid := MemRel.afterAll (before.map ChoiceInst.det) loaded
def outs := obs.map fun p => (p.1, p.2, p.2)
def post : Rel := {frame with pairs := outs}
theorem front : MemorySim {} {} [.access beforeRead] [] frame loaded :=
  MemorySim.oldLoad [] (by decide +kernel)
theorem bodySim : MemorySim frame loaded (before.map ChoiceInst.det |>.map MemoryInst.pure) [] frame mid :=
  MemorySim.pure (B:=[]) (.det (B:=[]) (InstsSim.oldBody (A:=before) (by decide +kernel))) (by decide +kernel)
theorem verified : MemorySim frame mid [] (.access afterRead :: (after.map ChoiceInst.det).map MemoryInst.pure) post {} :=
  MemorySim.narrow (g:=beforeRead) (v:=beforeRead.reg) (B:=after.map ChoiceInst.det) outs (by decide +kernel)
theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk ((front.append bodySim).append verified) (by decide +kernel)) (.nil 1))
)";
    return true;
  }
  if (Volatile && Negative) {
    // The request is legal at each nonzero multiple of its alignment. The
    // query gives the other live-ins, the reply of each lane and the choices of
    // the new side. Its programs first set the address to the alignment.
    for (unsigned K : {0u, 1u}) {
      const auto *Name = K ? "after" : "before";
      const auto &Read = arr(array(obj(Streams[K]), "loads")[0]);
      bool Sites = K ? TargetChoice : SourceChoice;
      S << "def " << Name
        << "Query : " << (Choices ? "ChoiceProgram" : "Program") << " := ⟨[⟨"
        << (Choices ? ".det " : "") << "⟨64," << Read[1] << ",.lit "
        << *Read[5].getAsString() << "⟩ :: " << Name
        << (Sites     ? "Sites"
            : Choices ? ".map ChoiceInst.det"
                      : "")
        << ", .ret \"" << str(obj(Streams[K]), "terminal")
        << "\" obs⟩], by decide +kernel⟩\n";
    }
    // The request shows the address. Print each other live-in after the reply.
    StringRef Live = array(Binding, "widths").size() > 1 ? ", live" : "";
    emitEntryContract(S, array(Binding, "widths"));
    S << R"(def input := entryRegs [(64, beforeRead.addr, beforeRead.align)]
def replies := (List.range beforeRead.lanes).map fun k => (beforeRead.width, beforeRead.dst + k)
def others := entryContract.defined.erase (64, beforeRead.addr)
def asked := others ++ replies
run_cmd GMIR.Separate.)"
      << (TargetChoice ? "solveChoice" : "solveProgram")
      << " beforeQuery afterQuery asked false" << (TargetChoice ? "" : " none")
      << "\ndef found : List ((Nat × Nat) × Nat) := "
      << (TargetChoice ? "regs.map fun x => ((x.1, x.2.1), x.2.2)\n"
                         "def picks := coins.map (·.drop 1)"
                       : "asked.zip inputs")
      << R"(
def value (e : Nat × Nat) : Nat := (found.lookup e).getD 0
def entry : Regs := others.foldl (fun s e => s.set e.1 e.2 (.val (BitVec.ofNat _ (value e)))) input
def live := others.map fun e => (e.1, e.2, match entry e.1 e.2 with
  | .val bits => some bits.toNat
  | .poison => none)
theorem legal : GMIR.EntryContract.Holds entryContract entry :=
  GMIR.EntryContract.of_values (by decide +kernel)
def reply := replies.map value
def response (k : Nat) : Value beforeRead.width :=
  .val (BitVec.ofNat _ (reply[k]?.getD 0))
def resumed := beforeRead.resume entry response
)";
    if (TargetChoice) {
      S << R"(theorem returnsNormally : (match afterP.follow picks (Program.init resumed) with
    | .done _ => true | _ => false) = true := by decide +kernel
theorem programVerified : ¬beforeRead.RefinesWithOn afterRead (GMIR.EntryContract.Holds entryContract) (beforeP.RefinesOn afterP) := by
  intro h
  exact ChoiceProgram.not_refinesOn_of_refutes (p:=beforeP) (q:=afterP) (z:=resumed)
    (A:=fun s => s = resumed) (fuel:=1) (coins:=picks) rfl (by decide +kernel)
    ((h.2 entry legal).2 response (by decide +kernel))
def observed (p : ChoiceProgram) (cs : List (List Nat)) : List (Option Nat) :=
  match p.follow cs (Program.init resumed) with
  | .done o => o.values.map fun v => match v.value with
    | .val bits => some bits.toNat
    | .poison => none
  | _ => []
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ((beforeRead.request entry, reply, picks)"
        << Live << R"(),
  (observed beforeP [[]], observed afterP picks))).compress)
)";
      return true;
    }
    S << R"(def ending := Ending.stop 1
theorem returnsNormally : beforeP.endsAs resumed ending .returns = true ∧
    afterP.endsAs resumed ending .returns = true := by decide +kernel
theorem programVerified : ¬beforeRead.RefinesWithOn afterRead (GMIR.EntryContract.Holds entryContract) (beforeP.RefinesOn afterP) := by
  intro h
  exact Program.not_refinesOn_of_refutes (old:=beforeP) (new:=afterP)
    (A:=fun s => s = resumed) (z:=resumed) (eo:=ending) (en:=ending)
    rfl (by decide +kernel) ((h.2 entry legal).2 response (by decide +kernel))
def observed (p : Program) : List (Option Nat) :=
  match p.fate resumed ending with
  | some (.returns o) => o.values.map fun v => match v.value with
    | .val bits => some bits.toNat
    | .poison => none
  | _ => []
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ((beforeRead.request entry, reply)"
      << Live << R"(),
  (observed beforeP, observed afterP))).compress)
)";
    return true;
  }
  if (Negative) {
    // Solve for the registers, the permissions and the bytes of the entry with
    // the choices of the new side. A shared read cannot fault on one side only.
    bool Ends = Separate || !hiddenSpaces(Binding).empty();
    emitMemoryQuery(S, Binding, Through ? "mid" : "beforeP", !Ends);
    if (Ends)
      emitTargetEnding(S);
    else
      S << R"(theorem returnsNormally : MemoryProgram.traps contract afterP witness = false := by decide +kernel
)";
    emitMemoryRefutation(S, Binding, Through);
    emitObserved(S);
    if (Mixed)
      emitFinalBytes(S);
    S << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ((witness.regs, witness.rows, witness.cells)"
      << (Mixed          ? ", finalBytes"
          : TargetChoice ? ", witness.coins"
                         : "")
      << R"(),
  (observed beforeP, observed afterP))).compress)
)";
    return true;
  }
  const auto &Before = array(Old, "insts");
  const auto &After = array(obj(Streams[1]), "insts");
  bool Same = llvm::equal(Before, After, [](const V &A, const V &B) {
    return ArrayRef<V>(arr(A)).drop_front() == ArrayRef<V>(arr(B)).drop_front();
  });
  unsigned Open = Same || !TargetChoice || Volatile ? 0 : returnedOpenBits(Old);
  if (Open) {
    // The old side selects the high bits of the new result. `readResults`
    // compares determined bits only, so it has no value for these bits. The
    // kernel selects the bits of one returned extension. Each other extension
    // takes them from an arbitrary register (GMIR/MemoryOpened.lean).
    bool Returned =
        Open == 1 && arr(Before[Before.size() - 2])[3] == "G_ANYEXT";
    S << "def entries : List (Nat × Nat) := [";
    for (auto [I, W] : llvm::enumerate(array(Binding, "widths")))
      S << (I ? "," : "") << "(" << W << "," << first + I << ")";
    S << "]\n";
    if (Returned)
      S << R"(theorem verified : dividedOK entries obs (reads ++ beforeSites.map MemoryInst.pure)
    (reads ++ afterSites.map MemoryInst.pure) = true := by decide +kernel
theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_divided entries verified
)";
    else
      S << "def opened : List MemoryInst := openedExt " << OpenBase
        << R"( (reads ++ beforeSites.map MemoryInst.pure)
def openedP : MemoryProgram := ⟨[⟨opened, .ret ")"
        << str(Old, "terminal")
        << R"(" obs⟩], by decide +kernel, by decide +kernel⟩
theorem verified : dividedOK entries obs opened (reads ++ afterSites.map MemoryInst.pure) = true := by decide +kernel
theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_opened )"
        << OpenBase
        << R"( (hb:=openedP.closed) (kb:=openedP.supported) (by decide +kernel)
    (MemoryProgram.refines_of_divided (A:=opened) entries verified)
)";
    return true;
  }
  if (SourceChoice && TargetChoice && Same) {
    S << R"(theorem verified : ChoicesSim {} beforeSites afterSites {} :=
  ChoicesSim.sameCode (xs:=beforeSites) (by decide +kernel)
)";
  } else if (TargetChoice) {
    // Check the original streams for every target choice.
    S << "def post : Rel := {kill := 2^" << Kill << " - 1}\n"
      << "def outs := obs.map fun p => (p.1, p.2, p.2)\n"
      << "theorem verified : ChoicesSim {} "
      << (SourceChoice ? "beforeSites" : "(before.map ChoiceInst.det)")
      << " afterSites post := ";
    if (OldBits && !SourceChoice)
      S << "ChoicesSim.guardedReads (by decide +kernel) <| ";
    S << "ChoicesSim.readResults outs (by decide +kernel)\n";
  } else {
    emitBodySimulation(S, Binding, Kill);
    if (SourceChoice)
      S << R"(theorem bodySim : ChoicesSim {} beforeSites (after.map ChoiceInst.det) post :=
  ChoicesSim.fixed (fs:=fixes) (by rfl) tailSim
)";
  }
  const char *Simulation = TargetChoice   ? "verified"
                           : SourceChoice ? "bodySim"
                                          : "(.det tailSim)";
  if (Volatile && Choices) {
    S << R"(theorem programVerified : beforeRead.RefinesWith afterRead (beforeP.RefinesOn afterP) :=
  VolatileRead.sameChoices (ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide +kernel)
    (.cons (.mk )"
      << Simulation << R"( (by decide +kernel)) (.nil 1)))
)";
    return true;
  }
  if (Volatile) {
    S << R"(theorem programVerified : beforeRead.Refines afterRead beforeP afterP :=
  VolatileRead.same (Program.refines_of_blocks (fun _ => {}) (by decide +kernel)
    (.cons (.mk tailSim (by decide +kernel)) (.nil 1)))
)";
    return true;
  }
  S << R"(theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk ((MemorySim.sameReads (xs:=reads) (by decide +kernel)).append
      (MemorySim.pure (J':={}) )"
    << Simulation << R"( (by decide +kernel))) (by decide +kernel)) (.nil 1))
)";
  return true;
}
// If `Address` is set, each lane has its own address temporary from there.
static void emitWrite(raw_ostream &S, StringRef Name, const A &Store,
                      std::optional<unsigned> Address = std::nullopt) {
  unsigned Count = Store.size() == 9 ? integer(Store[8]) : 1;
  unsigned LaneBits = integer(Store[1]) / Count;
  S << "def " << Name << "Store : MemoryEffect := {kind := ."
    << (Store[3] == "G_LOAD" ? "load" : "store") << ", place := .space "
    << Store[6] << ", aw := " << Store[7] << ", addr := " << Store[4]
    << ", size := " << integer(Store[1]) / 8
    << ", align := " << *Store[5].getAsString() << ", w := " << Store[1]
    << ", reg := " << Store[2] << ", origin := " << Store[0]
    << ", lanes := " << Count << "}\n";
  if (Count > 1) {
    // Use the same fresh address temporary on both sides. The trailing
    // range check rejects wrapping even when the access is underaligned.
    S << "def " << Name << "Lanes : List (Nat × Nat) := (List.range " << Count
      << ").map fun k => (" << Address.value_or(first + 2048)
      << (Address ? " + k, " : ", ") << Name << "Store.reg + k)\ndef " << Name
      << "Writes := (" << Name << "Store.vector " << LaneBits / 8 << " " << Name
      << "Lanes (some " << first + 2049 << ")).get (by decide +kernel)\n";
  } else
    S << "def " << Name << "Writes : List MemoryInst := [.access " << Name
      << "Store]\n";
}

// The programs of the claim, with the checks of the object. ObjectOf.confine
// (GMIR/MemoryObjects.lean) puts them into the plain code.
static void emitInsideObject(raw_ostream &S, const O &Object,
                             const std::string (&Tags)[2]) {
  S << "def object : ObjectOf := ⟨" << num(Object, "width") << ", "
    << first + num(Object, "root") << ", " << ObjectBase << ", "
    << ObjectBase + 1 << "⟩\n";
  auto List = [&](StringRef Name, const V &Registers) {
    S << "def " << Name << " : List Nat := [";
    interleaveComma(arr(Registers), S, [&](const V &R) { S << integer(R); });
    S << "]\n";
  };
  for (unsigned Side : {0u, 1u}) {
    std::string Name = Side ? "after" : "before";
    List(Name + "Sums", array(Object, "inbounds")[Side]);
    S << "def " << Name << "Inside : List MemoryInst := (object.confine "
      << Name << "Sums " << Name << "Code).get (by decide +kernel)\n"
      << "def " << Name << "P : MemoryProgram := ⟨[⟨" << Name
      << "Inside, .ret \"" << Tags[Side]
      << "\" obs⟩], by decide +kernel, by decide +kernel⟩\n";
  }
  List("afterKept", array(Object, "kept")[1]);
}

// The live-ins that joinEntryLanes selected are parts of one wide value, and
// each program first takes them from it (GMIR/MemoryJoined.lean). The wide
// value is in a register that no program has.
static void emitJoinedLanes(raw_ostream &S, const O &Binding,
                            const std::string (&Tags)[2]) {
  const auto &Widths = array(Binding, "widths");
  const auto &Lanes = array(Binding, "joined");
  unsigned Start = integer(Lanes[0]), Count = integer(Lanes[1]);
  unsigned Width = integer(Widths[Start]);
  const auto *Object = Binding.getObject("object");
  auto Lane = (Twine(Width) + " " + Twine(Count) + " " + Twine(first + Start) +
               " " + Twine(first - 1))
                  .str();
  S << "def contract : MemoryContract := {frames := []}\n";
  emitEntryContract(S, Widths);
  S << "def lanes : List MemoryInst := joinedLanes " << Lane
    << "\ndef entries : List (Nat × Nat) := [(" << Width * Count << ","
    << first - 1 << ")";
  for (auto [I, W] : llvm::enumerate(Widths))
    if (I < Start || I >= Start + Count)
      S << ",(" << W << "," << first + I << ")";
  S << "]\n";
  auto Programs = [&](StringRef Suffix, StringRef Code) {
    for (unsigned Side : {0u, 1u}) {
      StringRef Name = Side ? "after" : "before";
      S << "def " << Name << Suffix << " : MemoryProgram := ⟨[⟨lanes ++ "
        << Name << Code << ", .ret \"" << Tags[Side]
        << "\" obs⟩], by decide +kernel, by decide +kernel⟩\n";
    }
  };
  Programs("Lanes", "Code");
  S << R"(theorem verified : dividedOK entries obs (lanes ++ beforeCode) (lanes ++ afterCode) = true := by decide +kernel
theorem lanesVerified : beforeLanes.Refines contract afterLanes :=
  MemoryProgram.refines_of_divided (A:=lanes ++ beforeCode) (B:=lanes ++ afterCode) entries verified
)";
  if (Object) {
    Programs("Joined", "Inside");
    S << R"(theorem covered : object.coveredOK beforeSums afterSums (lanes ++ beforeCode) (lanes ++ afterCode) = true := by decide +kernel
theorem joinedVerified : beforeJoined.Refines contract afterJoined :=
  MemoryProgram.refines_of_object object beforeSums afterSums lanesVerified
    (by kernel_rfl) (by kernel_rfl) covered
)";
  }
  StringRef Code = Object ? "Inside" : "Code";
  S << "theorem programVerified : beforeP.RefinesOn contract afterP "
       "(GMIR.EntryContract.Holds entryContract) :=\n"
    << "  MemoryProgram.refinesOn_of_joined (A:=before" << Code << ") (B:=after"
    << Code << ") " << Lane << "\n    "
    << (Object ? "joinedVerified" : "lanesVerified")
    << " entryContract (by decide +kernel)\n";
}

// Preserve the exact positions of all stores. In particular a division
// between two writes can still trap, and the two pointers can alias.
static void emitOrderedStores(raw_ostream &S, const O &Binding, bool Negative) {
  bool Straight = Binding.getString("storeFormat") == "StraightMemory/v1";
  bool Returns =
      Straight || Binding.getString("storeFormat") == "OrderedStores/v2";
  if (Straight && str(Binding, "exit") == "memory")
    S << "def obs : List (Nat × Nat) := []\n";
  else if (Returns)
    emitObservations(S, obj(array(Binding, "effects")[0]));
  // The claim about atomic accesses also compares the list of the accesses, and
  // the registers of each access. Each program has the list of its own side, so
  // the kernel rejects a claim with two different lists. A counterexample uses
  // only the results and the final memory.
  bool Atomics = !Negative && Binding.get("atomics");
  std::string Tags[2], Observed[2] = {"obs", "obs"};
  for (unsigned Side : {0u, 1u}) {
    const auto &P = obj(array(Binding, "effects")[Side]);
    Tags[Side] = str(P, "terminal");
    if (!Atomics)
      continue;
    for (const auto &Name : array(P, "accessNames"))
      Tags[Side] += ("; " + *Name.getAsString()).str();
    const char *List = Side ? "afterAccess" : "beforeAccess";
    S << "def " << List << " : List (Nat × Nat) := [";
    for (auto [I, Slot] : llvm::enumerate(array(P, "accesses")))
      S << (I ? "," : "") << "(" << arr(Slot)[0] << "," << arr(Slot)[1] << ")";
    S << "]\n";
    Observed[Side] = std::string("(obs ++ ") + List + ")";
  }
  // The test of a block operation. Without a test on the new side, the proof
  // does not need it.
  auto IsTest = [&](const A &MI) {
    return Straight && MI[1] == 1 && MI[3] == "G_UDIV";
  };
  bool Tests[2];
  for (unsigned Side : {0u, 1u})
    Tests[Side] =
        llvm::any_of(array(obj(array(Binding, "effects")[Side]), "insts"),
                     [&](const V &MI) { return IsTest(arr(MI)); });
  bool Opens = Tests[0] && !Tests[1];
  // dividedOK reads the address of each old lane after the complete old side.
  bool Divided = Binding.get("divided");
  const auto *Object = Binding.getObject("object");
  std::string Definitions;
  for (unsigned Side : {0u, 1u}) {
    auto &P = obj(array(Binding, "effects")[Side]);
    StringRef Name = Side ? "after" : "before";
    std::string Body, Open;
    raw_string_ostream Code(Body), Rest(Open);
    unsigned Temporary = 0;
    for (auto [I, Item] : llvm::enumerate(array(P, "insts"))) {
      auto &MI = arr(Item);
      if (Opens && !Side && !IsTest(MI) && MI[3] != "G_STORE" &&
          MI[3] != "G_LOAD") {
        Rest << ".pure (.det ";
        emitInstruction(Rest, MI);
        Rest << ") :: ";
      } else if (Opens && !Side && IsTest(MI)) {
        A Copy{MI[0], MI[1], MI[2], "COPY", A{arr(MI[4])[0]}};
        Rest << ".pure (.det ";
        emitInstruction(Rest, Copy);
        Rest << ") :: ";
      }
      if (MI[3] == "G_STORE" || MI[3] == "G_LOAD") {
        auto Prefix = (Name + Twine(I)).str();
        emitWrite(S, Prefix, MI,
                  Divided ? std::optional(first + 4096 + Temporary)
                          : std::nullopt);
        if (MI.size() == 9)
          Temporary += integer(MI[8]);
        Definitions += ", " + Prefix + "Writes, " + Prefix + "Store";
        if (MI.size() == 9)
          Definitions += ", " + Prefix + "Lanes";
        Code << Prefix << "Writes ++ ";
        if (Opens && !Side)
          Rest << Prefix << "Writes ++ ";
      } else if (MI[3] == "G_ANYEXT") {
        const auto &Src = arr(arr(MI[4])[0]);
        Code << ".pure (.anyext " << Src[1] << " " << MI[1] << " " << MI[2]
             << " " << Src[2] << ") :: ";
      } else if (MI[3] == "G_IMPLICIT_DEF") {
        Code << ".pure (.pick " << MI[1] << " " << MI[2] << ") :: ";
      } else {
        Code << ".pure (.det ";
        emitInstruction(Code, MI);
        Code << ") :: ";
      }
    }
    if (Opens && !Side)
      S << "def openCode : List MemoryInst := " << Open << "[]\n";
    S << "def " << Name << "Code : List MemoryInst := " << Body << "[]\n"
      << "def " << Name << (Object ? "Plain" : "P") << " : MemoryProgram := ⟨[⟨"
      << Name << "Code, .ret \"" << Tags[Side] << "\" "
      << (Returns ? Observed[Side] : "[]")
      << "⟩], by decide +kernel, by decide +kernel⟩\n";
  }
  if (Object)
    emitInsideObject(S, *Object, Tags);
  if (Negative)
    return;
  if (Divided && Binding.get("joined")) {
    emitJoinedLanes(S, Binding, Tags);
    return;
  }
  if (Divided) {
    S << "def contract : MemoryContract := {frames := []}\n"
         "def entries : List (Nat × Nat) := [";
    for (auto [I, W] : llvm::enumerate(array(Binding, "widths")))
      S << (I ? "," : "") << "(" << W << "," << first + I << ")";
    S << R"(]
theorem verified : dividedOK entries obs beforeCode afterCode = true := by decide +kernel
theorem )"
      << (Object ? "plainVerified : beforePlain.Refines contract afterPlain"
                 : "programVerified : beforeP.Refines contract afterP")
      << R"( :=
  MemoryProgram.refines_of_divided (A:=beforeCode) (B:=afterCode) entries verified
)";
    if (Object)
      S << R"(theorem covered : object.coveredOK beforeSums afterSums beforeCode afterCode = true := by decide +kernel
theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_object object beforeSums afterSums plainVerified
    (Option.some_get _).symm (Option.some_get _).symm covered
)";
    return;
  }
  if (Returns) {
    S << "def exitTerm := Jump.ret \"" << Tags[0] << "\" " << Observed[0] << R"(
def contract : MemoryContract := {frames := []}
theorem verified (s : Regs) (m : MemoryState) :
    fixedExit exitTerm )"
      << (Opens ? "openCode" : "beforeCode")
      << R"( s m = fixedExit exitTerm afterCode s m := by
  first
  | exact fixedExit.twin (by decide +kernel) s m
  | skip
    simp (config := {maxSteps := 500000}) [)"
      << (Opens ? "openCode" : "beforeCode") << R"(, afterCode)" << Definitions
      << R"(, fixedExit.nil, fixedExit.det, fixedExit.store, fixedExit.load, fixedExit.shiftLiteral,
    MemoryEffect.spaceCell, MemoryEffect.level, MemoryEffect.vector, MemoryEffect.laneInsts,
    MemoryEffect.lane, MemoryEffect.rangeInsts, MemoryEffect.range, List.range_succ,
    Regs.set, Regs.env, Expr.traps, Expr.eval, exitTerm, Jump.close, Jump.exec, obs)"
      << (Atomics ? ", beforeAccess, Op.sub_from_zero, Op.sub_literal, "
                    "Op.mask_low, compareVal_zext, resizeVal_back"
                  : "")
      << R"(] <;> rfl
)";
    if (Opens) {
      S << R"(theorem opens : Opens beforeCode openCode := by
  repeat first | exact .nil | apply Opens.test | apply Opens.same
theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_opens (A:=beforeCode) (A':=openCode) (B:=afterCode)
    (by decide +kernel) (by decide +kernel) opens verified
)";
      return;
    }
    S << R"(theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_fixedExit (A:=beforeCode) (B:=afterCode)
    (by decide +kernel) (by decide +kernel) verified
)";
    return;
  }
  S << R"(def contract : MemoryContract := {frames := []}
theorem verified (s : Regs) (m : MemoryState) :
    finalMemory beforeCode s m = finalMemory afterCode s m := by
  simp (config := {maxSteps := 500000}) [beforeCode, afterCode)"
    << Definitions
    << R"(, finalMemory.nil, finalMemory.det, finalMemory.access, finalMemory.repeatStore,
    MemoryEffect.spaceCell, MemoryEffect.level, MemoryEffect.vector, MemoryEffect.laneInsts,
    MemoryEffect.lane, MemoryEffect.rangeInsts, MemoryEffect.range, List.range_succ,
    Regs.set, Regs.env, Expr.traps, Expr.eval] <;>
    (repeat apply finalMemory.sameGuard <;> intro) <;> simp [*]
theorem )"
    << (Binding.get("volatilePrefix") ? "suffixVerified" : "programVerified")
    << R"( : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_finalMemory (A:=beforeCode) (B:=afterCode)
    (by decide +kernel) (by decide +kernel) verified
)";
  // The prefix may observe the trace, stop, or invoke the continuation
  // with any register file and memory, including aliased store addresses.
  if (Binding.get("volatilePrefix"))
    S << R"(theorem programVerified {Result : Type}
    (run : (Regs → MemoryState → Option MemoryState) → Result) :
    run (finalMemory beforeCode) = run (finalMemory afterCode) :=
  congrArg run (funext fun s => funext (verified s))
)";
}

// The pure prefix must refine both the address and the stored value.
// The final store still executes, even when the exit has no register slots.
static void emitFinalStore(raw_ostream &S, const O &Binding, bool Negative) {
  const auto &Streams = array(Binding, "effects");
  emitReads(S, obj(Streams[0]));
  const auto &Write = arr(array(obj(Streams[0]), "insts").back());
  unsigned Count = Write.size() == 9 ? integer(Write[8]) : 1;
  unsigned LaneBits = integer(Write[1]) / Count;
  bool Choices = hasAnyExt(obj(Streams[0])) || hasAnyExt(obj(Streams[1]));
  unsigned Kill = 0;
  for (unsigned Side : {0u, 1u}) {
    const auto &P = obj(Streams[Side]);
    const auto &Code = array(P, "insts");
    const auto &Store = arr(Code.back());
    const auto *Name = Side ? "after" : "before";
    emitExtensions(S, Name, ArrayRef<V>(Code).drop_back(), Choices);
    Kill = std::max<unsigned>(Kill, Code.size() - 1);
    emitWrite(S, Name, Store);
    S << "def " << Name << "P : MemoryProgram := ⟨[⟨reads ++ ((" << Name
      << (Choices ? "Sites" : ".map ChoiceInst.det")
      << ").map MemoryInst.pure ++ " << Name << "Writes), .ret \""
      << str(P, "terminal")
      << "\" []⟩], by decide +kernel, by decide +kernel⟩\n";
  }
  if (Negative)
    return;
  S << "def contract : MemoryContract := {frames := []}\n";
  const auto &Dag = object(Binding, "dag");
  const auto &Widths = array(Binding, "widths");
  if (Choices)
    emitInputs(S, Dag, Widths);
  else
    emitBodyRule(S, Dag, Widths);
  S << "def outs : List (Nat × Nat × Nat) := [(" << Write[7]
    << ", beforeStore.addr, "
       "afterStore.addr)] ++ (List.range "
    << Count << ").map fun k => (" << LaneBits
    << ", beforeStore.reg + k, afterStore.reg + k)\n"
    << "def post : Rel := {kill := 2^" << Kill << " - 1, pairs := outs}\n";
  if (Choices) {
    // A single source execution must match the address and every lane.
    // Only source coins are fixed. Target coins range over every run.
    S << R"(theorem verified : ChoiceValid beforeSites afterSites ins outs := by
  apply ChoiceValid.of_coins
  intro so sn hin _ _ ns
  refine ⟨[], ?_⟩
  simp only [beforeSites, afterSites, runWith, ChoiceInst.run, Inst.exec,
    Expr.traps, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp [outs, beforeStore, afterStore, List.range_succ, Regs.set, Regs.env, Expr.eval, Op.eval]
  all_goals )";
    for (unsigned I : referencedInputs(Dag)) {
      unsigned Loc = first + (I < Widths.size() ? I : 512 + I - Widths.size());
      S << "cases h" << I << " : so " << array(Dag, "inputs")[I] << " " << Loc
        << " <;> ";
    }
    S << R"(simp [*, ins, List.forall_mem_cons, refines_iff, eq_comm (a := Value.val _)] at hin
  all_goals simp [*, refines_iff, add, sub, strict, resizeVal, anyext]
  all_goals simp +decide [BitVec.setWidth_add, BitVec.setWidth_mul]
theorem front : ChoicesSim {} beforeSites afterSites post :=
  ChoicesSim.region verified (by decide +kernel)
)";
  } else {
    S << R"(theorem link : regionRule before after ins [] [] outs = rewrite := rfl
theorem front : InstsSim {} before after post :=
  InstsSim.region (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs) (link ▸ verified) (by decide +kernel)
)";
  }
  S << R"(theorem writes : MemorySim post {} beforeWrites afterWrites post {} :=
)";
  if (Count == 1)
    S << "  MemorySim.store (eo:=beforeStore) (en:=afterStore) (by decide "
         "+kernel)\n";
  else
    S << "  (MemorySim.storeLanes (D:=post) (a:=beforeStore) (z:=afterStore) "
         "(b:="
      << LaneBits / 8
      << ") (k:=0) (xs:=beforeLanes) (ys:=afterLanes) (by decide "
         "+kernel)).append\n"
      << "    (MemorySim.load (eo:=beforeStore.range " << first + 2049
      << ") (en:=afterStore.range " << first + 2049
      << ") (D':=post) (J':={}) (by decide +kernel))\n";
  S << R"(theorem programVerified : beforeP.Refines contract afterP :=
  MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide +kernel)
    (.cons (.mk ((MemorySim.sameReads (xs:=reads) (by decide +kernel)).append
      ((MemorySim.pure (J':={}) )"
    << (Choices ? "front" : "(.det front)")
    << R"( (by decide +kernel)).append writes))
      (by decide +kernel)) (.nil 1))
)";
}
static void emitStorePrograms(raw_ostream &S, const O &B) {
  for (unsigned Side : {0u, 1u}) {
    auto &P = obj(array(B, "effects")[Side]);
    S << "def " << (Side ? "afterP" : "beforeP") << " : MemoryProgram := ⟨[⟨[";
    unsigned I = 0;
    for (auto &Item : array(P, "insts")) {
      if (I++)
        S << ",\n";
      auto &MI = arr(Item);
      if (MI[3] == "G_STORE") {
        S << ".access {kind := .store, place := .space 1, aw := 64, addr := "
          << MI[4] << ", size := " << integer(MI[1]) / 8
          << ", align := " << *MI[5].getAsString() << ", w := " << MI[1]
          << ", reg := " << MI[2] << ", origin := " << MI[0] << "}";
      } else {
        S << ".pure (.det ";
        emitInstruction(S, MI);
        S << ")";
      }
    }
    S << "],";
    emitReturnJump(S, P);
    S << "⟩],by decide +kernel,by decide +kernel⟩\n";
  }
}
// A straight program has its loads at their places.
static bool hasLoad(const O &Binding) {
  return llvm::any_of(array(Binding, "effects"), [](const V &P) {
    return llvm::any_of(array(obj(P), "insts"),
                        [](const V &I) { return arr(I)[3] == "G_LOAD"; });
  });
}
static void emitStoreWitness(raw_ostream &S, const O &Binding) {
  bool Reads =
      obj(array(Binding, "effects")[0]).get("loads") || hasLoad(Binding);
  bool TargetChoice = hasAnyExt(obj(array(Binding, "effects")[1]));
  auto Hidden = hiddenSpaces(Binding);
  emitContract(S, Hidden);
  bool Normal = !findsUndefinedEnd(Binding);
  emitMemoryQuery(S, Binding, "beforeP", Normal);
  if (Normal)
    S << R"(theorem returnsNormally : MemoryProgram.traps contract afterP witness = false := by decide +kernel
)";
  else
    emitTargetEnding(S);
  emitMemoryRefutation(S, Binding, /*Through=*/false);
  emitFinalBytes(S);
  if (Binding.getString("storeFormat") != "OrderedStores/v1" &&
      Binding.getString("storeFormat")) {
    emitObserved(S);
    S << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (()"
      << (Reads ? "(witness.regs, witness.rows, witness.cells)"
                : "witness.regs")
      << R"(, finalBytes),
  (observed beforeP, observed afterP))).compress)
)";
    return;
  }
  S << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ()"
    << (Reads ? "(witness.regs, witness.rows, witness.cells)" : "witness.regs")
    << (TargetChoice ? ", witness.coins" : "") << R"(, finalBytes)).compress)
)";
}
V effectBinding(bool choice, A &streams, const A &inputs, const A &widths,
                const A &Origins, const A &Nodes, StringRef Exit,
                bool FixChoices) {
  auto &l = obj(streams[0]), &r = obj(streams[1]);
  std::set<unsigned> Spaces;
  bool Volatile = false, Separate = false;
  if (l.getString("undefPC") != r.getString("undefPC") ||
      field(l, "terminal") != field(r, "terminal"))
    return nullptr;
  if (Exit == "memory" && l.get("straight")) {
    // The proof compares the complete memory. The last stores can be different.
  } else if (Exit == "memory") {
    const auto &Old = arr(array(l, "insts").back());
    const auto &New = arr(array(r, "insts").back());
    if (Old[1] != New[1] || Old[6] != New[6] || Old[7] != New[7] ||
        Old.size() != New.size() || (Old.size() == 9 && Old[8] != New[8]))
      return nullptr;
  } else if (field(l, "location") != field(r, "location") ||
             field(l, "width") != field(r, "width"))
    return nullptr;
  if (l.get("observations") || r.get("observations"))
    if (!l.get("observations") || !r.get("observations") ||
        field(l, "observations") != field(r, "observations"))
      return nullptr;
  if (bool(l.get("loads")) != bool(r.get("loads"))) {
    const auto &Loads = array(l.get("loads") ? l : r, "loads");
    if (Exit == "memory" || Loads.size() != 1 || arr(Loads[0]).size() != 8 ||
        arr(Loads[0])[1].getAsArray() || arr(Loads[0])[4] != 1 ||
        hasAnyExt(l.get("loads") ? r : l))
      return nullptr;
    Spaces.insert(integer(arr(Loads[0])[6]));
    Separate = true;
  } else if (l.get("loads")) {
    const auto &Before = array(l, "loads"), &After = array(r, "loads");
    if (Before.size() != After.size()) {
      const auto &Pair = Before.size() == 2 ? Before : After;
      const auto &Single = Before.size() == 2 ? After : Before;
      if (Exit == "memory" || Pair.size() != 2 || Single.size() != 1)
        return nullptr;
      const auto &First = arr(Pair[0]), &Second = arr(Pair[1]);
      if (First.size() != 8 || First[1].getAsArray() || First[4] != 1 ||
          First[1] != Second[1] ||
          ArrayRef<V>(First).drop_front(3) !=
              ArrayRef<V>(Second).drop_front(3) ||
          ArrayRef<V>(First).drop_front() !=
              ArrayRef<V>(arr(Single[0])).drop_front())
        return nullptr;
      Separate = true;
    }
    // The MIR instruction index is provenance only. Retain both indices in
    // the binding, and compare the complete ordered accesses modulo that index.
    for (unsigned Index = 0; Index < std::min(Before.size(), After.size());
         ++Index) {
      const auto &Load = arr(Before[Index]);
      const auto &Target = arr(After[Index]);
      Spaces.insert(integer(Load[6]));
      if (ArrayRef<V>(Load).drop_front() != ArrayRef<V>(Target).drop_front()) {
        if (Before.size() != 1 || Exit == "memory" || Load.size() != 8 ||
            Target.size() != 8 || Load[6] != Target[6] ||
            Load[7] != Target[7] || Load[1].getAsArray() ||
            Load[1] != Target[1] || Load[4] != 1 || Target[4] != 1 ||
            hasAnyExt(l) || hasAnyExt(r))
          return nullptr;
        Separate = true;
      }
      if (Load.back() == "volatile") {
        if (Before.size() != 1 || Load[1].getAsArray() || Exit == "memory")
          return nullptr;
        Volatile = true;
      }
    }
  }
  if (l.get("store")) {
    for (const auto *P : {&l, &r}) {
      if (arr(array(*P, "loads")[0])[1].getAsArray())
        return nullptr;
      Spaces.insert(integer(array(*P, "store")[6]));
    }
    Separate = true;
  }
  O b{{"kind", choice ? "Choice" : "Memory"},
      {"direction", "new_refines_old"},
      {"entry", A(inputs)},
      {"widths", A(widths)},
      {"exit", Exit.str()}};
  if (FixChoices) {
    auto HasFreeze = [](const O &P) {
      return llvm::any_of(array(P, "insts"),
                          [](const V &I) { return arr(I)[3] == "G_FREEZE"; });
    };
    if (HasFreeze(r)) {
      b["fixChoices"] = "freeze";
      if (hasAnyExt(l) && !returnedExtensions(l).empty())
        b["fixExtensions"] = "return";
    } else if (HasFreeze(l)) {
      if (!returnsFreeze(l))
        return nullptr;
      b["fixChoices"] = "returned-freeze";
    } else if ((hasPick(l) || hasAnyExt(l)) && (hasPick(r) || hasAnyExt(r))) {
      if (hasPick(l) && !hasAnyExt(r) &&
          (!hasAnyExt(l) || !returnedExtensions(l).empty()))
        b["fixChoices"] = "paired";
      else if (!hasPick(l))
        b["fixExtensions"] = "paired";
      else
        return nullptr;
    } else if (hasPick(l) || hasPick(r)) {
      b["fixChoices"] = "zero";
      // A zero source pick does not force the high bits of a later
      // extension. Choose them from the corresponding target output.
      if (hasAnyExt(l) && !returnedExtensions(l).empty())
        b["fixExtensions"] = "return";
    } else {
      b["fixExtensions"] =
          returnedExtensions(hasAnyExt(l) ? l : r).empty() ? "zero" : "return";
    }
  } else if (choice) {
    if (!cutChoice(b, streams, widths, Origins, Nodes))
      return nullptr;
  } else if (Volatile) {
    b["memory"] = O{{"model", "volatile-read"}, {"spaces", A{1}}};
  } else {
    for (const auto &Stream : streams)
      for (const auto &Inst : array(obj(Stream), "insts"))
        if (arr(Inst)[3] == "G_STORE" || arr(Inst)[3] == "G_LOAD")
          Spaces.insert(integer(arr(Inst)[6]));
    A OrderedSpaces;
    for (unsigned Space : Spaces)
      OrderedSpaces.push_back(Space);
    b["memory"] = O{{"model", "sequential"},
                    {"scope", "one-execution-context"},
                    {"interference", "no-other-agent"},
                    {"spaces", std::move(OrderedSpaces)}};
  }
  if (l.get("loads") || r.get("loads"))
    b["loadFormat"] = l.get("store") ? "OrderedAccesses/v1" : "OrderedLoads/v2";
  if (Separate)
    b["separateReads"] = true;
  b["effects"] = std::move(streams);
  return b;
}
namespace {
struct LoadSize {
  unsigned Bits, Align;
};
} // namespace
static SmallVector<LoadSize> loadSizes(const O &Binding, unsigned Side) {
  SmallVector<LoadSize> Sizes;
  auto Add = [&](unsigned Bits, const V &Align) {
    Sizes.push_back({Bits, unsigned(std::stoul(Align.getAsString()->str()))});
  };
  const auto &P = obj(array(Binding, "effects")[Side]);
  if (const auto *Loads = P.getArray("loads"))
    for (const auto &Load : *Loads)
      Add(integer(arr(Load)[3]) * integer(arr(Load)[4]), arr(Load)[5]);
  if (const auto *Insts = P.getArray("insts"))
    for (const auto &Inst : *Insts)
      if (arr(Inst)[3] == "G_LOAD")
        Add(integer(arr(Inst)[1]), arr(Inst)[5]);
  return Sizes;
}
bool hasAlignedLoad(const O &Binding, unsigned Side) {
  return llvm::any_of(loadSizes(Binding, Side), [](const LoadSize &Load) {
    return Load.Align * 8 > Load.Bits;
  });
}
bool readsBlocks(const O &Binding) {
  return Binding.get("alignedBlocks") && hasAlignedLoad(Binding, 0) &&
         !loadSizes(Binding, 1).empty();
}
bool readsMoreBytes(const O &Binding) {
  unsigned Bits[2] = {}, Narrow = ~0u, Wide = 0;
  for (unsigned Side : {0u, 1u})
    for (const auto &Load : loadSizes(Binding, Side)) {
      Bits[Side] += Load.Bits;
      if (Side)
        Wide = std::max(Wide, Load.Bits);
      else
        Narrow = std::min(Narrow, Load.Bits);
    }
  return Wide > Narrow || Bits[1] > Bits[0];
}
A hiddenSpaces(const O &Binding) {
  const auto *Memory = Binding.getObject("memory");
  const auto *Hidden = Memory ? Memory->getArray("hidden") : nullptr;
  return Hidden ? *Hidden : A{};
}
// A claim about divided stores with the premise that each live-in is defined.
// The longest run of live-ins with one width becomes the parts of one value.
std::optional<O> joinEntryLanes(const O &Binding) {
  if (!Binding.get("divided") || Binding.get("interface") ||
      Binding.get("undeclaredBits") || Binding.get("wave") ||
      Binding.get("volatilePrefix") || Binding.get("atomics"))
    return {};
  const auto &Widths = array(Binding, "widths");
  unsigned Best = 0, Count = 0;
  for (unsigned I = 0, E = Widths.size(), End; I < E; I = End) {
    for (End = I + 1; End < E && Widths[End] == Widths[I];)
      ++End;
    if (integer(Widths[I]) < 64 && End - I > Count) {
      Best = I;
      Count = End - I;
    }
  }
  if (Count < 2)
    return {};
  O Result = Binding;
  Result["joined"] = A{Best, Count};
  return Result;
}
bool hasOpenParts(const O &Binding) {
  return Binding.get("divided") &&
         llvm::any_of(array(Binding, "effects"),
                      [](const V &Side) { return hasAnyExt(obj(Side)); });
}
bool hasPickedParts(const O &Binding) {
  return Binding.get("divided") &&
         llvm::any_of(array(Binding, "effects"),
                      [](const V &Side) { return hasPick(obj(Side)); });
}
bool findsUndefinedEnd(const O &Binding) {
  return Binding.get("separateReads") || Binding.get("divided") ||
         !hiddenSpaces(Binding).empty();
}
bool joinsAccesses(const O &Binding) {
  const auto *Groups = Binding.getArray("objectAccesses");
  if (!Groups || arr((*Groups)[0]).empty())
    return false;
  // If the new side returns, it has the permission for each byte. But an index
  // width also limits the addresses of the old side. Without this limit, a sum
  // can go around the end of the address space on the old side only.
  return findsUndefinedEnd(Binding) ||
         llvm::any_of(arr((*Groups)[0]),
                      [](const V &Row) { return arr(Row).size() == 3; });
}
std::string effectSource(const O &b, bool negative, const A *Inputs,
                         const A *Choices) {
  bool memory = str(b, "kind") == "Memory";
  bool Context = b.getArray("commonPrefix");
  bool Ordered = b.getString("storeFormat") == "OrderedStores/v1" ||
                 b.getString("storeFormat") == "OrderedStores/v2" ||
                 b.getString("storeFormat") == "StraightMemory/v1";
  bool FinalStore =
      memory && (Context || Ordered || str(b, "exit") == "memory");
  bool Reads =
      memory && !FinalStore && (b.getObject("dag") || b.get("separateReads"));
  bool Fixed = b.get("fixExtensions") || b.get("fixChoices");
  bool FPControl = b.getString("profile") == "amdgpu-fp-cfg/v1";
  bool FPRead = b.getString("profile") == "amdgpu-fp-volatile/v1";
  if (FPRead && negative)
    return {};
  bool Flow = isFloatFlow(b);
  bool Canon = FPControl || FPRead || isFPChoiceProgram(b);
  // A bad suffix input alone does not establish prefix reachability.
  if (negative &&
      (Context || b.get("volatilePrefix") || (b.getObject("wave") && !Fixed)))
    return {};
  // A shared ANYEXT suffix still needs a whole-program refutation. Keep
  // its source bits symbolic even when the input to the extension differs.
  if (negative && b.get("cuts")) {
    const auto &Old = obj(array(b, "effects")[0]);
    Fixed = !Old.get("undefPC") && hasAnyExt(Old);
  }
  if (!Canon && !Flow && !Fixed && !Reads && !FinalStore && negative != memory)
    return {};
  std::string source;
  raw_string_ostream s(source);
  if (b.get("frexp"))
    s << "import AMDGCN\n";
  s << "import GMIR\nopen GMIR RegionCore\nset_option maxRecDepth "
       "4096\nset_option maxHeartbeats 2000000\nset_option "
       "linter.unusedSimpArgs false\n";
  if (Flow) {
    if (!emitFloatFlow(s, b, negative))
      return {};
  } else if (Canon) {
    if (FPControl) {
      if (!emitFPControl(s, b, negative))
        return {};
    } else if (isLicensed(b)) {
      if (!emitLicensed(s, b, negative, Inputs, Choices))
        return {};
    } else if (negative || (!emitExchanged(s, b) && !emitDivision(s, b) &&
                            !emitConversion(s, b))) {
      emitCanonicalization(s, b, negative, Inputs, Choices);
    }
  } else if (Context) {
    emitStoreContext(s, b);
  } else if (Fixed) {
    if (!emitFixedProof(s, b, negative))
      return {};
  } else if (Reads) {
    if (!emitReadProof(s, b, negative))
      return {};
  } else if (memory) {
    if (FinalStore && negative && hasAnyExt(obj(array(b, "effects")[0])))
      return {};
    // The evidence of this form has no place for a choice of the new side.
    if (b.get("divided") && negative &&
        (hasAnyExt(obj(array(b, "effects")[1])) || hasPickedParts(b)))
      return {};
    if (Ordered)
      emitOrderedStores(s, b, negative);
    else if (FinalStore)
      emitFinalStore(s, b, negative);
    else
      emitStorePrograms(s, b);
    if (negative)
      emitStoreWitness(s, b);
  } else {
    choiceProof(s, b);
  }
  if (const auto *Wave = b.getObject("wave"); Wave && !negative)
    emitWaveProof(s, *Wave, true);
  unsigned Expansions =
      Context || Flow ? 0 : emitExpansions(s, b, array(b, "effects"));
  s << "open Lean\nrun_cmd do\n  for theoremName in [``programVerified";
  for (StringRef Name : {"flagsKept", "addedPermitted"})
    if (isLicensed(b) &&
        StringRef(source).contains(("\ntheorem " + Name + " :").str()))
      s << ", ``" << Name;
  if (b.get("volatilePrefix"))
    s << ", ``suffixVerified";
  if (!Canon && !Flow)
    s << ", "
      << (negative
              ? (findsUndefinedEnd(b) ? "``targetEnding" : "``returnsNormally")
              : "``verified");
  for (StringRef Name : {"blocksReadable", "spansPermitted"})
    if (StringRef(source).contains(("\ntheorem " + Name + " :").str()))
      s << ", ``" << Name;
  if (b.getString("frexp") == "source-specialization")
    s << ", ``AMDGCN.frexpSpecialize";
  for (unsigned I = 0; I < Expansions; ++I)
    s << ", ``expansion" << I;
  s << "] do\n";
  emitAxiomCheck(s, "theoremName", /*Indent=*/4);
  s << "  IO.println \"KERNEL_CHECKED\"\n";
  return source;
}
} // namespace mir
