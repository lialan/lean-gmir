#include "Control.h"
#include "Driver.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/TargetOpcodes.h"
namespace mir {
// The fixed values of the target facts in a virtual interface.
static constexpr StringLiteral InterfaceTriple = "aarch64";
static constexpr StringLiteral InterfaceLayout = "e-p:64:64";
static constexpr unsigned InterfacePointerWidth = 64;

// Each fixed value that an interface uses in place of a fact of the target. The
// binding has this list, so strict replay rejects the evidence of a version
// that used other values.
O interfaceTarget() {
  return O{{"facts", O{{"triple", InterfaceTriple.str()},
                       {"layout", InterfaceLayout.str()},
                       {"fileLayout", ""},
                       {"cpu", ""},
                       {"features", ""},
                       {"amdgpu", nullptr},
                       {"callFrameSetup", UINT32_MAX},
                       {"callFrameDestroy", UINT32_MAX}}},
           {"pointer", O{{"width", InterfacePointerWidth},
                         {"layoutWidth", InterfacePointerWidth},
                         {"indexWidth", InterfacePointerWidth},
                         {"integral", true}}},
           {"environment", InterfaceEnvironment.str()}};
}

// A program with a virtual interface has no target conventions. The file has
// the header lines of a rewrite and one line for the results:
//
//   inputs %x:_(i8), %y:_(i8)
//   pre required(%y, 0xfe)
//   ret i8
//
// Each function is one block. It starts with one G_IMPLICIT_DEF for each
// input, in this order, and ends with one FAKE_USE that lists the results.
// Any other G_IMPLICIT_DEF keeps its usual meaning, an arbitrary value. The
// position of an input selects its register. A register cannot have the name
// of a different input, because the facts would then apply to the wrong value.
static std::string typeText(StringRef Type) {
  SmallVector<StringRef> Words;
  SplitString(Type, Words);
  return join(Words, " ");
}

static bool isInterfaceType(StringRef Type) {
  return Type == "p0" || Type.ends_with(" x p0>") || integerShape(Type).Width;
}

// The rewrite reader gives each fact its meaning, so an entry fact and the
// same line in a rewrite cannot differ. Use its guard, and its input widths to
// check that both readers give the same number to each lane. A separate process
// reads the facts, because a rejected fact is a reason for each function. The
// generated file keeps the line numbers of the interface for this reason.
static O entryFacts(const Options &Opt, const A &Names, const A &Inputs,
                    const A &Facts, unsigned InputLine,
                    ArrayRef<unsigned> Lines) {
  if (Facts.empty())
    return O{{"guard", A{"true"}}};
  std::string Text(InputLine - 1, '\n'), Result;
  Text += "inputs ";
  for (unsigned I = 0; I < Names.size(); ++I) {
    auto Name = *Names[I].getAsString(), Type = *Inputs[I].getAsString();
    Text += ((I ? ", " : "") + Name + ":_(" + Type + ")").str();
    // The rewrite reader keeps bf16 results for a closed lowering.
    if (Result.empty() && Type != "bf16")
      Result = Name.str();
  }
  if (Result.empty()) {
    Result = "%result";
    while (llvm::is_contained(Names, V(Result)))
      Result += "_";
    Text += ", " + Result + ":_(i1)";
  }
  Text += "\n";
  unsigned Next = InputLine + 1;
  for (auto [Fact, Line] : llvm::zip_equal(Facts, Lines)) {
    Text += std::string(Line - Next, '\n');
    Text += ("pre " + *Fact.getAsString() + "\n").str();
    Next = Line + 1;
  }
  Text += "ret " + Result + "\n=>\nret " + Result + "\n";
  auto Path = Opt.tmp / "facts.mir";
  std::filesystem::remove(Path);
  save(Path, Text);
  O Checked;
  auto Error = checkRewrite(Opt, Path, &Checked);
  if (!Error.empty()) {
    auto Status = str(Error, "status");
    require(Status != "TOOL_ERROR" && Status != "TIMEOUT",
            str(Error, "reason"));
    return O{{"reason", field(Error, "reason")}};
  }
  const auto &Dag = object(Checked, "dag");
  return O{{"guard", field(Dag, "guard")},
           {"widths", field(Dag, "inputs")},
           {"lines", factLines(Text, field(Dag, "guard"))}};
}

O parseInterface(const Options &Opt, StringRef Text) {
  require(Text.size() <= 65536 && !Text.contains('\0'),
          "invalid interface size or encoding");
  A Names, Inputs, Results, Facts;
  std::string Reason;
  bool HasInputs = false, HasResults = false;
  auto AddType = [&](StringRef Type, A &List) {
    auto Name = typeText(Type);
    require(!Name.empty(), "expected an interface type");
    if (!isInterfaceType(Name) && Reason.empty())
      Reason = "unsupported interface type " + Name;
    List.push_back(std::move(Name));
  };
  SmallVector<StringRef> Lines;
  SmallVector<unsigned> FactLines;
  unsigned Number = 0, InputLine = 0;
  Text.split(Lines, '\n');
  for (auto Line : Lines) {
    ++Number;
    Line = Line.trim();
    if (Line.empty())
      continue;
    auto [Word, Rest] = Line.split(' ');
    Rest = Rest.trim();
    SmallVector<StringRef> Items;
    if (!Rest.empty())
      Rest.split(Items, ',');
    require(!HasResults, "expected ret as the last interface line");
    if (Word == "inputs") {
      require(!HasInputs && Facts.empty() && !Items.empty(),
              "expected one inputs line before the pre lines");
      HasInputs = true;
      InputLine = Number;
      for (auto Item : Items) {
        auto [Name, Type] = Item.trim().split(":_(");
        StringRef ID = Name;
        require(ID.consume_front("%") && !ID.empty() &&
                    llvm::all_of(
                        ID, [](char C) { return isAlnum(C) || C == '_'; }) &&
                    Type.consume_back(")") &&
                    !llvm::is_contained(Names, V(Name)),
                "expected a new typed input instead of '" + Item.trim() + "'");
        Names.push_back(Name.str());
        AddType(Type, Inputs);
      }
    } else if (Word == "pre") {
      require(!Rest.empty(), "expected an entry fact");
      // These facts have a meaning only inside one closed target lowering.
      SmallVector<StringRef> Atoms;
      Rest.split(Atoms, "&&");
      for (auto Atom : Atoms) {
        auto Kind = Atom.split('(').first.trim();
        if ((Kind == "quietpayload" || Kind == "uniform") && Reason.empty())
          Reason = ("unsupported entry fact " + Kind).str();
      }
      Facts.push_back(Rest.str());
      FactLines.push_back(Number);
    } else {
      require(Word == "ret" && !Items.empty(),
              "expected inputs, pre or ret instead of '" + Line + "'");
      HasResults = true;
      for (auto Item : Items)
        AddType(Item, Results);
    }
  }
  require(HasResults, "missing ret line in the interface");
  require(Facts.empty() || HasInputs, "entry facts need an inputs line");
  if (Inputs.size() > 16 || Results.size() > 64)
    Reason = "interface size: the maximum is 16 inputs and 64 results";
  O Interface;
  if (Reason.empty())
    Interface = entryFacts(Opt, Names, Inputs, Facts, InputLine, FactLines);
  else
    Interface["reason"] = Reason;
  Interface["names"] = std::move(Names);
  Interface["inputs"] = std::move(Inputs);
  Interface["results"] = std::move(Results);
  Interface["facts"] = std::move(Facts);
  return Interface;
}

// Find an input register with the name of a different input. The parser gives
// new numbers to the registers without a name, so a number has no meaning here.
static std::string misplacedInput(StringRef MIR, const A &Names) {
  SmallVector<StringRef> Lines;
  MIR.split(Lines, '\n');
  unsigned I = 0;
  for (auto Line : Lines) {
    auto [Reg, Op] = Line.trim().split(" = ");
    if (I == Names.size())
      break;
    if (Op.split(' ').first != "G_IMPLICIT_DEF")
      continue;
    auto Name = Reg.split(':').first, Expected = *Names[I].getAsString();
    ++I;
    if (Name != Expected && !llvm::all_of(Name.drop_front(), isDigit) &&
        llvm::is_contained(Names, V(Name)))
      return ("input " + Twine(I - 1) + " is " + Expected +
              " in the interface and " + Name + " in the function")
          .str();
  }
  return {};
}

// A result of type sN has raw bits. The rewrite reader accepts it where the
// other side has a typed result of the same width.
static bool isResultType(StringRef Type, StringRef Declared) {
  return Type == Declared ||
         ((Type.starts_with("s") || Declared.starts_with("s")) &&
          Type.drop_front() == Declared.drop_front());
}

// The width of a pointer comes from the data layout of a target, and an
// interface has no target. Only the layout of address space 0 is fixed.
static std::string targetPointer(StringRef Type) {
  if (Type.ends_with(">"))
    Type = Type.drop_back().rsplit(" x ").second;
  unsigned Space;
  if (!Type.consume_front("p") || Type.getAsInteger(10, Space) || !Space)
    return {};
  return "pointer of address space " + std::to_string(Space) +
         " in a virtual interface";
}

// The target only selects the parser. Give each fact that the capture reads
// from it one fixed value, so that a generic function is the same input for the
// two parsers. docs/reference.md lists these facts.
static bool removeTarget(O &Side) {
  auto &Facts = *Side.getObject("facts");
  auto Target = str(Facts, "triple");
  if (snapshotVersion(Facts) < 13 ||
      (Target != "aarch64" && Target != "amdgcn-amd-amdhsa") ||
      !StringRef(str(Facts, "layout")).starts_with("e-"))
    return false;
  const O Fixed = interfaceTarget();
  for (const auto &Fact : object(Fixed, "facts"))
    Facts[Fact.first] = Fact.second;
  // The printed module has the same two facts of the target.
  auto Text = str(Side, "module");
  std::string Module;
  for (StringRef Line : llvm::split(Text, '\n')) {
    if (Line.starts_with("  target datalayout = "))
      Module += ("  target datalayout = \"" + InterfaceLayout + "\"").str();
    else if (Line.starts_with("  target triple = "))
      Module += ("  target triple = \"" + InterfaceTriple + "\"").str();
    else
      Module += Line;
    Module += "\n";
  }
  Module.pop_back();
  Side["module"] = std::move(Module);
  return true;
}

// Give the input definitions and the result list their interface meaning.
// Each instruction keeps its number, so the structural analysis still
// applies. Everything that could carry a target convention is refused.
static std::string bindSide(V &Side, const O &Interface) {
  auto &Facts = *Side.getAsObject()->getObject("facts");
  const auto &Inputs = array(Interface, "inputs");
  const auto &Results = array(Interface, "results");
  StringRef Properties = *Facts.getString("properties");
  if (Properties.contains("Selected") || Properties.contains("FailedISel") ||
      !flag(Facts, "ssa"))
    return "a virtual interface requires generic SSA before selection";
  const auto &Blocks = array(Facts, "blocks");
  if (Blocks.size() != 1 || !array(obj(Blocks[0]), "succ").empty())
    return "a virtual interface requires a single block";
  if (!array(obj(Blocks[0]), "live").empty())
    return "physical live-in in a virtual interface";
  std::map<unsigned, std::string> Types;
  const O Fixed = interfaceTarget();
  for (const auto &Reg : array(Facts, "vregs")) {
    const auto &R = obj(Reg);
    if (field(R, "class") != V(nullptr) || field(R, "bank") != V(nullptr))
      return "register class or bank in a virtual interface";
    auto Type = R.getString("llt").value_or("");
    if (auto Reason = targetPointer(Type); !Reason.empty())
      return Reason;
    if (const auto *Pointer = R.getObject("pointer"))
      for (const auto &Item : object(Fixed, "pointer"))
        if (field(*Pointer, Item.first) != Item.second)
          return "unexpected interface capture";
    Types.emplace(num(R, "vreg"), Type.str());
  }
  auto &Rows = *Facts.getArray("mi");
  if (Rows.size() < Inputs.size() + 1)
    return "missing inputs or results";
  auto IsBoolean = [&](const V &Operand) {
    auto Reg = obj(Operand).getInteger("vreg");
    return Reg && integerShape(Types.at(*Reg)).Width == 1;
  };
  for (unsigned I = 0; I < Rows.size(); ++I) {
    const auto &MI = obj(Rows[I]);
    const auto &Ops = array(MI, "operands");
    auto Op = str(MI, "mnemonic");
    for (const auto &Operand : Ops)
      if (obj(Operand).get("phys") || obj(Operand).get("units"))
        return "physical register in a virtual interface: " + Op;
    if (I < Inputs.size()) {
      if (Op != "G_IMPLICIT_DEF" || Ops.size() != 1 ||
          Types.at(num(obj(Ops[0]), "vreg")) != *Inputs[I].getAsString())
        return "expected G_IMPLICIT_DEF for input " + std::to_string(I) +
               " with type " + Inputs[I].getAsString()->str();
      continue;
    }
    if (I + 1 == Rows.size()) {
      bool Match = Op == "FAKE_USE" && Ops.size() == Results.size();
      for (unsigned K = 0; Match && K < Ops.size(); ++K) {
        auto Reg = obj(Ops[K]).getInteger("vreg");
        Match = Reg && isResultType(Types.at(*Reg), *Results[K].getAsString());
      }
      if (!Match)
        return "expected a final FAKE_USE with the declared results";
      continue;
    }
    // These opcodes of AMDGPU have one meaning in each mode of the target.
    bool Value = isScan(Op) || isIntegerMedian(Op) ||
                 !extremeOfThree(Op).empty() || convertedByte(Op);
    if (Op != "COPY" && !Value && str(MI, "domain") != "pre-isel-generic")
      return "unsupported " + Op + " in a virtual interface";
    if (num(MI, "mmoCount"))
      return "a virtual interface does not observe memory: " + Op;
    for (const auto *Effect :
         {"load", "store", "call", "sideEffects", "convergent"})
      if (flag(MI, Effect))
        return "a virtual interface does not observe effects: " + Op;
    // A wider condition or flag has a value that the target selects.
    bool Boolean = true;
    if (Op == "G_ICMP" || Op == "G_FCMP" || Op == "G_IS_FPCLASS")
      Boolean = IsBoolean(Ops[0]);
    else if (Op == "G_SELECT")
      Boolean = IsBoolean(Ops[1]);
    else if (isOverflowPair(Op))
      Boolean = IsBoolean(Ops[1]) && (Ops.size() < 5 || IsBoolean(Ops[4]));
    if (!Boolean)
      return Op + " needs a target convention for a condition that is not i1";
  }
  if (auto Reason = misplacedInput(str(*Side.getAsObject(), "mir"),
                                   array(Interface, "names"));
      !Reason.empty())
    return Reason;
  for (unsigned I = 0; I < Inputs.size(); ++I) {
    auto &MI = *Rows[I].getAsObject();
    MI["mnemonic"] = "COPY";
    MI["opcode"] = unsigned(TargetOpcode::COPY);
    MI["domain"] = "target-independent";
    O Input{{"operand", 1},
            {"kind", 0},
            {"phys", (I < 10 ? "in0" : "in") + std::to_string(I)},
            {"units", A{}},
            {"readsReg", true},
            {"sub", 0}};
    for (const auto *Key : {"def", "implicit", "undef", "internal", "kill",
                            "dead", "debug", "earlyClobber"})
      Input[Key] = false;
    MI.getArray("operands")->push_back(std::move(Input));
  }
  auto &Exit = *Rows.back().getAsObject();
  Exit["mnemonic"] = InterfaceExit;
  for (const auto *Key : {"return", "terminator", "barrier"})
    Exit[Key] = true;
  Facts["interface"] = O(Interface);
  return {};
}

std::string bindInterface(Pair &P, const O &Interface) {
  for (auto *Side : {&P.old, &P.now})
    if (!removeTarget(*Side->getAsObject()))
      return "unexpected interface capture";
  if (auto Reason = Interface.getString("reason"))
    return Reason->str();
  auto Reason = bindSide(P.old, Interface);
  return Reason.empty() ? bindSide(P.now, Interface) : Reason;
}

void emitEntryContract(raw_ostream &S, const A &Widths) {
  S << "def entryContract : GMIR.EntryContract := ⟨[";
  for (auto [I, Width] : llvm::enumerate(Widths))
    S << (I ? ",(" : "(") << Width << "," << 1048576 + I << ")";
  S << "]⟩\n";
}

InputPremise inputPremise(const O &Binding, StringRef Contract, bool Entries) {
  const auto *Pointers = Binding.getObject("notNull");
  std::string Name = Pointers ? "notNull_" : "";
  Name += Entries ? "of_entryRegs _" : "of_values";
  InputPremise Result{("GMIR.EntryContract.Holds " + Contract).str(),
                      "GMIR.EntryContract." + Name + " (by decide +kernel)",
                      ""};
  if (!Pointers)
    return Result;
  std::string Premise;
  raw_string_ostream OS(Premise);
  OS << "⟨." << str(*Pointers, "units") << ", [";
  // The premise always has the offset 0.
  interleaveComma(array(*Pointers, "offsets"), OS,
                  [&](const V &K) { OS << *K.getAsString(); });
  OS << "]⟩";
  Result.Holds =
      ("GMIR.EntryContract.HoldsNotNull " + Contract + " " + Premise).str();
  Result.Evidence += " (by decide +kernel)";
  Result.Query = " (pointers := some " + Premise + ")";
  return Result;
}

// The same function claim with the premise that each live-in is defined. The
// claims of these other forms have no place for a premise.
std::optional<O> assumeEntryPolicy(const O &Binding) {
  if (!Binding.get("programs") || Binding.get("interface") ||
      Binding.get("wave") || Binding.get("selected") ||
      Binding.getObject("slice") || Binding.get("opaque") ||
      Binding.get("ranged") || selectsSource(Binding) ||
      Binding.get("registry") || Binding.get("wordSym") ||
      Binding.get("undeclaredBits") ||
      array(object(Binding, "dag"), "inputs").empty())
    return {};
  O Result = Binding;
  for (const auto *Key : {"dag", "reverseDag"})
    if (auto *Dag = Result.getObject(Key)) {
      const auto &Widths = array(*Dag, "inputs");
      V Guard = nullptr;
      for (unsigned I = Widths.size(); I--;) {
        V Atom = A{"defined", Widths[I], I};
        Guard = Guard.getAsArray() ? V(A{"and", Atom, Guard}) : Atom;
      }
      (*Dag)["guard"] = std::move(Guard);
    }
  return Result;
}

// Link the complete instruction lists to the rule. The theorem in Lean is an
// equivalence, so one statement serves a proof and a refutation.
void linkInterface(raw_ostream &S, const A &Programs, const A &Inputs,
                   bool Refute, bool Division, bool Physical) {
  const auto &Old = obj(Programs[0]), &New = obj(Programs[1]);
  A Results;
  if (const auto *List = Old.getArray("observations")) {
    require(New.getArray("observations") && *List == array(New, "observations"),
            "different interface results");
    Results = *List;
  } else {
    require(!New.get("observations"), "different interface results");
    for (const auto *Key : {"width", "location"})
      require(field(Old, Key) == field(New, Key),
              "different interface results");
    Results.push_back(A{field(Old, "width"), field(Old, "location")});
  }
  S << "\nopen RegionCore\n";
  emitProgram(S, "beforeP", Old);
  emitProgram(S, "afterP", New);
  S << R"(def beforeInsts := (beforeP.blocks[0]'(by decide)).insts
def afterInsts := (afterP.blocks[0]'(by decide)).insts
def results : List (Nat × Nat) := [)";
  llvm::interleaveComma(Results, S, [&](const V &Result) {
    S << "(" << arr(Result)[0] << "," << arr(Result)[1] << ")";
  });
  S << "]\ndef widths : List Nat := [";
  llvm::interleaveComma(Inputs, S, [&](const V &Width) { S << Width; });
  S << "]\ntheorem link : ";
  if (Division)
    S << "guardRule (trapConds beforeInsts entrySym) (trapConds afterInsts "
         "entrySym)\n    (";
  S << "interfaceRule beforeInsts afterInsts widths rewrite.guard results"
    << (Division ? ")" : "") << " = rewrite := rfl\n"
    << "theorem meaning : beforeP.RefinesOn afterP rewrite.guard.Entry ↔ "
       "rewrite.Valid := by\n  rw [← link]\n  exact Program."
    << (Division ? "interfaceTraps_iff" : "interface_iff")
    << " (A := beforeInsts) (B := afterInsts) (tag := \""
    << str(Old, "terminal") << "\") (obs := results)"
    << (Division ? "" : " rfl rfl");
  if (Physical) {
    // The guard of the rule is only a consequence of the entry contract.
    require(!Refute, "expected a proof under the entry contract");
    S << "\n";
    emitEntryContract(S, Inputs);
    S << R"(theorem programVerified : beforeP.RefinesOn afterP (GMIR.EntryContract.Holds entryContract) :=
  (meaning.mpr verified).under_contract (by decide +kernel)
)";
    return;
  }
  S << "\ntheorem programVerified : " << (Refute ? "¬" : "")
    << "beforeP.RefinesOn afterP rewrite.guard.Entry := "
    << (Refute ? "fun h => verified (meaning.mp h)" : "meaning.mpr verified")
    << "\n";
}

// The lanes of a type in the form that a rewrite reports.
static IntegerShape interfaceShape(StringRef Type) {
  if (Type == "p0")
    return {1, 64};
  if (Type.ends_with(" x p0>")) {
    unsigned Count = 0;
    require(!Type.drop_front().split(' ').first.getAsInteger(10, Count),
            "pointer lanes");
    return {Count, 64};
  }
  return integerShape(Type);
}

// Use the path of "gmir diff --interface" for a rewrite. The structural
// analysis aligns two functions for a report. No interface claim depends on
// it, because each claim states the complete instruction lists. An empty
// analysis therefore gives the same claim on a machine without that tool.
O bindRewriteFunctions(const Options &Opt, StringRef Text, bool Reverse) {
  auto Form = rewriteFunctions(Text);
  if (!Form.Declined.empty())
    return O{{"declined", Form.Declined}};
  Options Job = Opt;
  Job.command = "diff";
  Job.replay = false;
  Job.tmp = Opt.tmp / "functions";
  Job.out = Job.tmp / "pair";
  require(std::filesystem::create_directories(Job.out), "function workspace");
  Job.source = Job.tmp / "old.mir";
  Job.other = Job.tmp / "new.mir";
  Job.Interface = Job.tmp / "interface.txt";
  save(Job.source, Form.Sides[0]);
  save(Job.other, Form.Sides[1]);
  save(Job.Interface, Form.Interface);
  auto Interface = parseInterface(Job, Form.Interface);
  if (auto Reason = Interface.getString("reason"))
    return O{{"reason", Reason->str()}};
  Interface.erase("lines");
  // The driver wrote the interface, so a difference is a defect of the driver
  // and not a property of the file.
  if (field(Interface, "guard") != Form.Guard)
    return O{{"error", "the interface and the rewrite have different facts"}};
  O Failure;
  auto Request = request(Job);
  auto Captured = capture(Job, obj(Request), Failure);
  require(Failure.empty() && Captured.pairs.size() == 1,
          "expected one function pair");
  auto &P = Captured.pairs.front();
  auto Reason = bindInterface(P, Interface);
  if (!Reason.empty())
    return O{{"reason", Reason}};
  const O Analysis{{"context", A{}},
                   {"gaps", A{}},
                   {"joints", A{}},
                   {"ports", A{}},
                   {"regions", A{}}};
  O Location;
  auto Bind = [&](const V &Old, const V &New) {
    return bindGMIR({P.identity, Old, New}, Analysis, Location, "auto",
                    /*ComposeRegions=*/false);
  };
  auto Binding = Bind(P.old, P.now);
  if (Reverse) {
    if (obj(Binding).getArray("effects") &&
        !needsReverseBinding(obj(Binding)) && !selectsSource(obj(Binding)))
      reverseEffects(*Binding.getAsObject());
    else
      Binding = Bind(P.now, P.old);
  }
  // The reader of a rewrite refuses such a flag, so this is a second check.
  if (auto Flag = obj(Binding).getString("ignoredFlag"))
    return O{{"reason", ("unsupported flag " + *Flag).str()}};
  // The certificate of a rewrite has one program pair.
  if (obj(Binding).get("undefinedUses"))
    return O{{"reason", "the LLVM readings of an undefined value differ: " +
                            str(obj(Binding), "undefinedUses")}};
  O Result{{"inputs", field(Interface, "names")},
           {"guard", field(Interface, "guard")},
           {"interfaceTarget", interfaceTarget()}};
  A Inputs, Outputs, Widths, Results, PointerInputs, PointerOutputs;
  bool Vector = false;
  auto Lanes = [&](const V &Item, A &List, A &Pointers, const V &Name) {
    auto Type = *Item.getAsString();
    auto Shape = interfaceShape(Type);
    Vector |= Shape.Count > 1;
    if (Type.contains("p0"))
      Pointers.push_back(Name);
    for (unsigned K = 0; K < Shape.Count; ++K)
      List.push_back(Shape.Width);
    return Shape;
  };
  for (auto [Name, Type] :
       llvm::zip_equal(array(Interface, "names"), array(Interface, "inputs"))) {
    auto Shape = Lanes(Type, Widths, PointerInputs, Name);
    Inputs.push_back(A{Name, Shape.Count, Shape.Width});
  }
  for (const auto &Type : array(Interface, "results")) {
    auto Shape = Lanes(Type, Results, PointerOutputs, Outputs.size());
    Outputs.push_back(A{Shape.Count, Shape.Width});
  }
  bool Pointer = !PointerInputs.empty() || !PointerOutputs.empty();
  if (Vector || Pointer) {
    O Layout{{"inputs", std::move(Inputs)}, {"outputs", std::move(Outputs)}};
    if (Pointer) {
      Layout["pointer_inputs"] = std::move(PointerInputs);
      Layout["pointer_outputs"] = std::move(PointerOutputs);
    }
    Result["layout"] = std::move(Layout);
  }
  Result["widths"] = std::move(Widths);
  Result["results"] = std::move(Results);
  Result["binding"] = std::move(Binding);
  return Result;
}
} // namespace mir
