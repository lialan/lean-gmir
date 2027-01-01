#include "Binding.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/TargetOpcodes.h"
#include "llvm/TargetParser/Triple.h"
// A pointer that a function loads and does not use as an address is a value:
// the bits that the data layout gives to its address space. An integral pointer
// is equal to the integer of these bits. This file gives such registers the
// integer type, so the memory models see only integers and real addresses.
namespace mir {
namespace {
struct PointerType {
  unsigned Space, Width, Lanes;
  std::string integer() const {
    auto Element = "s" + std::to_string(Width);
    return Lanes == 1 ? Element
                      : "<" + std::to_string(Lanes) + " x " + Element + ">";
  }
};

class PointerValues {
  const O &Facts;
  std::map<unsigned, std::string> Types;
  std::map<unsigned, PointerType> Pointers;
  std::set<unsigned> Values;

  // An integer register with the lanes and the width of the pointer.
  bool isInteger(const O &Op, const PointerType &Pointer) const {
    auto Reg = Op.getInteger("vreg");
    if (!Reg || Pointers.count(*Reg))
      return false;
    StringRef Element = Types.at(*Reg);
    if (Element.starts_with("<"))
      Element = Element.split(" x ").second;
    auto Shape = integerShape(Types.at(*Reg));
    return (Element.starts_with("s") || Element.starts_with("i")) &&
           Shape.Count == Pointer.Lanes && Shape.Width == Pointer.Width;
  }

  static bool isPlain(const O &Mem) {
    return num(Mem, "flags") == MachineMemOperand::MOLoad &&
           !num(Mem, "success") && !num(Mem, "failure");
  }

  static bool isAddress(const O &MI, unsigned I) {
    return str(MI, "mnemonic") == "G_LOAD" && I == 1;
  }

  // An instruction that ends the function and observes its operands.
  static bool isExit(const O &MI) {
    auto Op = str(MI, "mnemonic");
    return Op == "S_ENDPGM" || Op == "SI_RETURN" || Op == "SI_RETURN_TO_EPILOG";
  }

  // Does the operand `I` only move the bits of its pointer?
  bool movesBits(const O &MI, unsigned I) const {
    const auto &Ops = array(MI, "operands");
    const auto &Pointer = Pointers.at(num(obj(Ops[I]), "vreg"));
    auto Op = str(MI, "mnemonic");
    if (num(MI, "flags"))
      return false;
    if (Op == "G_LOAD") {
      const auto &Mem = array(MI, "memory");
      return Ops.size() == 2 && Mem.size() == 1 && isPlain(obj(Mem[0])) &&
             obj(Mem[0]).getString("llt") ==
                 StringRef(Types.at(num(obj(Ops[0]), "vreg")));
    }
    // A conversion to another width would also resize the value.
    if (Op == "G_INTTOPTR" || Op == "G_PTRTOINT")
      return Ops.size() == 2 && I == (Op == "G_PTRTOINT") &&
             isInteger(obj(Ops[1 - I]), Pointer);
    if (Op == "G_BITCAST") {
      auto Other =
          Ops.size() == 2 ? obj(Ops[1 - I]).getInteger("vreg") : std::nullopt;
      return Other && !Pointers.count(*Other);
    }
    // A pointer from a physical register can also be an address.
    if (Op == "COPY")
      return Ops.size() == 2 && !obj(Ops[1]).get("phys");
    return Op == "G_MERGE_VALUES" || Op == "G_UNMERGE_VALUES" ||
           Op == "G_BUILD_VECTOR" || Op == "G_CONCAT_VECTORS" ||
           (Op == "G_EXTRACT_VECTOR_ELT" && I < 2);
  }

  // Remove each pointer that an instruction uses in another way. An instruction
  // that only moves bits needs all its pointers in one address space.
  bool removeOthers(const O &MI) {
    if (isExit(MI))
      return false;
    std::vector<unsigned> Used;
    bool Moves = true;
    for (auto [I, Arg] : llvm::enumerate(array(MI, "operands"))) {
      auto Reg = obj(Arg).getInteger("vreg");
      if (!Reg || !Pointers.count(*Reg))
        continue;
      if (isAddress(MI, I)) {
        if (Values.erase(*Reg))
          return true;
        continue;
      }
      Used.push_back(*Reg);
      Moves &= Values.count(*Reg) && movesBits(MI, I) &&
               Pointers.at(*Reg).Space == Pointers.at(Used[0]).Space;
    }
    bool Removed = false;
    for (unsigned Reg : Used)
      Removed |= !Moves && Values.erase(Reg);
    return Removed;
  }

public:
  explicit PointerValues(const O &Function) : Facts(Function) {
    for (const auto &Row : array(Facts, "vregs")) {
      const auto &Reg = obj(Row);
      unsigned ID = num(Reg, "vreg");
      Types[ID] = Reg.getString("llt").value_or("").str();
      const auto *Info = Reg.getObject("pointer");
      if (!Info)
        continue;
      PointerType Type{unsigned(num(*Info, "addressSpace")),
                       unsigned(num(*Info, "width")),
                       unsigned(Info->get("lanes") ? num(*Info, "lanes") : 1)};
      Pointers.emplace(ID, Type);
      if (flag(*Info, "integral") && num(*Info, "layoutWidth") == Type.Width &&
          (Type.Width == 32 || Type.Width == 64) && Type.Lanes <= 64 &&
          field(Reg, "class") == V(nullptr) && field(Reg, "bank") == V(nullptr))
        Values.insert(ID);
    }
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const auto &Row : array(Facts, "mi"))
        Changed |= removeOthers(obj(Row));
    }
  }

  bool hasLoad() const {
    return llvm::any_of(array(Facts, "mi"), [&](const V &Row) {
      const auto &Ops = array(obj(Row), "operands");
      if (str(obj(Row), "mnemonic") != "G_LOAD")
        return false;
      auto Reg = obj(Ops[0]).getInteger("vreg");
      return Reg && Values.count(*Reg);
    });
  }

  // The address space of each pointer that leaves the function, and -1 for
  // another type. A virtual register has the number of its operand.
  std::map<std::string, int> observed() const {
    std::map<std::string, int> Result;
    auto Add = [&](std::string Name, const O &Op) {
      if (auto Reg = Op.getInteger("vreg")) {
        auto It = Pointers.find(*Reg);
        Result[std::move(Name)] =
            It == Pointers.end() ? -1 : int(It->second.Space);
      }
    };
    for (const auto &Row : array(Facts, "mi")) {
      const auto &Ops = array(obj(Row), "operands");
      if (isExit(obj(Row)))
        for (auto [I, Op] : llvm::enumerate(Ops))
          Add(std::to_string(I), obj(Op));
      else if (str(obj(Row), "mnemonic") == "COPY" && Ops.size() == 2)
        if (auto Reg = obj(Ops[0]).getString("phys"))
          Add(Reg->str(), obj(Ops[1]));
    }
    return Result;
  }

  O retyped() const {
    O Result = Facts;
    for (auto &Row : *Result.getArray("vregs")) {
      auto &Reg = *Row.getAsObject();
      if (!Values.count(num(Reg, "vreg")))
        continue;
      Reg["llt"] = Pointers.at(num(Reg, "vreg")).integer();
      Reg.erase("pointer");
    }
    for (auto &Row : *Result.getArray("mi")) {
      auto &MI = *Row.getAsObject();
      auto Op = str(MI, "mnemonic");
      const auto &Ops = array(MI, "operands");
      for (auto [I, Arg] : llvm::enumerate(Ops)) {
        auto Reg = obj(Arg).getInteger("vreg");
        if (!Reg || !Values.count(*Reg))
          continue;
        const auto &Pointer = Pointers.at(*Reg);
        if (Op == "G_LOAD") {
          auto &Mem = *(*MI.getArray("memory"))[0].getAsObject();
          Mem["llt"] = Pointer.integer();
        } else if (Op == "G_INTTOPTR" || Op == "G_PTRTOINT" ||
                   (Op == "G_BITCAST" && isInteger(obj(Ops[1 - I]), Pointer))) {
          // The two types are equal now.
          MI["opcode"] = unsigned(TargetOpcode::COPY);
          MI["mnemonic"] = "COPY";
          MI["domain"] = "target-independent";
          break;
        }
      }
    }
    return Result;
  }
};
} // namespace

std::optional<ExpandedPair> selectPointerValues(const Pair &P,
                                                const O &Analysis) {
  const V *Endpoints[] = {&P.old, &P.now};
  std::optional<PointerValues> Sides[2];
  for (unsigned Side : {0u, 1u}) {
    const auto &Facts = object(obj(*Endpoints[Side]), "facts");
    if (Facts.get("interface") || !flag(Facts, "ssa") ||
        array(Facts, "blocks").size() != 1 ||
        !Triple(str(Facts, "triple")).isAMDGCN())
      return std::nullopt;
    Sides[Side].emplace(Facts);
  }
  if (!Sides[0]->hasLoad() && !Sides[1]->hasLoad())
    return std::nullopt;
  ExpandedPair Result{P, {}, {}, {}, {}, {}};
  // The integer type does not show the address space. A physical register has
  // no type, so one side can have an integer there.
  auto Old = Sides[0]->observed(), New = Sides[1]->observed();
  for (const auto &[Name, Space] : Old) {
    auto It = New.find(Name);
    bool Virtual = isDigit(Name[0]);
    if (It != New.end() && It->second != Space &&
        (Virtual || (Space >= 0 && It->second >= 0))) {
      Result.Unsupported = "the two sides have a result with another pointer "
                           "type";
      return Result;
    }
  }
  for (unsigned Side : {0u, 1u}) {
    V &Endpoint = Side ? Result.Pairing.now : Result.Pairing.old;
    auto Facts = Sides[Side]->retyped();
    for (unsigned I = 0; I < array(Facts, "mi").size(); ++I)
      Result.Origin[Side].push_back(I);
    (*Endpoint.getAsObject())["facts"] = std::move(Facts);
  }
  Result.Analysis = O{{"context", A{}},
                      {"joints", A{}},
                      {"ports", A{}},
                      {"regions", A{}},
                      {"gaps", A(array(Analysis, "gaps"))}};
  return Result;
}
} // namespace mir
