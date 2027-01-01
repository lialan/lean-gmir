#include "Diagnostic.h"
#include "Infra.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineOperand.h"
#include "llvm/CodeGen/TargetOpcodes.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/Support/Endian.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SHA256.h"
#include <cstdlib>
namespace mir {
void require(bool ok, const Twine &what) {
  if (!ok) {
    Diagnostic::reportError(what.str());
    std::exit(2);
  }
}
std::string sha(StringRef b) {
  SHA256 h;
  h.update(b);
  return toHex(h.final(), true);
}
std::string bytes(const V &v) {
  std::string s;
  raw_string_ostream out(s);
  out << v;
  return s;
}
std::string readFile(StringRef path) {
  auto b = MemoryBuffer::getFile(path);
  if (!b)
    require(false,
            Twine("cannot open ") + path + ": " + b.getError().message());
  require((*b)->getBufferSize() <= MaxFileBytes, "file too large");
  return (*b)->getBuffer().str();
}
V parse(StringRef Data, bool AllowTrailingNewlines, int MaxDepth) {
  int Depth = 0;
  bool Quoted = false, Escape = false;
  for (auto [Index, Ch] : llvm::enumerate(Data)) {
    if (Escape) {
      Escape = false;
      continue;
    }
    if (Quoted && Ch == '\\') {
      Escape = true;
      continue;
    }
    if (Ch == '"')
      Quoted = !Quoted;
    if (Quoted)
      continue;
    if (Ch == '{' || Ch == '[')
      ++Depth;
    if (Ch == '}' || Ch == ']')
      --Depth;
    if (Depth < 0)
      break;
    if (Depth > MaxDepth) {
      Diagnostic::locateJSON(Data, Index);
      require(false, "nesting");
    }
  }
  // Let LLVM diagnose earlier syntax errors even in an incomplete record.
  // The extra whitespace distinguishes consuming a bad final byte from
  // looking for the next token at EOF. Never include it in canonical data.
  auto Value =
      Depth || Quoted ? json::parse((Data + "\n").str()) : json::parse(Data);
  if (!Value) {
    // LLVM's ParseError exposes the byte offset only in its log message.
    std::string Message = toString(Value.takeError());
    auto Location = StringRef(Message).split("byte=").second;
    size_t Offset;
    if (Location.consumeInteger(10, Offset) || !Location.consume_front("]: "))
      require(false, Message);
    // Syntax errors usually follow next(), which consumes the offending
    // character. UTF-8 validation and trailing input point at it directly.
    if (Location == "Invalid \\u escape sequence") {
      // LLVM reads all four digits before checking them.
      auto Start =
          Data.take_front(Offset).find("\\u", Offset > 6 ? Offset - 6 : 0);
      if (Start != StringRef::npos) {
        Offset = Start + 2;
        while (Offset < Data.size() && isHexDigit(Data[Offset]))
          ++Offset;
      }
    } else if (Offset && Location != "Invalid UTF-8 sequence" &&
               Location != "Text after end of document" &&
               Location != "Unexpected EOF") {
      --Offset;
    }
    Diagnostic::locateJSON(Data, Offset);
    require(false, Location);
  }
  // Capture and derived files have one canonical spelling. This rejects
  // duplicate keys, alternate integer encodings and reordered documents.
  // Keep file terminators in the input until LLVM has located any errors.
  if (AllowTrailingNewlines)
    Data = Data.rtrim("\n");
  std::string Canonical = bytes(*Value);
  if (Canonical != Data) {
    auto Difference = llvm::mismatch(Data, Canonical);
    Diagnostic::locateJSON(Data, Difference.first - Data.begin());
    require(false, "noncanonical record");
  }
  return std::move(*Value);
}
const O &obj(const V &v) {
  require(v.getAsObject(), "object");
  return *v.getAsObject();
}
const A &arr(const V &v) {
  require(v.getAsArray(), "array");
  return *v.getAsArray();
}
const V &field(const O &o, StringRef k) {
  auto *p = o.get(k);
  require(p, Twine("missing ") + k);
  return *p;
}
const O &object(const O &Object, StringRef Key) {
  auto *Value = field(Object, Key).getAsObject();
  require(Value, Twine("expected object for ") + Key);
  return *Value;
}
const A &array(const O &Object, StringRef Key) {
  auto *Value = field(Object, Key).getAsArray();
  require(Value, Twine("expected array for ") + Key);
  return *Value;
}
std::string str(const O &Object, StringRef Key) {
  auto Value = field(Object, Key).getAsString();
  require(Value.has_value(), Twine("expected string for ") + Key);
  return Value->str();
}
unsigned integer(const V &v) {
  auto n = v.getAsInteger();
  require(n && *n >= 0 && uint64_t(*n) <= UINT32_MAX, "expected u32");
  return *n;
}
unsigned num(const O &o, StringRef k) { return integer(field(o, k)); }
bool flag(const O &o, StringRef k) {
  auto p = o.getBoolean(k);
  require(bool(p), k);
  return *p;
}
// Check the operand roles against the captured instruction before they
// are used as indices. Unsupported modes have an explicit null entry.
static void checkAddressMode(const O &MI) {
  if (!flag(MI, "load") && !flag(MI, "store")) {
    require(!MI.get("addressMode"), "unexpected address mode");
    return;
  }
  const auto &Entry = field(MI, "addressMode");
  if (Entry == nullptr)
    return;
  const auto &Mode = obj(Entry);
  const auto &Args = array(MI, "operands");
  unsigned Base = num(Mode, "base"), Value = num(Mode, "value");
  bool X86 = Args.size() == 6;
  bool Store = flag(MI, "store");
  unsigned Width = num(Mode, "bytes");
  require(MI.getString("domain") == "target" && !flag(MI, "pseudo") &&
              !flag(MI, "bundlePred") && !flag(MI, "bundleSucc") &&
              flag(MI, "load") != Store && Width &&
              (X86 || Args.size() == 3 || Args.size() == 5) &&
              Base == (X86 && Store ? 0u : 1u) &&
              Value == (X86 && Store ? 5u : 0u) && obj(Args[Base]).get("def") &&
              obj(Args[Value]).get("def"),
          "address operands");
  if (Args.size() == 5) {
    require(
        Mode.size() == 6 && num(Mode, "index") == 2 &&
            obj(Args[2]).get("def") &&
            obj(Args[3]).getString("imm") == (flag(Mode, "sign") ? "1" : "0") &&
            obj(Args[4]).getString("imm") == (flag(Mode, "scale") ? "1" : "0"),
        "indexed address");
    return;
  }
  if (X86)
    require(obj(Args[Base + 1]).getString("imm") == "1" &&
                flag(obj(Args[Base + 2]), "noreg") &&
                flag(obj(Args[Base + 4]), "noreg"),
            "address tuple");
  int64_t Imm, Offset;
  unsigned Unit = num(Mode, "unit");
  require(Mode.size() == 5 && Unit && (!X86 || Unit == 1) &&
              !StringRef(str(Mode, "offset")).getAsInteger(10, Offset) &&
              !StringRef(str(obj(Args[X86 ? Base + 3 : 2]), "imm"))
                   .getAsInteger(10, Imm) &&
              Offset % Unit == 0 && Offset / Unit == Imm,
          "address displacement");
}

static void checkSymbolOperands(const O &MI) {
  unsigned Opcode = num(MI, "opcode");
  bool Assembly =
      Opcode == TargetOpcode::INLINEASM || Opcode == TargetOpcode::INLINEASM_BR;
  if (!Assembly && !flag(MI, "call"))
    return;
  const auto &Ops = array(MI, "operands");
  if (Assembly) {
    require(Ops.size() >= InlineAsm::MIOp_FirstOperand &&
                num(obj(Ops[InlineAsm::MIOp_AsmString]), "kind") ==
                    MachineOperand::MO_ExternalSymbol,
            "inline assembly template");
    const auto &Info = obj(Ops[InlineAsm::MIOp_ExtraInfo]);
    unsigned Flags;
    require(num(Info, "kind") == MachineOperand::MO_Immediate &&
                !StringRef(str(Info, "imm")).getAsInteger(10, Flags) &&
                (!(Flags & InlineAsm::Extra_MayLoad) || flag(MI, "load")) &&
                (!(Flags & InlineAsm::Extra_MayStore) || flag(MI, "store")) &&
                (!(Flags & InlineAsm::Extra_HasSideEffects) ||
                 flag(MI, "sideEffects")),
            "inline assembly flags");
  }
  for (const auto &Arg : Ops) {
    const auto &Op = obj(Arg);
    unsigned Kind = num(Op, "kind");
    bool Global = Kind == MachineOperand::MO_GlobalAddress;
    if (Kind != MachineOperand::MO_ExternalSymbol &&
        (!Global || Op.get("detail"))) {
      require(!Op.get("symbolHex") && !Op.get("globalHex"),
              "unexpected symbol operand");
      continue;
    }
    auto Name = str(Op, Global ? "globalHex" : "symbolHex");
    int64_t Offset;
    require(Op.size() == (Global ? 6u : 5u) && (!Global || !Name.empty()) &&
                !(Name.size() % 2) && llvm::all_of(Name, isHexDigit) &&
                !StringRef(str(Op, "offset")).getAsInteger(10, Offset),
            "symbol operand");
    num(Op, "targetFlags");
    if (Global)
      num(Op, "addressSpace");
  }
}

unsigned snapshotVersion(const O &Facts) {
  StringRef Version = Facts.getString("format").value_or("");
  unsigned Number;
  require(Version.consume_front("MachineSnapshot/v") &&
              !Version.starts_with("0") && !Version.getAsInteger(10, Number) &&
              Number >= 1 && Number <= 22,
          "snapshot version");
  return Number;
}

static void checkSnapshot(const O &S) {
  const auto &Facts = object(S, "facts");
  unsigned Version = snapshotVersion(Facts);
  if (Version >= 19)
    str(Facts, "fileLayout");
  for (const auto &Entry : array(Facts, "vregs")) {
    const auto &Reg = obj(Entry);
    auto Type = Reg.getString("llt").value_or("");
    bool Vector = Version >= 11 && Type.starts_with("<") &&
                  !Type.starts_with("<vscale x ") && Type.contains(" x p");
    if (Version < 10 || (!Type.starts_with("p") && !Vector)) {
      require(!Reg.get("pointer"), "unexpected pointer facts");
      continue;
    }
    const auto &Ptr = object(Reg, "pointer");
    std::string Expected = "p" + std::to_string(num(Ptr, "addressSpace"));
    if (Vector) {
      unsigned Count = num(Ptr, "lanes");
      require(Count, "pointer vector length");
      Expected = "<" + std::to_string(Count) + " x " + Expected + ">";
    }
    if (Version >= 12)
      require(num(Ptr, "indexWidth") &&
                  num(Ptr, "indexWidth") <= num(Ptr, "layoutWidth"),
              "pointer index width");
    require(Ptr.size() == 4 + unsigned(Vector) + unsigned(Version >= 12) &&
                Type == Expected && num(Ptr, "width") &&
                num(Ptr, "layoutWidth"),
            "pointer LLT");
    flag(Ptr, "integral");
  }
  bool Masks = Version >= 9;
  bool Symbols = Version >= 8;
  if (Symbols) {
    unsigned Setup = num(Facts, "callFrameSetup");
    unsigned Destroy = num(Facts, "callFrameDestroy");
    require(Setup != Destroy || Setup == UINT32_MAX, "call frame opcodes");
  }
  bool Address = Version >= 7;
  bool Deadness = Version >= 6;
  bool WaveMode = Version >= 5;
  if (Deadness)
    for (const auto &MI : array(Facts, "mi")) {
      flag(obj(MI), "wouldBeTriviallyDead");
      if (Symbols)
        checkSymbolOperands(obj(MI));
      if (Address)
        checkAddressMode(obj(MI));
    }
  bool Preload = Version >= 4;
  if (Version >= 3) {
    const auto &Target = field(Facts, "amdgpu");
    if (Target != V(nullptr)) {
      const auto &GPU = obj(Target);
      if (Version >= 15)
        flag(GPU, "dx10Clamp");
      if (Version >= 13) {
        flag(GPU, "ieee");
        for (auto *Key :
             {"fp32Input", "fp32Output", "fp64FP16Input", "fp64FP16Output"}) {
          auto Name = str(GPU, Key);
          require(!Name.empty() &&
                      denormalModeKindName(
                          parseDenormalFPAttributeComponent(Name)) == Name,
                  "AMDGPU denormal mode");
        }
      }
      if (WaveMode) {
        flag(GPU, "wholeWave");
        flag(GPU, "initWholeWave");
      }
      if (Preload) {
        const auto &X = field(GPU, "workitemX");
        if (X != V(nullptr)) {
          str(obj(X), "reg");
          num(obj(X), "mask");
          num(obj(X), "max");
        }
      }
      num(GPU, "waveSize");
      if (Version >= 22)
        num(GPU, "constant32High");
      num(GPU, "ldsSize");
      num(GPU, "ldsLimit");
      str(GPU, "dynamicAlign");
      for (const auto *Key : {"localGlobals", "ldsAttribute", "immediateSize"})
        flag(GPU, Key);
    }
    for (const auto &MI : array(Facts, "mi"))
      for (const auto &Arg : array(obj(MI), "operands")) {
        const auto &Op = obj(Arg);
        if (Version >= 14 && num(Op, "kind") == MachineOperand::MO_FPImmediate)
          require(!str(Op, "fpFormat").empty(), "floating immediate format");
        else
          require(!Op.get("fpFormat"), "unexpected floating immediate format");
        if (Masks && num(Op, "kind") == MachineOperand::MO_ShuffleMask) {
          const auto &Mask = array(Op, "shuffleMask");
          require(Op.size() == 4 && !Mask.empty(), "shuffle mask operand");
          num(Op, "targetFlags");
          for (const auto &Lane : Mask) {
            auto Index = Lane.getAsInteger();
            require(Index && *Index >= -1 && *Index <= INT32_MAX,
                    "shuffle mask index");
          }
        } else {
          require(!Op.get("shuffleMask"), "unexpected shuffle mask");
        }
        if (num(Op, "kind") == MachineOperand::MO_IntrinsicID)
          require(num(Op, "intrinsicID") && !str(Op, "intrinsic").empty(),
                  "intrinsic identity");
        else
          require(!Op.get("intrinsicID") && !Op.get("intrinsic"),
                  "unexpected intrinsic identity");
      }
  }
  if (Version >= 2)
    for (auto &MI : array(Facts, "mi"))
      for (auto &Mem : array(obj(MI), "memory")) {
        const auto &Type = field(obj(Mem), "llt");
        require(Type == V(nullptr) || Type.getAsString(), "memory LLT");
      }
  if (Version >= 20) {
    const auto &Objects = array(Facts, "memoryObjects");
    for (const auto &Item : Objects)
      if (str(obj(Item), "kind") == "global") {
        auto Name = str(obj(Item), "name");
        require(!(Name.size() % 2) && llvm::all_of(Name, isHexDigit),
                "memory object name");
        flag(obj(Item), "constant");
        flag(obj(Item), "local");
      }
    for (const auto &MI : array(Facts, "mi"))
      for (const auto &Mem : array(obj(MI), "memory"))
        if (const auto *Object = obj(Mem).getObject("object"))
          require(str(*Object, "kind") != "ir" ||
                      num(*Object, "local") < Objects.size(),
                  "memory object number");
  }
  if (Version >= 21) {
    auto Position = [](const O &Item, StringRef Key) {
      return field(Item, Key) == V(nullptr) || num(Item, Key) < ~0u;
    };
    for (const auto &B : array(Facts, "blocks"))
      require(Position(obj(B), "irBlock"), "IR block");
    for (const auto &Item : array(Facts, "memoryObjects")) {
      const auto *Name = field(obj(Item), "value").getAsArray();
      require(field(obj(Item), "value") == V(nullptr) ||
                  (Name && Name->size() == 2 && (*Name)[1].getAsUINT64() &&
                   ((*Name)[0] == "argument" || (*Name)[0] == "instruction")),
              "IR value of a memory operand");
    }
  }
}
static V side(const O &Event) {
  const auto &Value = field(Event, "side");
  const O &Side = obj(Value);
  require(str(Side, "format") == "Side/v1", "side version");
  checkSnapshot(Side);
  require(!str(Side, "module").empty() && !str(Side, "mir").empty(),
          "raw material");
  return Value;
}
static void checkModule(const O &Snapshot) {
  const auto &Order = array(Snapshot, "order");
  const auto &Functions = object(Snapshot, "functions");
  require(str(Snapshot, "format") == "MachineModule/v1" &&
              Snapshot.size() == 4 && !str(Snapshot, "ir").empty() &&
              Order.size() == Functions.size(),
          "invalid machine module");
  std::set<StringRef> Names;
  // MMI can restart its numbering after parsing MIR. A newly outlined
  // function can therefore share a number with an imported function.
  for (const auto &Name : Order) {
    auto Key = Name.getAsString();
    require(Key && !Key->empty() && Names.insert(*Key).second,
            "invalid module function name");
    const auto &Function = object(Functions, *Key);
    num(Function, "number");
    require(Function.size() == 3 && !str(Function, "mir").empty(),
            "invalid module function");
    checkSnapshot(Function);
  }
}

Run decode(StringRef file) {
  Diagnostic Context("decode", "INVALID_RUN", file);
  auto data = readFile(file);
  StringRef rest(data);
  Run r;
  r.digest = sha(data);
  std::vector<V> stack;
  std::optional<V> ModuleEntry;
  std::map<std::string, unsigned> counts;
  unsigned seq = 0;
  bool end = false;
  SmallVector<StringRef> passes;
  std::string spec;
  std::map<std::string, unsigned> matched;
  std::map<std::pair<std::string, std::string>, unsigned> instances;
  while (!rest.empty()) {
    auto offset = data.size() - rest.size();
    Context.Fields["frame"] = seq + 1;
    Context.Fields["offset"] = offset;
    require(!end && rest.size() >= 4, "trailing bytes");
    unsigned n = support::endian::read32be(rest.data());
    rest = rest.drop_front(4);
    require(n && n <= 64 * 1024 * 1024 && rest.size() >= n, "frame length");
    auto val = parse(rest.take_front(n));
    rest = rest.drop_front(n);
    const auto &o = obj(val);
    require(num(o, "seq") == ++seq && seq <= 1000000, "sequence");
    auto phase = str(o, "phase");
    if (seq == 1) {
      require(phase == "begin" && str(o, "format") == "NativeRun/v1", "header");
      r.header = o;
      spec = str(o, "passes");
      StringRef(spec).split(passes, ',');
      require(!spec.empty() && !array(o, "argv").empty() && o.size() == 11 &&
                  !str(o, "input").empty() && !str(o, "cwd").empty(),
              "request");
      for (auto k : {"compiler", "adapter", "inputHash"})
        require(str(o, k).size() == 64, "identity");
      require(str(o, "pin").size() == 40, "pin");
      continue;
    }
    if (phase == "end") {
      require(o.size() == 4 && stack.empty() && !ModuleEntry &&
                  num(o, "frames") == seq - 1 &&
                  str(o, "digest") == sha(StringRef(data).take_front(offset)),
              "trailer mismatch");
      end = true;
      continue;
    }
    if (phase == "module-enter" || phase == "module-exit") {
      auto Selector = str(o, "id");
      bool Selected = is_contained(passes, StringRef(Selector));
      require(stack.empty() && str(o, "pm") == "legacy" && !Selector.empty() &&
                  o.size() == 4 + unsigned(Selected) &&
                  bool(o.get("module")) == Selected,
              "invalid module event");
      if (Selected)
        checkModule(object(o, "module"));
      O Meta{
          {"seq", seq}, {"phase", phase}, {"pm", "legacy"}, {"id", Selector}};
      r.timeline.push_back(std::move(Meta));
      if (phase == "module-enter") {
        require(!ModuleEntry, "nested module entry");
        ModuleEntry = std::move(val);
        continue;
      }
      require(ModuleEntry && str(obj(*ModuleEntry), "id") == Selector,
              "unpaired module exit");
      if (Selected) {
        O Identity{{"pm", "legacy"},
                   {"id", Selector},
                   {"invocation", num(obj(*ModuleEntry), "seq")},
                   {"exit", seq},
                   {"occurrence", matched[Selector]++}};
        r.Modules.push_back(
            {std::move(Identity),
             std::move(*ModuleEntry->getAsObject()->get("module")),
             std::move(*val.getAsObject()->get("module"))});
      }
      ModuleEntry.reset();
      continue;
    }
    auto pm = str(o, "pm"), fn = str(o, "fn"), id = str(o, "id"),
         canon = str(o, "canon");
    unsigned inv = num(o, "invocation"), occ = num(o, "occurrence"),
             parent = num(o, "parent");
    require(stack.size() < 4096, "event limit");
    O meta;
    for (auto k : {"seq", "phase", "invocation", "parent", "occurrence", "fn",
                   "id", "pm", "canon", "number"})
      meta[k] = field(o, k);
    bool HasModule = o.get("module") != nullptr;
    if (HasModule) {
      require(pm == "new" && fn.empty() && !num(o, "number") &&
                  (phase == "enter" || phase == "exit") &&
                  (is_contained(passes, StringRef(id)) ||
                   is_contained(passes, StringRef(canon))),
              "unexpected module snapshot");
      checkModule(object(o, "module"));
    }
    require(meta.size() + unsigned(o.get("side") != nullptr) +
                    unsigned(HasModule) ==
                o.size(),
            "unexpected event fields");
    r.timeline.push_back(std::move(meta));
    if (phase == "import") {
      require(pm == "file" && spec == "@import" && inv == seq && !parent &&
                  !occ && !id.size() && stack.empty(),
              "import identity");
      side(o);
      ++matched["@import"];
      r.imports.push_back(std::move(val));
      continue;
    }
    require(pm == "legacy" || pm == "new", "pass manager");
    bool take = !fn.empty() &&
                ((id != "" && is_contained(passes, StringRef(id))) ||
                 (canon != "" && is_contained(passes, StringRef(canon))));
    require(bool(o.get("side")) ==
                (take && (phase == "enter" || phase == "exit")),
            "missing or extra side");
    if (phase == "enter" || phase == "skip") {
      require(inv == seq && parent == (stack.empty() ? 0
                                                     : num(obj(stack.back()),
                                                           "invocation")),
              "nesting");
      if (phase == "skip") {
        require(!occ, "skip occurrence");
        r.skips.push_back(std::move(val));
        continue;
      }
      auto key = bytes(A{pm, num(o, "number"), fn, id});
      require(occ == counts[key]++, "occurrence");
      if (take)
        side(o);
      stack.push_back(std::move(val));
      continue;
    }
    require((phase == "exit" || phase == "invalidated") && !stack.empty(),
            "unexpected close");
    auto &a = obj(stack.back());
    for (auto k : {"pm", "fn", "number", "id", "canon", "invocation", "parent",
                   "occurrence"})
      require(field(a, k) == field(o, k), Twine("pair mismatch: ") + k);
    require(HasModule == bool(a.get("module")), "unpaired module snapshot");
    if (HasModule) {
      O Identity{{"pm", pm},          {"id", id},    {"canon", canon},
                 {"invocation", inv}, {"exit", seq}, {"occurrence", occ}};
      ++matched[id];
      if (id != canon && !canon.empty())
        ++matched[canon];
      r.Modules.push_back(
          {std::move(Identity),
           std::move(*stack.back().getAsObject()->get("module")),
           std::move(*val.getAsObject()->get("module"))});
    } else if (phase == "invalidated") {
      r.skips.push_back(val);
    } else if (take) {
      O identity = a;
      identity.erase("side");
      identity.erase("phase");
      identity["exit"] = seq;
      // Repeated selectors require that many invocations per participating
      // function. Counts from unrelated functions must never satisfy them.
      ++instances[{id, fn}];
      if (id != canon)
        ++instances[{canon, fn}];
      r.pairs.push_back({std::move(identity), side(a), side(o)});
    }
    stack.pop_back();
  }
  require(end, "missing end");
  for (auto &[key, count] : instances) {
    auto [it, first] = matched.emplace(key.first, count);
    if (!first)
      it->second = std::min(it->second, count);
  }
  std::map<std::string, unsigned> requested;
  for (auto key : passes) {
    require(!key.empty(), "empty selector");
    if (key != "@trace" && ++requested[key.str()] > matched[key.str()])
      r.missing.push_back(key.str());
  }
  return r;
}
void printMIRDump(raw_ostream &OS, const Run &Capture, bool Old) {
  if (!Capture.Modules.empty()) {
    require(Capture.Modules.size() == 1 && Capture.pairs.empty(),
            "ambiguous module dump");
    const auto &Entry = Capture.Modules.front();
    const auto &Snapshot = obj(Old ? Entry.old : Entry.now);
    OS << str(Snapshot, "ir");
    const auto &Functions = object(Snapshot, "functions");
    for (const auto &Name : array(Snapshot, "order"))
      OS << str(object(Functions, *Name.getAsString()), "mir");
    return;
  }
  std::string Module, Text;
  std::set<std::string> Names;
  for (const auto &P : Capture.pairs) {
    const auto &Side = obj(Old ? P.old : P.now);
    require(Names.insert(str(P.identity, "fn")).second, "multiple instances");
    if (Module.empty())
      Module = str(Side, "module");
    require(Module == str(Side, "module"), "multiple module versions");
    Text += str(Side, "mir");
  }
  OS << Module << Text;
}
Run supplied(StringRef left, StringRef right) {
  Run a = decode(left), b = decode(right), r;
  require(!a.imports.empty() && !b.imports.empty(), "missing imported sides");
  r.digest = sha(a.digest + b.digest);
  r.header =
      O{{"format", "ImportedPair/v1"}, {"left", a.digest}, {"right", b.digest}};
  std::map<std::string, const V *> after;
  for (auto &v : b.imports)
    require(after.emplace(str(obj(v), "fn"), &v).second,
            "duplicate new function");
  for (auto &v : a.imports) {
    auto name = str(obj(v), "fn");
    auto it = after.find(name);
    require(it != after.end(), "unpaired function " + name);
    r.pairs.push_back({O{{"fn", name}, {"pm", "file"}}, side(obj(v)),
                       side(obj(*it->second))});
    after.erase(it);
  }
  require(after.empty(), "unexpected new function");
  return r;
}
} // namespace mir
