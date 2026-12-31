//===- IRFacts.cpp - Facts of the LLVM IR part of a function --------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
//
// A machine function has a function of LLVM IR. That part can state a premise
// for the inputs, remove an observation, or give the compiler more freedom. A
// counterexample that ignores such a fact can be wrong. Each fact is open
// unless this file has a reason why it cannot make a counterexample wrong.
//
//===----------------------------------------------------------------------===//

#include "IRFacts.h"
#include "FloatFlow.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/PseudoSourceValue.h"
#include "llvm/IR/AutoUpgrade.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/AMDGPUAddrSpace.h"
#include "llvm/Support/Regex.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"
#include "llvm/TargetParser/Triple.h"

namespace mir {
namespace {
constexpr StringLiteral EndedMemory = "the private memory of an entry function";
constexpr StringLiteral UnwrittenMemory =
    "a load of private memory that the entry function did not write";

// The kernels and the shaders. Their private memory begins and ends with them.
bool isEntryConvention(CallingConv::ID Convention) {
  switch (Convention) {
  case CallingConv::AMDGPU_KERNEL:
  case CallingConv::SPIR_KERNEL:
  case CallingConv::AMDGPU_VS:
  case CallingConv::AMDGPU_LS:
  case CallingConv::AMDGPU_HS:
  case CallingConv::AMDGPU_ES:
  case CallingConv::AMDGPU_GS:
  case CallingConv::AMDGPU_PS:
  case CallingConv::AMDGPU_CS:
    return true;
  default:
    return false;
  }
}

// The width of a return register, or nothing if its name does not show it.
std::optional<unsigned> registerBits(StringRef Name, const Triple &Target) {
  unsigned Index;
  auto Numbered = [&](StringRef Prefix) {
    StringRef Rest = Name;
    return Rest.consume_front(Prefix) && !Rest.getAsInteger(10, Index);
  };
  if (Target.isAMDGPU()) {
    unsigned Words = Name.count("VGPR") + Name.count("SGPR");
    if (!Words)
      return std::nullopt;
    return Name.contains("_LO16") || Name.contains("_HI16") ? 16 : 32 * Words;
  }
  if (Target.isAArch64()) {
    const std::pair<const char *, unsigned> Widths[] = {
        {"W", 32}, {"X", 64}, {"B", 8},  {"H", 16},
        {"S", 32}, {"D", 64}, {"Q", 128}};
    for (const auto &Width : Widths)
      if (Numbered(Width.first))
        return Width.second;
    return std::nullopt;
  }
  if (!Target.isRISCV())
    return std::nullopt;
  if (Numbered("X"))
    return Target.isRISCV64() ? 64 : 32;
  const std::pair<const char *, unsigned> Suffixes[] = {
      {"_H", 16}, {"_W", 32}, {"_F", 32}, {"_D", 64}, {"_Q", 128}};
  for (const auto &Suffix : Suffixes)
    if (Name.consume_back(Suffix.first))
      return Numbered("X") || Numbered("F")
                 ? std::optional<unsigned>(Suffix.second)
                 : std::nullopt;
  return std::nullopt;
}

// The kind of the object that an access with an IR value points into, or an
// empty string for another access. An older snapshot does not have the objects.
std::string objectKind(const O &Facts, const O &Mem) {
  const auto *Object = Mem.getObject("object");
  if (!Object || str(*Object, "kind") != "ir")
    return "";
  const auto *Objects = Facts.getArray("memoryObjects");
  return Objects ? str(obj((*Objects)[num(*Object, "local")]), "kind")
                 : "not recorded";
}

// What the two bodies do. A fact about an effect that no body has is harmless.
struct BodyUse {
  bool Loads = false, Stores = false, Ordered = false, Calls = false,
       Loops = false, PrivateStores = false, UnwrittenLoads = false,
       UnwrittenAllocas = false, Traps = false, Undefined = false,
       Intrinsics = false, Blocks = false;
  std::set<std::string> Inputs;
  bool memory() const { return Loads || Stores; }
  // An undefined result is the only difference that needs the old result: no
  // other observation, trap or endless execution can differ. Each value is
  // defined or poison as a whole.
  bool onlyResult() const {
    return !memory() && !Calls && !Traps && !Blocks && !Undefined &&
           !Intrinsics;
  }
  bool reads(StringRef Register) const {
    return llvm::any_of(Inputs, [&](StringRef Input) {
      SmallVector<StringRef> Parts;
      Input.split(Parts, '_');
      return llvm::is_contained(Parts, Register);
    });
  }
  bool readsKind(StringRef Prefix) const {
    return llvm::any_of(
        Inputs, [&](StringRef Input) { return Input.starts_with(Prefix); });
  }
  void add(const O &Facts) {
    // The bytes behind each address register that the function wrote.
    std::map<uint64_t, uint64_t> Written;
    bool OneBlock = array(Facts, "blocks").size() == 1;
    Blocks |= !OneBlock;
    for (const auto &Row : array(Facts, "mi")) {
      const auto &MI = obj(Row);
      bool Return = flag(MI, "return");
      std::string Mnemonic = str(MI, "mnemonic");
      StringRef Name = Mnemonic;
      const auto &Operands = array(MI, "operands");
      Traps |= isDivision(Name) || isDivRem(Name);
      Intrinsics |= Name.starts_with("G_INTRINSIC") || Name == "INLINEASM";
      Undefined |= Name.ends_with("IMPLICIT_DEF") || Name == "G_ANYEXT";
      for (const auto &Op : Operands) {
        Undefined |= obj(Op).getBoolean("undef").value_or(false);
        if (const auto *Mask = obj(Op).getArray("shuffleMask"))
          Undefined |= llvm::any_of(*Mask, [](const V &Lane) {
            return Lane.getAsInteger().value_or(-1) < 0;
          });
      }
      // A plain access has the value and then the address.
      std::optional<int64_t> Address;
      if (Name == "G_STORE" || Name == "G_LOAD" || Name == "G_SEXTLOAD" ||
          Name == "G_ZEXTLOAD")
        Address = obj(Operands[1]).getInteger("vreg");
      Loads |= flag(MI, "load") && !Return;
      Stores |= flag(MI, "store") && !Return;
      Calls |= flag(MI, "call");
      for (const auto &V : array(MI, "memory")) {
        const auto &Mem = obj(V);
        unsigned Flags = num(Mem, "flags");
        Loads |= (Flags & MachineMemOperand::MOLoad) != 0;
        Stores |= (Flags & MachineMemOperand::MOStore) != 0;
        Ordered |=
            (Flags & MachineMemOperand::MOVolatile) || num(Mem, "success");
        bool Private = num(Mem, "addressSpace") == AMDGPUAS::PRIVATE_ADDRESS;
        bool Alloca = objectKind(Facts, Mem) == "alloca";
        if (!Private && !Alloca)
          continue;
        uint64_t Bytes = 0;
        bool Known = OneBlock && Address && Mem.getString("bytes") &&
                     !Mem.getString("bytes")->getAsInteger(10, Bytes);
        if ((Flags & MachineMemOperand::MOLoad) &&
            (!Known || Written[*Address] < Bytes)) {
          UnwrittenLoads |= Private;
          UnwrittenAllocas |= Alloca;
        }
        if (Flags & MachineMemOperand::MOStore) {
          PrivateStores |= Private;
          if (Known)
            Written[*Address] = std::max(Written[*Address], Bytes);
        }
      }
    }
    for (const auto &B : array(Facts, "blocks"))
      for (const auto &Input : array(obj(B), "live"))
        Inputs.insert(str(obj(Input), "reg"));
    // Each cycle has an edge to a block with the same or a smaller position.
    std::map<unsigned, unsigned> Position;
    const auto &Blocks = array(Facts, "blocks");
    for (const auto &B : Blocks)
      Position.emplace(num(obj(B), "bb"), Position.size());
    for (const auto &B : Blocks)
      for (const auto &Next : array(obj(B), "succ"))
        Loops |= Position.at(integer(Next)) <= Position.at(num(obj(B), "bb"));
  }
};

struct Reader {
  const Function &F;
  const BodyUse &Use;
  bool Interface;
  Triple Target;
  std::set<std::string> Open, Unlike;
  bool PrivateEnds = false;
  ResultFacts Result;

  // A named type can have a different body in the other module.
  static bool hasNamedType(Type *Ty) {
    if (auto *Struct = dyn_cast<StructType>(Ty); Struct && !Struct->isLiteral())
      return true;
    return llvm::any_of(Ty->subtypes(), hasNamedType);
  }
  void open(const std::string &Text, bool Complete = true) {
    Open.insert(Text);
    if (!Complete)
      Unlike.insert(Text);
  }
  void open(Attribute Attr, const std::string &Text) {
    auto *Ty = Attr.isTypeAttribute() ? Attr.getValueAsType() : nullptr;
    open(Text, !Ty || !hasNamedType(Ty));
  }

  // The bits of a value without the padding of a structure.
  uint64_t valueBits(Type *Ty) const {
    if (Ty->isStructTy() || Ty->isArrayTy()) {
      uint64_t Sum = 0, Count = Ty->isArrayTy() ? Ty->getArrayNumElements() : 1;
      for (Type *Part : Ty->subtypes())
        Sum += valueBits(Part);
      return Sum * Count;
    }
    return F.getDataLayout().getTypeSizeInBits(Ty).getKnownMinValue();
  }
  // The type fills its registers, and the return registers have no other bits.
  // A calling convention can put a small value of each type in a wider register
  // with any high bits. A register of an unknown width does not count as full.
  bool fillsReturn(const O &Facts) const {
    auto *Ty = F.getReturnType();
    if (!fillsRegisters(Ty))
      return false;
    if (Ty->isVoidTy() || isa<ScalableVectorType>(Ty))
      return true;
    for (const auto &Row : array(Facts, "mi")) {
      if (!flag(obj(Row), "return"))
        continue;
      uint64_t Bits = 0;
      for (const auto &V : array(obj(Row), "operands")) {
        const auto &Op = obj(V);
        if (!Op.getBoolean("implicit").value_or(false) || !Op.get("phys") ||
            Op.getBoolean("def").value_or(false))
          continue;
        auto Width = registerBits(str(Op, "phys"), Target);
        if (!Width)
          return false;
        Bits += *Width;
      }
      if (Bits > valueBits(Ty))
        return false;
    }
    return true;
  }

  // The value uses each bit of its registers.
  bool fillsRegisters(Type *Ty) const {
    if (Ty->isVoidTy() || Ty->isPointerTy() || isa<ScalableVectorType>(Ty))
      return true;
    if (Ty->isStructTy() || Ty->isArrayTy())
      return llvm::all_of(Ty->subtypes(),
                          [&](Type *Part) { return fillsRegisters(Part); });
    unsigned Bits = Ty->getPrimitiveSizeInBits().getFixedValue();
    if (auto *Vector = dyn_cast<FixedVectorType>(Ty)) {
      auto *Lane = Vector->getElementType();
      if (Lane->isPointerTy())
        return true;
      unsigned Width = Lane->getScalarSizeInBits();
      return Target.isAMDGPU()
                 ? Width % 32 == 0 || (Width == 16 && !(Bits % 32))
                 : Width >= 8 && Bits % 64 == 0 &&
                       isPowerOf2_32(Vector->getNumElements());
    }
    if (Target.isAMDGPU())
      return Bits % 32 == 0;
    // A floating-point value has its own register name for each width. A W
    // register is not the X register.
    return !Ty->isIntegerTy() || Bits % 64 == 0 ||
           (Bits == 32 && (Target.isAArch64() || Target.isRISCV32()));
  }
  // The value is in one register, which is defined or poison as a whole.
  bool oneRegister(Type *Ty) const {
    unsigned Limit = Target.isAMDGPU() || Target.isRISCV32() ? 32 : 64;
    if (auto *Ptr = dyn_cast<PointerType>(Ty))
      return F.getDataLayout().getPointerTypeSizeInBits(Ptr) <= Limit;
    return Ty->isVoidTy() ||
           (Ty->isIntegerTy() && Ty->getIntegerBitWidth() <= Limit);
  }

  bool harmlessArgument(Attribute Attr, Type *Ty) const {
    switch (Attr.getKindAsEnum()) {
    // The entry contract gives each physical live-in a defined value. An input
    // of a virtual interface can be poison.
    case Attribute::NoUndef:
      return !Interface;
    // These select the register, and the body names the register.
    case Attribute::InReg:
    case Attribute::NoExt:
      return true;
    // The body can free no object without a call, and it cannot unwind.
    case Attribute::NoFree:
    case Attribute::NoFreeObj:
    case Attribute::DeadOnUnwind:
      return !Use.Calls;
    // The bits above the type are not zero or sign bits. There are none here.
    case Attribute::ZExt:
    case Attribute::SExt:
      return fillsRegisters(Ty);
    case Attribute::Alignment:
      return Attr.getValueAsInt() == 1;
    case Attribute::DeadOnReturn:
      return !Use.Stores || Attr.getValueAsInt() == 0;
    case Attribute::NoAlias:
    case Attribute::ReadNone:
      return !Use.memory();
    case Attribute::ReadOnly:
    case Attribute::Writable:
      return !Use.Stores;
    case Attribute::WriteOnly:
      return !Use.Loads;
    default:
      return false;
    }
  }

  bool harmlessResult(Attribute Attr, Type *Ty) const {
    switch (Attr.getKindAsEnum()) {
    // An undefined or poison bit makes the behavior of the old side undefined.
    // A difference of one register needs an old result without poison.
    case Attribute::NoUndef:
      return oneRegister(Ty) && Use.onlyResult();
    // The caller can read the extended bits, so they are an observation.
    case Attribute::ZExt:
    case Attribute::SExt:
    case Attribute::InReg:
    case Attribute::NoExt:
      return true;
    default:
      return false;
    }
  }

  // State a fact of the result in the counterexample. A violation makes the
  // result poison, or the behavior of the old side undefined.
  bool stateResult(Attribute Attr, Type *Ty) {
    if (Attr.isStringAttribute())
      return false;
    auto Kind = Attr.getKindAsEnum();
    if (Kind == Attribute::NoUndef) {
      Result.Defined = true;
      return true;
    }
    if (!oneRegister(Ty) || Ty->isVoidTy())
      return false;
    unsigned Bits = Ty->isPointerTy()
                        ? F.getDataLayout().getPointerTypeSizeInBits(Ty)
                        : Ty->getIntegerBitWidth();
    if (Kind == Attribute::Range) {
      const auto &Range = Attr.getRange();
      if (Range.isEmptySet() || Range.isFullSet())
        return false;
      Result.Ranges.emplace_back(Range.getLower().getZExtValue(),
                                 Range.getUpper().getZExtValue());
    } else if (Kind == Attribute::NonNull) {
      // The null pointer of an address space is zero or has each bit set.
      Result.Ranges.emplace_back(1, maxUIntN(Bits));
    } else if (Kind == Attribute::Alignment) {
      Result.Align = Attr.getValueAsInt();
    } else {
      return false;
    }
    Result.Bits = Bits;
    return true;
  }

  // An execution without an end makes the behavior of the old side undefined.
  bool stateReturn(Attribute Attr) {
    if (Use.Calls || !(Attr.hasAttribute(Attribute::WillReturn) ||
                       Attr.hasAttribute(Attribute::MustProgress)))
      return false;
    Result.Returns = true;
    return true;
  }

  bool harmlessString(Attribute Attr) const {
    static const StringSet<> Names{
        // The machine facts have the target and the state of the function.
        "target-cpu", "target-features", "tune-cpu", "amdgpu-ieee",
        "amdgpu-dx10-clamp", "amdgpu-lds-size",
        // These control later passes, the frame or the resources.
        "frame-pointer", "stack-protector-buffer-size",
        "min-legal-vector-width", "no-jump-tables", "amdgpu-agpr-alloc",
        "amdgpu-num-sgpr", "amdgpu-num-vgpr", "amdgpu-waves-per-eu",
        "amdgpu-stack-objects", "amdgpu-calls", "amdgpu-memory-bound",
        "amdgpu-wave-limiter", "uniform-work-group-size",
        // The model does not observe the exception flags.
        "no-trapping-math"};
    StringRef Name = Attr.getKindAsString();
    // The body names each register that it reads.
    if (Name.starts_with("amdgpu-no-"))
      return true;
    // These limit the numbers in some input registers. The intrinsic for a
    // workitem number needs the complete range (Binding.cpp).
    bool Entry = isEntryConvention(F.getCallingConv());
    if (Name == "amdgpu-flat-work-group-size") {
      auto [Low, High] = Attr.getValueAsString().split(',');
      unsigned Least, Most;
      if (!Low.trim().getAsInteger(10, Least) &&
          !High.trim().getAsInteger(10, Most) && Least <= 1 && Most >= 1024)
        return true;
      return Entry ? !Use.reads("VGPR0") && !Use.reads("VGPR1") &&
                         !Use.reads("VGPR2")
                   : !Use.reads("VGPR31");
    }
    if (Name == "amdgpu-max-num-workgroups")
      return !Use.Intrinsics && !Use.readsKind("TTMP") &&
             (Entry ? !Use.readsKind("SGPR")
                    : !Use.reads("SGPR12") && !Use.reads("SGPR13") &&
                          !Use.reads("SGPR14"));
    // A permission for all operations is a fact only if it is on.
    if (Name.ends_with("-fp-math") || Name == "less-precise-fpmad")
      return Name != "denormal-fp-math" && Attr.getValueAsString() == "false";
    // The parser keeps the old names of the denormal mode as a typed attribute.
    return Names.contains(Name);
  }

  bool harmlessMemory(MemoryEffects Effects) const {
    for (auto Where : MemoryEffects::locations()) {
      if (Where == IRMemLocation::InaccessibleMem)
        continue;
      auto Allowed = Effects.getModRef(Where);
      if ((Use.Loads && !isRefSet(Allowed)) ||
          (Use.Stores && !isModSet(Allowed)))
        return false;
    }
    return true;
  }

  bool harmlessFunction(Attribute Attr) const {
    if (Attr.isStringAttribute())
      return harmlessString(Attr);
    switch (Attr.getKindAsEnum()) {
    // These control the inliner, the scheduler, the size or the frame.
    case Attribute::AlwaysInline:
    case Attribute::NoInline:
    case Attribute::InlineHint:
    case Attribute::OptimizeNone:
    case Attribute::OptimizeForSize:
    case Attribute::MinSize:
    case Attribute::Cold:
    case Attribute::Hot:
    case Attribute::NoOutline:
    case Attribute::NoMerge:
    case Attribute::NoDuplicate:
    case Attribute::Convergent:
    case Attribute::NoBuiltin:
    case Attribute::NoImplicitFloat:
    case Attribute::NoRedZone:
    case Attribute::NonLazyBind:
    case Attribute::StackProtect:
    case Attribute::StackProtectReq:
    case Attribute::StackProtectStrong:
    case Attribute::UWTable:
      return true;
    // Without a call the body cannot recurse, unwind or free an object.
    case Attribute::NoUnwind:
    case Attribute::NoRecurse:
    case Attribute::NoCallback:
    case Attribute::NoFree:
      return !Use.Calls;
    // Without a cycle the body returns.
    case Attribute::WillReturn:
    case Attribute::MustProgress:
      return !Use.Calls && !Use.Loops;
    case Attribute::NoSync:
      return !Use.Calls && !Use.Ordered;
    case Attribute::Memory:
      return !Use.Calls && harmlessMemory(Attr.getMemoryEffects());
    // The driver reads these: fpEnvironment (Canonicalize.cpp) and the claim of
    // a scalable vector (Binding.cpp).
    case Attribute::DenormalFPEnv:
    case Attribute::VScaleRange:
      return true;
    case Attribute::NullPointerIsValid:
      return !Use.memory();
    default:
      return false;
    }
  }

  // LLVM gives most instructions of the body machine code, and the claim is
  // about this code. The rest are facts about a value: a call that has no
  // machine code, metadata of an instruction, and an attribute of the result of
  // a call. For example, llvm.assume can exclude a value that a load reads.
  void body() {
    SmallVector<StringRef> Kinds;
    F.getContext().getMDKindNames(Kinds);
    auto Add = [&](const Twine &Fact) {
      Open.insert((Fact + " in the LLVM IR").str());
      // The text does not have the condition or the operands.
      Unlike.insert((Fact + " in the LLVM IR").str());
    };
    for (const Instruction &I : instructions(F)) {
      SmallVector<std::pair<unsigned, MDNode *>> Metadata;
      I.getAllMetadataOtherThanDebugLoc(Metadata);
      for (const auto &Entry : Metadata)
        if (!harmlessMetadata(Kinds[Entry.first]))
          Add("!" + Kinds[Entry.first] + " of an instruction");
      const auto *Call = dyn_cast<CallBase>(&I);
      if (!Call)
        continue;
      auto ID = Call->getIntrinsicID();
      if (ID && I.getType()->isVoidTy() &&
          Call->onlyAccessesInaccessibleMemory() && !statesNothing(ID))
        Add("a call of " + Intrinsic::getBaseName(ID));
      // The definition of these operations gives the range of the result.
      bool Counts = ID == Intrinsic::ctlz || ID == Intrinsic::cttz ||
                    ID == Intrinsic::ctpop;
      for (Attribute Attr : Call->getAttributes().getRetAttrs())
        if (Attr.isStringAttribute() ||
            !(Attr.hasAttribute(Attribute::NoUndef) ||
              (Counts && Attr.hasAttribute(Attribute::Range))))
          Add(Attr.getAsString() + " of the result of a call");
    }
  }

  static bool statesNothing(Intrinsic::ID ID) {
    switch (ID) {
    case Intrinsic::donothing:
    case Intrinsic::sideeffect:
    case Intrinsic::dbg_assign:
    case Intrinsic::dbg_declare:
    case Intrinsic::dbg_label:
    case Intrinsic::dbg_value:
      return true;
    default:
      return false;
    }
  }

  static bool harmlessMetadata(StringRef Kind) {
    static const StringSet<> Names{
        // Debug data, profiles, sanitizers and inline assembly.
        "prof", "unpredictable", "nosanitize", "srcloc", "annotation",
        // A counterexample is an execution that ends.
        "llvm.loop",
        // The bytes of a counterexample are defined.
        "noundef",
        // The memory operand has these, and readIRFacts reads them there.
        "tbaa", "tbaa.struct", "alias.scope", "noalias", "range", "nontemporal",
        "invariant.load", "mmra", "llvm.access.group",
        // All threads of a wave have the same value. The claim is about one
        // thread.
        "amdgpu.uniform"};
    return Names.contains(Kind);
  }

  void convention() {
    auto Convention = F.getCallingConv();
    if (isEntryConvention(Convention)) {
      PrivateEnds = Use.PrivateStores;
      // The first content of private memory is undefined, but the claim gives
      // it a value.
      if (Use.UnwrittenLoads)
        Open.insert(UnwrittenMemory.str());
      return;
    }
    switch (Convention) {
    // The convention selects the registers, and the body names the registers.
    case CallingConv::C:
    case CallingConv::Fast:
    case CallingConv::Cold:
    case CallingConv::AMDGPU_Gfx:
      return;
    default:
      Open.insert("calling convention " + std::to_string(Convention));
    }
  }

  void read() {
    auto Attrs = F.getAttributes();
    for (const auto &Arg : F.args())
      for (Attribute Attr : Attrs.getParamAttrs(Arg.getArgNo()))
        if (Attr.isStringAttribute() || !harmlessArgument(Attr, Arg.getType()))
          open(Attr, Attr.getAsString() + " of argument " +
                         std::to_string(Arg.getArgNo()));
    for (Attribute Attr : Attrs.getRetAttrs())
      if (Attr.isStringAttribute() ||
          !harmlessResult(Attr, F.getReturnType())) {
        auto Name = Attr.getAsString() + " of the result";
        if (stateResult(Attr, F.getReturnType()))
          Result.Names.push_back(Name);
        else
          open(Attr, Name);
      }
    for (Attribute Attr : Attrs.getFnAttrs())
      if (!harmlessFunction(Attr)) {
        if (stateReturn(Attr))
          Result.Names.push_back(Attr.getAsString());
        else
          open(Attr, Attr.getAsString());
      }
    convention();
    body();
    if (F.hasGC())
      Open.insert("gc " + F.getGC());
    SmallVector<std::pair<unsigned, MDNode *>> Metadata;
    F.getAllMetadata(Metadata);
    SmallVector<StringRef> Kinds;
    F.getContext().getMDKindNames(Kinds);
    for (const auto &Entry : Metadata) {
      StringRef Kind = Kinds[Entry.first];
      // Debug and profile data, and the source types for the OpenCL runtime.
      if (Kind != "dbg" && Kind != "prof" && Kind != "vec_type_hint" &&
          Kind != "work_group_size_hint" && !Kind.starts_with("kernel_arg_"))
        open(("!" + Kind).str(), /*Complete=*/false);
    }
  }
};

// The driver knows these flags. They select the machine or its ABI, but no
// generic opcode of the model has another meaning for another value. So the
// flag is harmless if the two sides have the same value.
bool selectsMachine(StringRef Name) {
  static const StringSet<> Names{
      "amdgpu.xnack",   "amdgpu.sramecc",      "amdhsa_code_object_version",
      "target-abi",     "float-abi",           "Code Model",
      "SmallDataLimit", "Large Data Threshold"};
  return Names.contains(Name);
}

// These are about debug data, linking, profiles, hardening of the return or the
// types of the source language. No generic opcode depends on them.
bool harmlessFlag(StringRef Name) {
  static const StringSet<> Names{"Debug Info Version",
                                 "Dwarf Version",
                                 "DWARF64",
                                 "CodeView",
                                 "CodeViewGHash",
                                 "debugger-tuning",
                                 "wchar_size",
                                 "min_enum_size",
                                 "PIC Level",
                                 "PIE Level",
                                 "uwtable",
                                 "frame-pointer",
                                 "ProfileSummary",
                                 "CSProfileSummary",
                                 "openmp",
                                 "openmp-device",
                                 "ThinLTO",
                                 "EnableSplitLTOUnit",
                                 "riscv-isa",
                                 "RtLibUseGOT",
                                 "SemanticInterposition",
                                 "direct-access-external-data",
                                 "amdgpu_printf_kind",
                                 "cf-protection-branch",
                                 "cf-protection-return",
                                 "branch-target-enforcement",
                                 "guarded-control-stack",
                                 "sign-return-address",
                                 "sign-return-address-all",
                                 "sign-return-address-with-bkey"};
  return Names.contains(Name);
}

// The flags that are not harmless, with the text of each value.
std::map<std::string, std::string> moduleFlags(const Module &M) {
  std::map<std::string, std::string> Result;
  SmallVector<Module::ModuleFlagEntry> Flags;
  M.getModuleFlagsMetadata(Flags);
  for (const auto &Flag : Flags) {
    auto Name = Flag.Key->getString();
    if (harmlessFlag(Name))
      continue;
    std::string Text;
    if (const auto *Number = mdconst::dyn_extract<ConstantInt>(Flag.Val))
      Text = llvm::toString(Number->getValue(), 10, true);
    else if (const auto *String = dyn_cast<MDString>(Flag.Val))
      Text = String->getString().str();
    Result[Name.str()] = std::move(Text);
  }
  return Result;
}

// The options of a recorded command. An empty value has no "=".
std::set<std::string> commandOptions(const Strings &Command) {
  std::set<std::string> Result;
  for (StringRef Word : ArrayRef(Command).drop_front(!Command.empty())) {
    if (Word.starts_with("@"))
      Result.insert(Word.str());
    else if (Word.size() > 1 && Word.consume_front("-")) {
      Word.consume_front("-");
      Result.insert(Word.str());
    }
  }
  return Result;
}

// The options that select or print the passes, and the options that the
// compiler writes into the captured module.
bool harmlessOption(StringRef Option, const Function *F) {
  static const StringSet<> Names{"run-pass",
                                 "passes",
                                 "stop-before",
                                 "stop-after",
                                 "start-before",
                                 "start-after",
                                 "print-before",
                                 "print-after",
                                 "print-before-all",
                                 "print-after-all",
                                 "print-changed",
                                 "print-module-scope",
                                 "print-regmask-num-regs",
                                 "filter-print-funcs",
                                 "filter-passes",
                                 "debug-pass",
                                 "debug-pass-manager",
                                 "verify-each",
                                 "verify-machineinstrs",
                                 "simplify-mir",
                                 "global-isel",
                                 "global-isel-abort",
                                 "enable-new-pm",
                                 "filetype",
                                 "frame-pointer",
                                 "asm-verbose",
                                 "show-mc-encoding",
                                 "stats",
                                 "time-passes",
                                 "o",
                                 "x",
                                 "O",
                                 "O0",
                                 "O1",
                                 "O2",
                                 "O3"};
  auto Name = Option.split('=').first;
  // llc gives the function these attributes, and the driver reads them.
  if (Name == "mcpu")
    return F && F->hasFnAttribute("target-cpu");
  if (Name == "mattr")
    return F && F->hasFnAttribute("target-features");
  if (Name == "mtriple" || Name == "march")
    return F && !F->getParent()->getTargetTriple().empty();
  return Names.contains(Name);
}

// These options replace the module flag with the same meaning.
bool selectsMachineOption(StringRef Option) {
  auto Name = Option.split('=').first;
  return Name == "amdgpu-xnack" || Name == "amdgpu-sramecc";
}

// A counterexample selects the bytes that a load reads. The caller can give
// them only if they are in one of these objects:
//
// * An object of an argument.
// * A global variable that is not a constant and that other modules can write.
// A
//   module that writes its own variable can always write the same value.
// * An alloca, for bytes that the function wrote.
//
// Constants gets the names of the constants. Their bytes are in the module, and
// two modules can have different bytes.
void readLoads(const O &Facts, const Function *F, const BodyUse &Use,
               std::set<std::string> &Constants, std::set<std::string> &Loads) {
  // An IR body without a load says nothing about a load of the machine code.
  bool Body = F && llvm::any_of(instructions(*F), [](const Instruction &I) {
                return I.mayReadFromMemory();
              });
  constexpr StringLiteral NoObject = "a load without an object of the LLVM IR";
  for (const auto &Row : array(Facts, "mi")) {
    const auto &MI = obj(Row);
    if (flag(MI, "return") || flag(MI, "call"))
      continue;
    const auto &Memory = array(MI, "memory");
    if (Body && Memory.empty() && flag(MI, "load"))
      Loads.insert(NoObject.str());
    for (const auto &V : Memory) {
      const auto &Mem = obj(V);
      if (!(num(Mem, "flags") & MachineMemOperand::MOLoad))
        continue;
      const auto *Object = Mem.getObject("object");
      if (!Object) {
        if (Body)
          Loads.insert(NoObject.str());
        continue;
      }
      if (str(*Object, "kind") == "pseudo") {
        unsigned Kind = num(*Object, "psv");
        if (Kind != PseudoSourceValue::Stack &&
            Kind != PseudoSourceValue::FixedStack)
          Loads.insert("a load from an object that the compiler made");
        continue;
      }
      auto Kind = objectKind(Facts, Mem);
      if (Kind == "argument")
        continue;
      if (Kind == "alloca") {
        if (Use.UnwrittenAllocas)
          Loads.insert("a load from an alloca without a store before it");
        continue;
      }
      if (Kind == "not recorded") {
        Constants.insert("the object of a memory access, which the snapshot "
                         "does not have");
        continue;
      }
      if (Kind != "global") {
        Loads.insert("a load from an unknown object of the LLVM IR");
        continue;
      }
      const auto &Global =
          obj(array(Facts, "memoryObjects")[num(*Object, "local")]);
      auto Name = str(Global, "name");
      if (auto Text = fromHex(Name); json::isUTF8(Text))
        Name = Text;
      if (flag(Global, "constant"))
        Constants.insert("the constant @" + Name + " of a memory access");
      else if (flag(Global, "local"))
        Loads.insert("a load from @" + Name +
                     ", which only its module can write");
    }
  }
}

void readMachine(IRFacts &Facts, const Module *Old, const Module *New,
                 std::set<std::string> (&Open)[2]) {
  if (!Old || !New)
    return;
  auto Left = moduleFlags(*Old), Right = moduleFlags(*New);
  std::set<std::string> Names;
  for (const auto *Flags : {&Left, &Right})
    for (const auto &Flag : *Flags)
      Names.insert(Flag.first);
  for (const auto &Name : Names) {
    auto L = Left.find(Name), R = Right.find(Name);
    // The text of a list is empty, so two modules never have the same list.
    bool Same = Old == New || (L != Left.end() && R != Right.end() &&
                               L->second == R->second && !L->second.empty());
    if (!Same) {
      auto Show = [](auto Flag, const auto &Flags) {
        return Flag == Flags.end()    ? std::string("absent")
               : Flag->second.empty() ? std::string("a list")
                                      : Flag->second;
      };
      Facts.Machine.push_back("module flag " + Name + " (" + Show(L, Left) +
                              " and " + Show(R, Right) + ")");
    } else if (!selectsMachine(Name)) {
      for (auto &Side : Open)
        Side.insert("module flag " + Name);
    }
  }
}

void readCommands(IRFacts &Facts, ArrayRef<Strings> Commands,
                  const Function *(&Functions)[2],
                  std::set<std::string> (&Open)[2]) {
  std::map<std::string, unsigned> Count;
  for (const auto &Command : Commands)
    for (const auto &Option : commandOptions(Command))
      ++Count[Option];
  for (const auto &Entry : Count) {
    const auto &Option = Entry.first;
    if (harmlessOption(Option, Functions[0]) &&
        harmlessOption(Option, Functions[1]))
      continue;
    // The record does not say which side has which command.
    if (Entry.second != Commands.size())
      Facts.Machine.push_back("option -" + Option +
                              " of only some of the recorded commands");
    else if (!selectsMachineOption(Option))
      for (auto &Side : Open)
        Side.insert("recorded option -" + Option);
  }
}
} // namespace

struct ModuleCache::Entry {
  LLVMContext Context;
  std::unique_ptr<Module> M;
};
ModuleCache::ModuleCache() = default;
ModuleCache::~ModuleCache() = default;

static std::string typeText(Type *Ty) {
  std::string Text;
  raw_string_ostream(Text) << *Ty;
  return Text;
}

// Return null if the text has no module.
const Module *ModuleCache::parse(const std::string &Text) {
  auto &Slot = Entries[Text];
  if (!Slot) {
    Slot = std::make_unique<Entry>();
    SourceMgr SM;
    yaml::Stream Docs(Text, SM);
    auto Doc = Docs.begin();
    auto *IR = Doc == Docs.end()
                   ? nullptr
                   : dyn_cast_or_null<yaml::BlockScalarNode>(Doc->getRoot());
    SMDiagnostic Error;
    if (IR)
      Slot->M = parseAssemblyString(IR->getValue(), Error, Slot->Context);
  }
  return Slot->M.get();
}

// GCNSubtarget::checkSubtargetFeatures gives an error for a function with both
// wavefront sizes, so the function has no machine. The last entry of a size
// counts. If the list has "+wavefrontsize" for only one size, LLVM removes the
// size that the CPU gives.
std::string refusedFeatures(const Pair &P) {
  for (const auto *Side : {&P.old, &P.now}) {
    const auto &Facts = object(obj(*Side), "facts");
    if (!Triple(str(Facts, "triple")).isAMDGCN())
      continue;
    auto List = StringRef(str(Facts, "features")).lower();
    bool Wave32 = false, Wave64 = false;
    for (StringRef Feature : llvm::split(List, ',')) {
      Feature = Feature.trim();
      bool On = Feature.consume_front("+");
      if (!On && !Feature.consume_front("-"))
        continue;
      if (Feature == "wavefrontsize32")
        Wave32 = On;
      else if (Feature == "wavefrontsize64")
        Wave64 = On;
    }
    if (Wave32 && Wave64)
      return "contradictory target features: LLVM requires exactly one of "
             "+wavefrontsize32 and +wavefrontsize64";
  }
  return {};
}

std::string layoutConflict(StringRef File, StringRef Target, StringRef TT,
                           const std::set<unsigned> &Spaces) {
  if (File.empty())
    return {};
  auto Conflict = [&](const Twine &Part) {
    return ("the data layout of the file contradicts the target triple " + TT +
            ": " + Part)
        .str();
  };
  // An old layout has no entry for a newer address space.
  auto Declared = DataLayout::parse(UpgradeDataLayoutString(File, TT));
  if (!Declared) {
    consumeError(Declared.takeError());
    return Conflict("it is not valid");
  }
  auto Model = DataLayout::parse(Target);
  if (!Model) {
    consumeError(Model.takeError());
    return Conflict("the layout of the target is not valid");
  }
  if (Declared->isBigEndian() != Model->isBigEndian())
    return Conflict("the byte order");
  for (unsigned AS : Spaces) {
    auto Space = " of address space " + std::to_string(AS);
    if (Declared->getPointerSizeInBits(AS) != Model->getPointerSizeInBits(AS))
      return Conflict("the pointer width" + Space);
    if (Declared->getIndexSizeInBits(AS) != Model->getIndexSizeInBits(AS))
      return Conflict("the index width" + Space);
    if (Declared->isNonIntegralAddressSpace(AS) !=
        Model->isNonIntegralAddressSpace(AS))
      return Conflict("the integral pointers" + Space);
  }
  return {};
}

// No claim about a function reads an alignment or a native width of the data
// layout: each memory operand has its own alignment.
std::string refusedLayout(const Pair &P) {
  std::set<unsigned> Spaces;
  for (const auto *Side : {&P.old, &P.now}) {
    const auto &Facts = object(obj(*Side), "facts");
    for (const auto &Reg : array(Facts, "vregs"))
      if (const auto *Pointer = obj(Reg).getObject("pointer"))
        Spaces.insert(num(*Pointer, "addressSpace"));
    for (const auto &MI : array(Facts, "mi"))
      for (const auto &Access : array(obj(MI), "memory"))
        Spaces.insert(num(obj(Access), "addressSpace"));
  }
  for (const auto *Side : {&P.old, &P.now}) {
    const auto &Facts = object(obj(*Side), "facts");
    auto Reason =
        layoutConflict(Facts.getString("fileLayout").value_or(""),
                       str(Facts, "layout"), str(Facts, "triple"), Spaces);
    if (!Reason.empty())
      return Reason;
  }
  return {};
}

// The name of a convention in LLVM IR. LLVM prints no name for C.
static std::string conventionName(CallingConv::ID Convention) {
  LLVMContext Context;
  Module M("", Context);
  auto *Type = FunctionType::get(Type::getVoidTy(Context), false);
  auto *F = Function::Create(Type, GlobalValue::ExternalLinkage, "f", M);
  F->setCallingConv(Convention);
  std::string Text;
  raw_string_ostream(Text) << *F;
  auto Name = StringRef(Text).split("declare ").second.split("void @f").first;
  return Name.empty() ? "ccc" : Name.trim().str();
}

// The convention gives the registers of the arguments and says who reads the
// final registers and the private memory. No claim relates two conventions.
std::string refusedConvention(const Pair &P, ModuleCache &Modules) {
  auto Name = str(P.identity, "fn");
  const Function *Functions[2];
  const V *Sides[] = {&P.old, &P.now};
  for (unsigned I : {0u, 1u}) {
    const auto *M = Modules.parse(str(obj(*Sides[I]), "module"));
    Functions[I] = M ? M->getFunction(Name) : nullptr;
  }
  // The MIR parser makes a function with the convention C for a machine
  // function without an IR function.
  auto Convention = [&](unsigned Side) {
    return Functions[Side] ? Functions[Side]->getCallingConv() : CallingConv::C;
  };
  if (Convention(0) == Convention(1))
    return {};
  auto Show = [&](unsigned Side) {
    return conventionName(Convention(Side)) +
           (Functions[Side] ? "" : " (no IR function)");
  };
  return "the two sides have different calling conventions: " + Show(0) +
         " and " + Show(1);
}

IRFacts readIRFacts(const Pair &P, bool Interface, ModuleCache &Modules,
                    ArrayRef<Strings> Commands) {
  IRFacts Result;
  const O *Sides[] = {&obj(P.old), &obj(P.now)};
  BodyUse Use;
  for (const auto *Side : Sides)
    Use.add(object(*Side, "facts"));
  // The range or the alias data of an access is in the module. The snapshot
  // does not have it, but the printed access names it.
  Regex Metadata("![a-zA-Z][-a-zA-Z0-9_.]* *(![0-9]+)?");
  auto Name = str(P.identity, "fn");
  std::set<std::string> Shared[2];
  const Module *Parsed[2];
  const Function *Functions[2];
  for (unsigned I : {0u, 1u}) {
    Parsed[I] = Modules.parse(str(*Sides[I], "module"));
    Functions[I] = Parsed[I] ? Parsed[I]->getFunction(Name) : nullptr;
  }
  bool Ends[2] = {};
  readMachine(Result, Parsed[0], Parsed[1], Shared);
  readCommands(Result, Commands, Functions, Shared);
  for (unsigned I : {0u, 1u}) {
    std::set<std::string> Open, Unlike;
    const Function *F = Functions[I];
    // An unnamed function has only its number in the machine code.
    if (!F) {
      Open.insert("no IR function with the name of the machine function");
    } else {
      Reader Read{*F,
                  Use,
                  Interface,
                  Triple(str(object(*Sides[I], "facts"), "triple")),
                  {}};
      Read.read();
      Open = std::move(Read.Open);
      // One module gives each number and each name one meaning.
      if (Parsed[0] != Parsed[1])
        Unlike = std::move(Read.Unlike);
      Result.Result[I] = std::move(Read.Result);
      Ends[I] = Read.PrivateEnds;
      // The caller does not read the register bits above a narrow result.
      auto *Ty = F->getReturnType();
      auto Attrs = F->getAttributes();
      if (!Interface && !Read.fillsReturn(object(*Sides[I], "facts")) &&
          !Attrs.hasRetAttr(Attribute::ZExt) &&
          !Attrs.hasRetAttr(Attribute::SExt)) {
        unsigned Bits = Ty->getPrimitiveSizeInBits();
        if (Bits && Bits < 64 && !Ty->isVectorTy()) {
          Result.ResultBits = std::min(Bits, Result.ResultBits.value_or(Bits));
        } else {
          auto Text = "the unused register bits of a result " + typeText(Ty);
          Open.insert(Text);
          if (Parsed[0] != Parsed[1] && Reader::hasNamedType(Ty))
            Unlike.insert(Text);
        }
      }
    }
    std::set<std::string> Constants, Loads;
    readLoads(object(*Sides[I], "facts"), F, Use, Constants, Loads);
    Open.insert(Constants.begin(), Constants.end());
    if (Parsed[0] != Parsed[1])
      Unlike.insert(Constants.begin(), Constants.end());
    Result.Loads[I].assign(Loads.begin(), Loads.end());
    auto Text = str(*Sides[I], "mir");
    StringRef Rest = Text;
    while (!Rest.empty()) {
      auto [Line, Tail] = Rest.split('\n');
      Rest = Tail;
      StringRef Access = Line.split(":: (").second;
      SmallVector<StringRef> Match;
      while (Metadata.match(Access, &Match)) {
        // The text does not say which access has the fact, so it has no equal
        // on the other side, also in one module.
        auto Fact = Match[0].str() + " of a memory access";
        Open.insert(Fact);
        Unlike.insert(Fact);
        Access = StringRef(Match[0].end(), Access.end() - Match[0].end());
      }
    }
    Open.insert(Shared[I].begin(), Shared[I].end());
    Result.Open[I].assign(Open.begin(), Open.end());
    Result.Unlike[I].assign(Unlike.begin(), Unlike.end());
  }
  // Two integers can differ in the width, and the smaller width counts. For two
  // other types the caller does not read the same bits.
  if (Functions[0] && Functions[1]) {
    auto *Left = Functions[0]->getReturnType();
    auto *Right = Functions[1]->getReturnType();
    auto L = typeText(Left), R = typeText(Right);
    if (Left->isIntegerTy() && Right->isIntegerTy()) {
      if (L != R && !Interface)
        Result.ResultBits =
            std::min({Left->getIntegerBitWidth(), Right->getIntegerBitWidth(),
                      Result.ResultBits.value_or(Left->getIntegerBitWidth())});
      if (Result.ResultBits.value_or(0) >= 64)
        Result.ResultBits.reset();
    } else if (L != R ||
               (Parsed[0] != Parsed[1] && Reader::hasNamedType(Left))) {
      for (auto &Side : Result.Open)
        Side.push_back("the different result types " + L + " and " + R);
    }
  }
  Result.PrivateEnds = Ends[0] && Ends[1];
  for (unsigned I : {0u, 1u})
    if (Ends[I] && !Result.PrivateEnds)
      Result.Open[I].push_back(EndedMemory.str());
  return Result;
}

void IRFacts::hidePrivateMemory(O &Binding) {
  if (!PrivateEnds)
    return;
  auto *Memory = Binding.getObject("memory");
  if (Memory && (Memory->getString("model") == "sequential" ||
                 Memory->getString("model") == FloatFlowModel)) {
    (*Memory)["hidden"] = A{unsigned(AMDGPUAS::PRIVATE_ADDRESS)};
    return;
  }
  for (auto &Side : Open)
    if (!llvm::is_contained(Side, EndedMemory))
      Side.push_back(EndedMemory.str());
}

void IRFacts::limitChoices(O &Binding) const {
  if (ResultBits && (Binding.get("fixExtensions") || Binding.get("fixChoices")))
    Binding["resultBits"] = *ResultBits;
}

std::string IRFacts::refutationGap(const O &Binding, bool Total) const {
  std::set<std::string> All(Open[0].begin(), Open[0].end());
  All.insert(Open[1].begin(), Open[1].end());
  for (const auto &Side : Loads)
    All.insert(Side.begin(), Side.end());
  if (Total || !statesResultFacts(Binding))
    for (const auto &Side : Result)
      All.insert(Side.Names.begin(), Side.Names.end());
  return llvm::join(All, ", ");
}

// A fact of the new side gives the old side no permission, and a new side that
// violates it does not refine a defined result either. So only the facts of
// the old side limit a counterexample.
const ResultFacts *IRFacts::statedFacts(const O &Binding, bool Total,
                                        bool Reverse) const {
  const auto &Facts = Result[Reverse];
  return Total || Facts.Names.empty() || !statesResultFacts(Binding) ? nullptr
                                                                     : &Facts;
}

std::string IRFacts::proofGap(bool Reverse) const {
  Strings Only;
  auto Add = [&](const Strings &New, const Strings &Old) {
    for (const auto &Fact : New)
      if (!llvm::is_contained(Old, Fact))
        Only.push_back(Fact);
  };
  Add(Open[!Reverse], Open[Reverse]);
  Add(Result[!Reverse].Names, Result[Reverse].Names);
  if (!Only.empty())
    return "no proof, because only the target side has a fact of the LLVM IR "
           "that the tool does not use: " +
           llvm::join(Only, ", ");
  if (!Unlike[!Reverse].empty())
    return "no proof, because the tool cannot compare a fact of the LLVM IR "
           "between the two sides: " +
           llvm::join(Unlike[!Reverse], ", ");
  return {};
}

bool IRFacts::hasLowDifference(const A &Outputs) const {
  auto Low = [&](const V &Value) -> std::optional<uint64_t> {
    if (auto N = Value.getAsUINT64())
      return *N & ((uint64_t(1) << *ResultBits) - 1);
    return std::nullopt;
  };
  if (Outputs.size() != 1 || !Outputs[0].getAsArray() ||
      Outputs[0].getAsArray()->size() != 2)
    return false;
  const auto &Pair = *Outputs[0].getAsArray();
  auto Old = Low(Pair[0]);
  // A target result without a value is poison in each bit.
  return Old && (Pair[1] == nullptr || (Low(Pair[1]) && Old != Low(Pair[1])));
}
} // namespace mir
