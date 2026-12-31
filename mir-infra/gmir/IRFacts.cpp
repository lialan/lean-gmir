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
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/AMDGPUAddrSpace.h"
#include "llvm/Support/Regex.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"
#include "llvm/TargetParser/Triple.h"

namespace mir {
namespace {
// What the two bodies do. A fact about an effect that no body has is harmless.
struct BodyUse {
  bool Loads = false, Stores = false, Ordered = false, Calls = false,
       Loops = false, PrivateStores = false;
  bool memory() const { return Loads || Stores; }
  void add(const O &Facts) {
    for (const auto &Row : array(Facts, "mi")) {
      const auto &MI = obj(Row);
      bool Return = flag(MI, "return");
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
        PrivateStores |= (Flags & MachineMemOperand::MOStore) &&
                         num(Mem, "addressSpace") == AMDGPUAS::PRIVATE_ADDRESS;
      }
    }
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
  std::set<std::string> Open;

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
    unsigned Limit = Target.isAMDGPU() ? 32 : 64;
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
    // A difference needs a defined old result. If the value has more than one
    // register, a poison part makes the behavior of the old side undefined.
    case Attribute::NoUndef:
      return oneRegister(Ty);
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
        "amdgpu-wave-limiter", "amdgpu-max-num-workgroups",
        "uniform-work-group-size",
        // The model does not observe the exception flags.
        "no-trapping-math"};
    StringRef Name = Attr.getKindAsString();
    // The body names each register that it reads. A workitem number without
    // its complete range has no binding (Binding.cpp).
    if (Name.starts_with("amdgpu-no-") || Name == "amdgpu-flat-work-group-size")
      return true;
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
    // The search uses no access to address 0 (access in Separate/Path.lean).
    case Attribute::NullPointerIsValid:
      return true;
    default:
      return false;
    }
  }

  void convention() {
    switch (F.getCallingConv()) {
    // The convention selects the registers, and the body names the registers.
    case CallingConv::C:
    case CallingConv::Fast:
    case CallingConv::Cold:
    case CallingConv::AMDGPU_Gfx:
      return;
    // The private memory of a wave ends with the shader or the kernel.
    case CallingConv::AMDGPU_KERNEL:
    case CallingConv::SPIR_KERNEL:
    case CallingConv::AMDGPU_VS:
    case CallingConv::AMDGPU_LS:
    case CallingConv::AMDGPU_HS:
    case CallingConv::AMDGPU_ES:
    case CallingConv::AMDGPU_GS:
    case CallingConv::AMDGPU_PS:
    case CallingConv::AMDGPU_CS:
      if (Use.PrivateStores)
        Open.insert("the private memory of an entry function");
      return;
    default:
      Open.insert("calling convention " + std::to_string(F.getCallingConv()));
    }
  }

  void read() {
    auto Attrs = F.getAttributes();
    for (const auto &Arg : F.args())
      for (Attribute Attr : Attrs.getParamAttrs(Arg.getArgNo()))
        if (Attr.isStringAttribute() || !harmlessArgument(Attr, Arg.getType()))
          Open.insert(Attr.getAsString() + " of argument " +
                      std::to_string(Arg.getArgNo()));
    for (Attribute Attr : Attrs.getRetAttrs())
      if (Attr.isStringAttribute() || !harmlessResult(Attr, F.getReturnType()))
        Open.insert(Attr.getAsString() + " of the result");
    for (Attribute Attr : Attrs.getFnAttrs())
      if (!harmlessFunction(Attr))
        Open.insert(Attr.getAsString());
    convention();
    if (F.hasGC())
      Open.insert("gc");
    SmallVector<std::pair<unsigned, MDNode *>> Metadata;
    F.getAllMetadata(Metadata);
    SmallVector<StringRef> Kinds;
    F.getContext().getMDKindNames(Kinds);
    for (const auto &Entry : Metadata) {
      StringRef Kind = Kinds[Entry.first];
      // Debug and profile data, and the source types for the OpenCL runtime.
      if (Kind != "dbg" && Kind != "prof" && Kind != "vec_type_hint" &&
          Kind != "work_group_size_hint" && !Kind.starts_with("kernel_arg_"))
        Open.insert(("!" + Kind).str());
    }
  }
};
} // namespace

struct ModuleCache::Entry {
  LLVMContext Context;
  std::unique_ptr<Module> M;
};
ModuleCache::ModuleCache() = default;
ModuleCache::~ModuleCache() = default;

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

IRFacts readIRFacts(const Pair &P, bool Interface, ModuleCache &Modules) {
  IRFacts Result;
  const O *Sides[] = {&obj(P.old), &obj(P.now)};
  BodyUse Use;
  for (const auto *Side : Sides)
    Use.add(object(*Side, "facts"));
  // The range or the alias data of an access is in the module. The snapshot
  // does not have it, but the printed access names it.
  Regex Metadata("!(range|tbaa(\\.struct)?|alias\\.scope|noalias(\\.addrspace)?"
                 ") ![0-9]+");
  auto Name = str(P.identity, "fn");
  for (unsigned I : {0u, 1u}) {
    std::set<std::string> Open;
    const auto *M = Modules.parse(str(*Sides[I], "module"));
    const Function *F = M ? M->getFunction(Name) : nullptr;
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
      // The caller does not read the register bits above a narrow result.
      auto *Ty = F->getReturnType();
      auto Attrs = F->getAttributes();
      if (!Interface && !Read.fillsRegisters(Ty) &&
          !Attrs.hasRetAttr(Attribute::ZExt) &&
          !Attrs.hasRetAttr(Attribute::SExt)) {
        unsigned Bits = Ty->getPrimitiveSizeInBits();
        if (Bits && Bits < 64 && !Ty->isVectorTy()) {
          Result.ResultBits = Bits;
        } else {
          std::string Text;
          raw_string_ostream(Text) << *Ty;
          Open.insert("the unused register bits of a result " + Text);
        }
      }
    }
    auto Text = str(*Sides[I], "mir");
    StringRef Rest = Text;
    while (!Rest.empty()) {
      auto [Line, Tail] = Rest.split('\n');
      Rest = Tail;
      StringRef Access = Line.split(":: (").second;
      SmallVector<StringRef> Match;
      while (Metadata.match(Access, &Match)) {
        Open.insert(Match[0].str() + " of a memory access");
        Access = StringRef(Match[0].end(), Access.end() - Match[0].end());
      }
    }
    Result.Open[I].assign(Open.begin(), Open.end());
  }
  return Result;
}

std::string IRFacts::refutationGap() const {
  std::set<std::string> All(Open[0].begin(), Open[0].end());
  All.insert(Open[1].begin(), Open[1].end());
  return llvm::join(All, ", ");
}

std::string IRFacts::proofGap(bool Reverse) const {
  Strings Only;
  for (const auto &Fact : Open[!Reverse])
    if (!llvm::is_contained(Open[Reverse], Fact))
      Only.push_back(Fact);
  return llvm::join(Only, ", ");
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
