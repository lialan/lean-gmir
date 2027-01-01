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
#include "llvm/ADT/SCCIterator.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/PseudoSourceValue.h"
#include "llvm/IR/AutoUpgrade.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/IntrinsicsAArch64.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
#include "llvm/IR/IntrinsicsRISCV.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/ModuleSlotTracker.h"
#include "llvm/IR/Operator.h"
#include "llvm/Support/AMDGPUAddrSpace.h"
#include "llvm/Support/Regex.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"
#include "llvm/TargetParser/Triple.h"

namespace mir {
// The text of each global value of a module, without the numbers of the nodes
// and the attribute groups. To give the numbers, LLVM reads the complete
// module, and here it does this one time.
class ModuleText {
public:
  struct Lines {
    // The first line of a function, and each other line.
    std::string Head, Rest;
  };
  explicit ModuleText(const Module &M) : Slots(&M) {}
  const Lines &read(const GlobalValue &Global) {
    auto [It, New] = Texts.try_emplace(&Global);
    if (!New)
      return It->second;
    std::string Printed;
    raw_string_ostream OS(Printed);
    Global.print(OS, Slots);
    static const Regex Number(
        "(![a-zA-Z][-a-zA-Z0-9_.]* !|metadata !| #)[0-9]+");
    SmallVector<StringRef> All;
    StringRef(Printed).split(All, '\n');
    for (StringRef Line : All) {
      StringRef Rest = Line.ltrim();
      if (Rest.starts_with(";") || Rest.starts_with("#dbg_"))
        continue;
      auto &Text =
          Rest.starts_with("define ") ? It->second.Head : It->second.Rest;
      // The text between two quotes is a string, and LLVM writes a quote in it
      // as \22. It can have the same characters as a number.
      SmallVector<StringRef> Parts, Match;
      Rest.split(Parts, '"');
      for (auto [Index, Part] : llvm::enumerate(Parts)) {
        if (Index)
          Text += '"';
        while (Index % 2 == 0 && Number.match(Part, &Match)) {
          Text += Part.take_front(Match[1].end() - Part.begin());
          Part = Part.drop_front(Match[0].end() - Part.begin());
        }
        Text += Part;
      }
      Text += '\n';
    }
    return It->second;
  }

private:
  ModuleSlotTracker Slots;
  std::map<const GlobalValue *, Lines> Texts;
};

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

// SIAnnotateControlFlow adds these calls and keeps the attributes of the
// function. They only select the lanes of a wave.
bool selectsLanes(Intrinsic::ID ID) {
  switch (ID) {
  case Intrinsic::amdgcn_if:
  case Intrinsic::amdgcn_else:
  case Intrinsic::amdgcn_if_break:
  case Intrinsic::amdgcn_loop:
  case Intrinsic::amdgcn_end_cf:
    return true;
  default:
    return false;
  }
}

// What the two bodies do. A fact about an effect that no body has is harmless.
struct BodyUse {
  bool Loads = false, Stores = false, Ordered = false, Calls = false,
       Loops = false, PrivateStores = false, UnwrittenLoads = false,
       Allocas = false, UnwrittenAllocas = false, Traps = false,
       Undefined = false, Intrinsics = false, Blocks = false,
       StackInputs = false;
  // The body reads or writes memory that no other instruction can access.
  ModRefInfo Hidden = ModRefInfo::NoModRef;
  std::set<std::string> Inputs;
  // LangRef, "nosync": a call of a convergent function can synchronize, but "an
  // operation can be both convergent and nosync". So use the mark in the
  // definition of the intrinsic. A barrier does not have it.
  void addIntrinsic(LLVMContext &Context, Intrinsic::ID ID) {
    if (selectsLanes(ID))
      return;
    auto Attrs = Intrinsic::getFnAttributes(Context, ID);
    Ordered |= !Attrs.hasAttribute(Attribute::NoSync);
    Hidden |=
        Attrs.getMemoryEffects().getModRef(IRMemLocation::InaccessibleMem);
  }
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
  void add(LLVMContext &Context, const O &Facts) {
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
      // A fence is an access to each memory.
      if (Name == "G_FENCE")
        Ordered = Loads = Stores = true;
      Ordered |= Name.starts_with("INLINEASM");
      for (const auto &Op : Operands) {
        Undefined |= obj(Op).getBoolean("undef").value_or(false);
        if (auto ID = obj(Op).getInteger("intrinsicID"))
          addIntrinsic(Context, Intrinsic::ID(*ID));
        // The caller gives the objects with a negative index.
        StackInputs |= obj(Op).getInteger("frameIndex").value_or(0) < 0;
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
        Allocas |= Alloca;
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

// No execution comes to this block.
bool isUnreached(const BasicBlock &B) {
  return !B.isEntryBlock() && pred_empty(&B);
}

// The value without the constant offsets and the casts of an address.
const Value *baseOf(const Value *Pointer, const DataLayout &Layout,
                    uint64_t &Offset) {
  APInt Sum(Layout.getIndexTypeSizeInBits(Pointer->getType()), 0);
  const auto *Base = Pointer->stripAndAccumulateConstantOffsets(
      Layout, Sum, /*AllowNonInbounds=*/true);
  Offset = Sum.getSExtValue();
  return Base;
}

// The address is in an alloca of the function. The attributes about memory do
// not count these accesses (LangRef, "memory(...)").
bool isOwnMemory(const Value *Pointer) {
  for (;;) {
    Pointer = Pointer->stripPointerCasts();
    const auto *Address = dyn_cast<GEPOperator>(Pointer);
    if (!Address)
      return isa<AllocaInst>(Pointer);
    Pointer = Address->getPointerOperand();
  }
}

// The block is on a cycle of the function.
bool isOnCycle(const BasicBlock &B) {
  SmallPtrSet<const BasicBlock *, 16> Seen;
  SmallVector<const BasicBlock *> Work(successors(&B));
  while (!Work.empty()) {
    const BasicBlock *Next = Work.pop_back_val();
    if (Next == &B)
      return true;
    if (Seen.insert(Next).second)
      llvm::append_range(Work, successors(Next));
  }
  return false;
}

// Each use of the alloca is a load, a store or a marker of its lifetime.
// Constant offsets are permitted. Each other use can hide an access.
bool findAccesses(const Value &Address,
                  SmallVectorImpl<const Instruction *> &To,
                  SmallVectorImpl<const LifetimeIntrinsic *> &Markers) {
  return llvm::all_of(Address.uses(), [&](const Use &U) {
    const auto *I = dyn_cast<Instruction>(U.getUser());
    if (!I)
      return false;
    if (const auto *Marker = dyn_cast<LifetimeIntrinsic>(I))
      Markers.push_back(Marker);
    else if (isa<LoadInst>(I) ||
             (isa<StoreInst>(I) &&
              U.getOperandNo() == StoreInst::getPointerOperandIndex()))
      To.push_back(I);
    else if (const auto *Offset = dyn_cast<GetElementPtrInst>(I))
      return Offset->hasAllConstantIndices() &&
             findAccesses(*Offset, To, Markers);
    else
      return false;
    return true;
  });
}

// The object is alive at each access to it. LangRef, "Object Lifetime": "It is
// undefined behavior to access an allocated object that isn't alive", but a
// load from a stack object outside of its lifetime gives poison.
// "llvm.lifetime.start": the object "is initially marked as dead. After
// 'llvm.lifetime.start', the stack object is marked as alive and has an
// uninitialized value". "llvm.lifetime.end": the object "becomes dead after the
// call". The operand of a marker is the alloca, so it has the complete object.
//
// The accesses are in one block, between the only two markers. The block is not
// on a cycle, so each marker executes one time or not at all.
bool isAliveAtAccesses(const AllocaInst &Object) {
  SmallVector<const Instruction *> To;
  SmallVector<const LifetimeIntrinsic *> Markers;
  if (!findAccesses(Object, To, Markers) || Markers.size() != 2)
    return false;
  const auto *Start = Markers[0], *End = Markers[1];
  const BasicBlock *B = Start->getParent();
  if (B != End->getParent())
    return false;
  if (End->comesBefore(Start))
    std::swap(Start, End);
  return Start->getIntrinsicID() == Intrinsic::lifetime_start &&
         End->getIntrinsicID() == Intrinsic::lifetime_end && !isOnCycle(*B) &&
         llvm::all_of(To, [&](const Instruction *I) {
           return I->getParent() == B && Start->comesBefore(I) &&
                  I->comesBefore(End);
         });
}

// Add what the LLVM IR body does. The compiler can remove an access or a call,
// and an attribute is a premise for each of them. An intrinsic that is not in
// harmlessIntrinsic is open, so its calls do not count here.
void addBody(BodyUse &Use, const Function &F) {
  for (const BasicBlock &B : F) {
    if (isUnreached(B))
      continue;
    for (const Instruction &I : B) {
      const auto *Call = dyn_cast<CallBase>(&I);
      if (auto ID = Call ? Call->getIntrinsicID() : Intrinsic::not_intrinsic)
        Use.addIntrinsic(F.getContext(), ID);
      else if (Call)
        Use.Calls = true;
      const auto *Block = dyn_cast<MemIntrinsic>(&I);
      Use.Ordered |=
          I.isVolatile() || I.isAtomic() || (Block && Block->isVolatile());
      if (!I.mayReadOrWriteMemory() ||
          (Call && Call->onlyAccessesInaccessibleMemory()))
        continue;
      auto Add = [&](const Value *Pointer) {
        if (Pointer && isOwnMemory(Pointer)) {
          Use.Allocas = true;
          return;
        }
        Use.Loads |= I.mayReadFromMemory();
        Use.Stores |= I.mayWriteToMemory();
      };
      if (!Call) {
        const Value *Pointer = getLoadStorePointerOperand(&I);
        if (isa<AtomicCmpXchgInst, AtomicRMWInst>(I))
          Pointer = I.getOperand(0);
        Add(Pointer);
        continue;
      }
      if (!Call->getIntrinsicID())
        Add(nullptr);
      for (const Value *Arg : Call->args())
        if (Arg->getType()->isPointerTy())
          Add(Arg);
    }
  }
}

// An access of the LLVM IR body. The behavior is undefined if the address does
// not have the alignment, or if an object does not have all bytes.
struct IRAccess {
  const Value *Base;
  uint64_t Offset, Size, Align;
  unsigned Space, Block;
  bool Load, Store;
};

struct Reader {
  const Function &F;
  // The effects of the machine code of the two sides.
  const BodyUse &Use;
  // These and the effects of the LLVM IR body of this side.
  const BodyUse &Effects;
  bool Interface;
  // Each side has an IR function with only unreachable.
  bool Stubs;
  Triple Target;
  std::set<std::string> Open, Unlike, Statements, Body, Pointers;
  std::set<uint64_t> Offsets;
  std::vector<IRAccess> Accesses;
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
      return !Effects.Calls;
    // The bits above the type are not zero or sign bits. There are none here.
    case Attribute::ZExt:
    case Attribute::SExt:
      return fillsRegisters(Ty);
    case Attribute::Alignment:
      return Attr.getValueAsInt() == 1;
    case Attribute::DeadOnReturn:
      return !Effects.Stores || Attr.getValueAsInt() == 0;
    case Attribute::NoAlias:
    case Attribute::ReadNone:
      return !Effects.memory();
    case Attribute::ReadOnly:
    case Attribute::Writable:
      return !Effects.Stores;
    case Attribute::WriteOnly:
      return !Effects.Loads;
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
    if (Effects.Calls || !(Attr.hasAttribute(Attribute::WillReturn) ||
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

  bool harmlessMemory(MemoryEffects Permitted) const {
    for (auto Where : MemoryEffects::locations()) {
      auto Allowed = Permitted.getModRef(Where);
      if (Where == IRMemLocation::InaccessibleMem) {
        if ((Effects.Hidden | Allowed) != Allowed)
          return false;
        continue;
      }
      if ((Effects.Loads && !isRefSet(Allowed)) ||
          (Effects.Stores && !isModSet(Allowed)))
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
      return !Effects.Calls;
    // The machine code returns if it has no cycle and no call. body() has the
    // loops and the calls that only the LLVM IR has.
    case Attribute::WillReturn:
    case Attribute::MustProgress:
      return !Effects.Calls && !Effects.Loops;
    case Attribute::NoSync:
      return !Effects.Calls && !Effects.Ordered;
    case Attribute::Memory:
      return !Effects.Calls && harmlessMemory(Attr.getMemoryEffects());
    // The driver reads these: fpEnvironment (Canonicalize.cpp) and the claim of
    // a scalable vector (Binding.cpp).
    case Attribute::DenormalFPEnv:
    case Attribute::VScaleRange:
      return true;
    // More executions of the body are defined.
    case Attribute::NullPointerIsValid:
      return !Use.memory();
    default:
      return false;
    }
  }

  // The claim is about the machine code. The body can say more about a value
  // than the machine code. Its calls of intrinsics, its terminators, the
  // metadata of an instruction and the attributes of the result of a call are
  // open, unless a list below has them.
  void body() {
    SmallVector<StringRef> Kinds;
    F.getContext().getMDKindNames(Kinds);
    auto Add = [&](const Twine &Fact) {
      Open.insert((Fact + " in the LLVM IR").str());
      // The text does not have the condition or the operands.
      Unlike.insert((Fact + " in the LLVM IR").str());
    };
    // For these facts the tool compares the two bodies.
    auto Compare = [&](const Twine &Fact) {
      Body.insert((Fact + " in the LLVM IR").str());
    };
    auto Limit = [&](const Twine &Fact) {
      Open.insert((Fact + " in the LLVM IR").str());
      Compare(Fact);
    };
    bool Cycle = false;
    for (auto It = scc_begin(&F); !It.isAtEnd(); ++It)
      Cycle |= It.hasCycle();
    // The compiler can remove a loop that must end, and then its condition of
    // the end has no machine code. A loop of the machine code can be another
    // loop, and nothing here compares them.
    if (Cycle && (F.hasFnAttribute(Attribute::WillReturn) ||
                  F.hasFnAttribute(Attribute::MustProgress)))
      Limit("a loop that must end");
    if (isStub(F) && !Stubs)
      Limit("a body with only unreachable");
    for (const BasicBlock &B : F) {
      if (isUnreached(B))
        continue;
      // After a call that does not return, no execution comes to the end.
      bool Ended = false;
      for (const Instruction &I : B) {
        SmallVector<std::pair<unsigned, MDNode *>> Metadata;
        I.getAllMetadataOtherThanDebugLoc(Metadata);
        for (const auto &Entry : Metadata) {
          StringRef Kind = Kinds[Entry.first];
          std::string Fact = ("!" + Kind + " of an instruction").str();
          if (Kind == "llvm.loop") {
            if (mustEnd(*Entry.second))
              Limit(Fact);
            else if (!hintsOnly(*Entry.second))
              Compare(Fact);
          } else if (Kind == "range") {
            Limit(Fact);
          } else if (isMemoryKind(Kind) && isCallerMemory(I)) {
            Compare(Fact);
          } else if (Kind == "noundef") {
            // The bytes of a counterexample are defined.
            Compare(Fact);
          } else if (!harmlessMetadata(Kind)) {
            Add(Fact);
          } else if (!silentMetadata(Kind)) {
            Compare(Fact);
          }
        }
        if (I.hasPoisonGeneratingFlags())
          Compare(Twine("a flag of ") + I.getOpcodeName());
        if (isa<FPMathOperator>(I) && I.getFastMathFlags().any())
          Compare(Twine("a fast-math flag of ") + I.getOpcodeName());
        if (!Ended)
          premises(I, Limit);
        if (const auto *Call = dyn_cast<CallBase>(&I)) {
          auto ID = Call->getIntrinsicID();
          // AMDGPUUnifyDivergentExitNodes writes this call in the place of
          // unreachable.
          if (ID == Intrinsic::amdgcn_unreachable) {
            if (!Ended)
              Limit("a branch to unreachable");
          } else if (ID == Intrinsic::assume) {
            Add("a call of llvm.assume");
          } else if (ID && !harmlessIntrinsic(*Call, ID)) {
            Limit("a call of " + Intrinsic::getBaseName(ID));
          }
          callAttributes(*Call, Compare);
          argumentAttributes(*Call, Limit, Compare);
          for (Attribute Attr : resultAttributes(*Call))
            if (!harmlessCallResult(*Call, Attr))
              Limit(Attr.getAsString() + " of the result of a call");
          // An execution that stays in the called function has undefined
          // behavior. A function with a body in this file is open.
          if (!Ended && F.hasFnAttribute(Attribute::WillReturn) &&
              !Call->hasFnAttr(Attribute::WillReturn))
            Limit("a call that must return");
          Ended |= Call->doesNotReturn();
        }
      }
    }
  }

  // Many MIR files have such a body for each function. It says nothing about
  // the inputs if the two sides have it.
  static bool isStub(const Function &F) {
    return !F.isDeclaration() && F.size() == 1 &&
           isa<UnreachableInst>(F.getEntryBlock().front());
  }

  static bool amountInRange(const Value *Amount) {
    unsigned Bits = Amount->getType()->getScalarSizeInBits();
    auto Small = [&](const Constant *C) {
      const auto *Number = dyn_cast_or_null<ConstantInt>(C);
      return Number && Number->getValue().ult(Bits);
    };
    const auto *C = dyn_cast<Constant>(Amount);
    if (!C)
      return false;
    if (const auto *Vector = dyn_cast<FixedVectorType>(C->getType()))
      return llvm::all_of(llvm::seq(Vector->getNumElements()), [&](unsigned I) {
        return Small(C->getAggregateElement(I));
      });
    return Small(C);
  }
  // The operation can give undef or poison for operands that are defined.
  // canCreateUndefOrPoison (ValueTracking.cpp) has the same list. It takes
  // noundef of the result of a call as true, and here noundef is the question.
  static bool createsPoison(const Instruction &I) {
    if (I.hasPoisonGeneratingAnnotations())
      return true;
    auto IndexInRange = [&](unsigned Operand) {
      auto *Vector = cast<VectorType>(I.getOperand(0)->getType());
      const auto *Index = dyn_cast<ConstantInt>(I.getOperand(Operand));
      return Index && Index->getValue().ult(
                          Vector->getElementCount().getKnownMinValue());
    };
    switch (I.getOpcode()) {
    case Instruction::Shl:
    case Instruction::LShr:
    case Instruction::AShr:
      return !amountInRange(I.getOperand(1));
    case Instruction::ExtractElement:
      return !IndexInRange(1);
    case Instruction::InsertElement:
      return !IndexInRange(2);
    case Instruction::ShuffleVector:
      return llvm::is_contained(cast<ShuffleVectorInst>(I).getShuffleMask(),
                                PoisonMaskElem);
    case Instruction::Call:
      switch (const auto &Call = cast<CallBase>(I); Call.getIntrinsicID()) {
      case Intrinsic::not_intrinsic:
        return true;
      case Intrinsic::ushl_sat:
      case Intrinsic::sshl_sat:
        return !amountInRange(Call.getArgOperand(1));
      // The results are the condition of the thread and a mask of the wave. The
      // operands of its threads give them.
      case Intrinsic::amdgcn_if:
      case Intrinsic::amdgcn_else:
      case Intrinsic::amdgcn_if_break:
      case Intrinsic::amdgcn_loop:
        return false;
      default:
        return !Call.hasFnAttr(Attribute::NoCreateUndefOrPoison);
      }
    // A result that is not in the range of the type is poison.
    case Instruction::FPToSI:
    case Instruction::FPToUI:
    // The address can have no meaning in the other address space.
    case Instruction::AddrSpaceCast:
      return true;
    case Instruction::FNeg:
    case Instruction::PHI:
    case Instruction::Select:
    case Instruction::ExtractValue:
    case Instruction::InsertValue:
    case Instruction::ICmp:
    case Instruction::FCmp:
    case Instruction::GetElementPtr:
      return false;
    default:
      return !I.isBinaryOp() && !I.isCast();
    }
  }
  static bool isDefined(const Constant *C) {
    if (isa<GlobalValue, ConstantInt, ConstantFP, ConstantPointerNull,
            ConstantAggregateZero, ConstantDataSequential>(C))
      return true;
    return isa<ConstantAggregate>(C) &&
           llvm::all_of(C->operand_values(), [](const Value *Part) {
             return isDefined(cast<Constant>(Part));
           });
  }
  // Can an instruction that writes to memory execute before the load? The
  // walk goes back over each edge, also over the edge of a loop. So it reads
  // the complete block of the load again if the block is in a loop. A volatile
  // or ordered load is itself such an instruction.
  static bool canFollowWrite(const LoadInst &Load) {
    auto Writes = [](const Instruction &I) { return I.mayWriteToMemory(); };
    const BasicBlock *Block = Load.getParent();
    if (Writes(Load) || std::any_of(Block->begin(), Load.getIterator(), Writes))
      return true;
    SmallVector<const BasicBlock *> Work{Block};
    SmallPtrSet<const BasicBlock *, 8> Seen;
    while (!Work.empty())
      for (const BasicBlock *Before : predecessors(Work.pop_back_val())) {
        if (!Seen.insert(Before).second)
          continue;
        if (llvm::any_of(*Before, Writes))
          return true;
        Work.push_back(Before);
      }
    return false;
  }
  // The value is not undef or poison for each input of the function. False is
  // always permitted.
  bool isDefined(const Value *V, SmallPtrSetImpl<const Value *> &Seen) const {
    if (const auto *C = dyn_cast<Constant>(V))
      return isDefined(C);
    // The entry contract gives each physical live-in a defined value.
    if (isa<Argument>(V))
      return !Interface;
    const auto *I = dyn_cast<Instruction>(V);
    if (!I)
      return false;
    if (isa<AllocaInst, FreezeInst>(I))
      return true;
    // The caller gives defined bytes, but the body can store poison. The first
    // bytes of an alloca and some bytes of a global variable are undefined, and
    // also those of the local memory of a kernel or a shader. A value that does
    // not fill its bytes is poison if one of the other bits is not zero. The
    // size of a structure or an array does not show this for its members.
    if (const auto *Load = dyn_cast<LoadInst>(I)) {
      const Value *Base = Load->getPointerOperand();
      while (const auto *Address = dyn_cast<GEPOperator>(Base))
        Base = Address->getPointerOperand();
      Type *Ty = I->getType();
      TypeSize Bits = F.getDataLayout().getTypeSizeInBits(Ty);
      unsigned Space = Load->getPointerAddressSpace();
      bool First = isEntryConvention(F.getCallingConv()) &&
                   (Space == AMDGPUAS::LOCAL_ADDRESS ||
                    Space == AMDGPUAS::PRIVATE_ADDRESS);
      return isa<Argument>(Base) && !Interface && !First &&
             (Ty->isIntOrIntVectorTy() || Ty->isFPOrFPVectorTy() ||
              Ty->isPtrOrPtrVectorTy()) &&
             !I->hasPoisonGeneratingAnnotations() && !Bits.isScalable() &&
             Bits.getFixedValue() % 8 == 0 && !canFollowWrite(*Load);
    }
    // Around a cycle, another operation must give the first poison.
    if (!Seen.insert(I).second)
      return true;
    return !createsPoison(*I) &&
           llvm::all_of(I->operand_values(),
                        [&](const Value *Op) { return isDefined(Op, Seen); });
  }
  bool isDefined(const Value *V) const {
    SmallPtrSet<const Value *, 8> Seen;
    return isDefined(V, Seen);
  }

  // The names of the options of a loop. The first operand is the loop, and a
  // source location is no option.
  static SmallVector<StringRef> loopOptions(const MDNode &Loop) {
    SmallVector<StringRef> Names;
    for (const MDOperand &Op : llvm::drop_begin(Loop.operands())) {
      const auto *Option = dyn_cast_or_null<MDNode>(Op.get());
      if (isa_and_nonnull<DILocation>(Option))
        continue;
      const auto *Name = Option && Option->getNumOperands()
                             ? dyn_cast<MDString>(Option->getOperand(0))
                             : nullptr;
      Names.push_back(Name ? Name->getString() : "");
    }
    return Names;
  }
  static bool mustEnd(const MDNode &Loop) {
    return llvm::is_contained(loopOptions(Loop), "llvm.loop.mustprogress");
  }
  // These options select a transformation that is always correct.
  // "llvm.loop.vectorize.enable" is not one of them: it also permits another
  // order of floating-point operations (LoopVectorizeHints::allowReordering).
  // A "followup" option has all options of the next loop.
  static bool hintsOnly(const MDNode &Loop) {
    return llvm::all_of(loopOptions(Loop), [](StringRef Name) {
      if (Name.contains("followup"))
        return false;
      return Name.starts_with("llvm.loop.unroll.") ||
             Name.starts_with("llvm.loop.unroll_and_jam.") ||
             Name == "llvm.loop.distribute.enable" ||
             Name == "llvm.loop.isvectorized" ||
             Name == "llvm.loop.peeled.count" ||
             Name == "llvm.loop.estimated_trip_count" ||
             Name == "llvm.loop.disable_nonforced" ||
             Name == "llvm.licm.disable";
    });
  }

  // The argument is in the input registers with each of its bits. Then a
  // counterexample can state that it is not null (EntryContract.NotNull). A
  // kernel loads its arguments, and a pointer to a copy is not an input.
  bool isInputPointer(const Argument &Arg) const {
    return Arg.getType()->isPointerTy() && !Interface &&
           F.getDataLayout().getPointerSizeInBits(0) == 64 &&
           !pointerUnits().empty() && !Arg.hasPointeeInMemoryValueAttr();
  }
  // The registers that the calling convention gives to a pointer of 64 bits.
  // GMIR/EntryContract.lean has the placements and their source in LLVM.
  StringRef pointerUnits() const {
    switch (F.getCallingConv()) {
    case CallingConv::C:
    case CallingConv::Fast:
      if (Target.isAArch64())
        return "whole";
      [[fallthrough]];
    case CallingConv::Cold:
    case CallingConv::AMDGPU_Gfx:
    case CallingConv::AMDGPU_VS:
    case CallingConv::AMDGPU_LS:
    case CallingConv::AMDGPU_HS:
    case CallingConv::AMDGPU_ES:
    case CallingConv::AMDGPU_GS:
    case CallingConv::AMDGPU_PS:
    case CallingConv::AMDGPU_CS:
      return Target.isAMDGCN() ? "words" : "";
    default:
      return "";
    }
  }
  // A reason why the address plus each of the offsets is not zero. Each other
  // value can be null, for example a loaded pointer or the result of an
  // operation. An address of getelementptr can wrap to null, and with inbounds
  // the result can be poison. A freeze of poison can select null. With Inputs,
  // an argument and a constant offset have a reason: the premise about the
  // offsets in it. A null pointer has no object, also with an offset, so each
  // base of an address needs a reason of its own.
  using OffsetSet = std::set<uint64_t>;
  bool isNotNull(const Value *V, const OffsetSet &Offsets,
                 DenseMap<const Value *, OffsetSet> &Seen,
                 OffsetSet *Inputs) const {
    bool Plain = Offsets == OffsetSet{0};
    if (isa<AllocaInst>(V))
      return Plain;
    // An undefined weak symbol and an absolute symbol can have the address
    // zero. isKnownNonZero (ValueTracking.cpp) has the same conditions.
    if (const auto *Global = dyn_cast<GlobalValue>(V))
      return Plain && !isa<GlobalAlias>(Global) &&
             !Global->isAbsoluteSymbolRef() &&
             !Global->hasExternalWeakLinkage();
    if (const auto *Arg = dyn_cast<Argument>(V)) {
      if (!Inputs || !isInputPointer(*Arg))
        return false;
      Inputs->insert(Offsets.begin(), Offsets.end());
      return true;
    }
    if (const auto *Address = dyn_cast<GetElementPtrInst>(V)) {
      const auto &Layout = F.getDataLayout();
      if (!Inputs || !Address->getType()->isPointerTy() ||
          Address->hasPoisonGeneratingFlags() ||
          Layout.getIndexSizeInBits(0) != 64)
        return false;
      APInt Step(64, 0);
      if (!Address->accumulateConstantOffset(Layout, Step))
        return false;
      OffsetSet Base{0};
      for (uint64_t Offset : Offsets)
        Base.insert(Offset + Step.getZExtValue());
      return isNotNull(Address->getPointerOperand(), Base, Seen, Inputs);
    }
    if (!isa<PHINode, SelectInst, FreezeInst, BitCastInst>(V))
      return false;
    // Around a cycle, another arm must give the first null.
    auto [Known, New] = Seen.try_emplace(V, Offsets);
    if (!New)
      return Known->second == Offsets;
    const auto *I = cast<Instruction>(V);
    if (isa<FreezeInst>(I) && !isDefined(I->getOperand(0)))
      return false;
    return llvm::all_of(
        llvm::drop_begin(I->operand_values(), isa<SelectInst>(I)),
        [&](const Value *Op) { return isNotNull(Op, Offsets, Seen, Inputs); });
  }
  // LangRef, section "Pointer Type": "Memory access through a
  // non-dereferenceable pointer is undefined behavior", and "Pointers with the
  // bit-value 0 are only assumed to be non-dereferenceable in address space 0,
  // unless the function is marked with the null_pointer_is_valid attribute".
  // So zero can be the address of an object in each other address space.
  // Return true if the premise about null has each of the offsets.
  bool address(const Value *Pointer, StringRef Use,
               function_ref<void(const Twine &)> Limit,
               const OffsetSet &Bytes) {
    if (!isDefined(Pointer))
      Limit(Use + " a pointer that can be poison or undef");
    if (NullPointerIsDefined(&F, Pointer->getType()->getPointerAddressSpace()))
      return false;
    OffsetSet Inputs;
    auto NotNull = [&](const OffsetSet &Offsets, OffsetSet *Inputs) {
      DenseMap<const Value *, OffsetSet> Seen;
      return isNotNull(Pointer, Offsets, Seen, Inputs);
    };
    if (NotNull({0}, nullptr))
      return false;
    auto Fact = Use + " a pointer that can be null";
    bool All = NotNull(Bytes, &Inputs);
    if (!All) {
      Inputs.clear();
      if (!NotNull({0}, &Inputs)) {
        Limit(Fact);
        return false;
      }
    }
    // For a proof the two sides must have the same body, as for an open fact.
    auto Text = (Fact + " in the LLVM IR").str();
    Pointers.insert(Text);
    Body.insert(Text);
    Offsets.insert(Inputs.begin(), Inputs.end());
    return All;
  }
  // The value depends on the address of an object whose size the caller does
  // not select. Another value comes from the caller: an argument, a loaded
  // value or the result of a call.
  static bool dependsOnObject(const Value *V,
                              SmallPtrSetImpl<const Value *> &Seen) {
    if (isa<AllocaInst, GlobalValue>(V))
      return true;
    const auto *U = dyn_cast<User>(V);
    if (!U || isa<LoadInst>(V) || !Seen.insert(V).second)
      return false;
    return llvm::any_of(U->operand_values(), [&](const Value *Op) {
      return dependsOnObject(Op, Seen);
    });
  }
  // The premises of an access: address() and the size, the alignment and the
  // object of the address.
  //
  // * A constant offset in a global variable or an alloca: LLVM has the size
  //   and the alignment.
  // * A variable offset in it, or a choice between two objects: open, because
  //   the claim has no object.
  // * An address from the caller: the caller selects the object, so only the
  //   alignment and the end of the address space stay. readIRFacts looks for an
  //   access of the machine code that has them.
  void access(const Instruction &I, const Value *Pointer, TypeSize Size,
              Align Alignment, bool Load, bool Store,
              function_ref<void(const Twine &)> Limit) {
    static constexpr StringRef Through = "an access through";
    const auto &Layout = F.getDataLayout();
    unsigned Space = Pointer->getType()->getPointerAddressSpace();
    if (Size.isScalable())
      Limit("an access with a scalable size");
    uint64_t Bytes = Size.getKnownMinValue();
    // Without an alignment, only the end of the address space is a premise. No
    // byte has the address zero, so the premise about null can have it. Two
    // offsets have no reason for an alloca and a global variable.
    OffsetSet All{0};
    if (Alignment == 1 && Bytes <= 16)
      for (uint64_t Byte = 1; Byte < Bytes; ++Byte)
        All.insert(Byte);
    if (address(Pointer, Through, Limit, All) && All.size() > 1)
      return;
    DenseMap<const Value *, uint64_t> Seen;
    // Alignment 1: each address can be the one of an object with one byte.
    if (!fitsObject(Pointer, 0, Bytes, Alignment, Store, Seen, Limit) ||
        (Alignment == 1 && Bytes <= 1))
      return;
    uint64_t Offset;
    const Value *Base = baseOf(Pointer, Layout, Offset);
    unsigned Block = std::distance(F.begin(), I.getParent()->getIterator());
    Accesses.push_back(
        {Base, Offset, Bytes, Alignment.value(), Space, Block, Load, Store});
  }
  // Compare the access with each object that LLVM knows. Return true if the
  // caller selects an address, so that the machine code must have the access.
  bool fitsObject(const Value *Pointer, uint64_t Distance, uint64_t Bytes,
                  Align Alignment, bool Store,
                  DenseMap<const Value *, uint64_t> &Seen,
                  function_ref<void(const Twine &)> Limit) {
    static constexpr StringRef Anywhere =
        "an access that can be outside of its object";
    const auto &Layout = F.getDataLayout();
    uint64_t Offset;
    const Value *Base = baseOf(Pointer, Layout, Offset);
    Offset += Distance;
    if (isa<AllocaInst, GlobalVariable>(Base)) {
      bool CanBeNull;
      uint64_t Object =
          Base->getPointerDereferenceableBytes(Layout, CanBeNull, nullptr);
      if (Offset > Object || Bytes > Object - Offset)
        Limit("an access outside of its object");
      if (commonAlignment(Base->getPointerAlignment(Layout), Offset) <
          Alignment)
        Limit("an access with a larger alignment than its object");
      // LangRef, section "Global Variables": the contents of a constant "will
      // never be modified".
      const auto *Global = dyn_cast<GlobalVariable>(Base);
      if (Store && Global && Global->isConstant())
        Limit("a store to a constant");
      return false;
    }
    if (isa<PHINode, SelectInst, FreezeInst>(Base)) {
      // Around a cycle, the offset must be the same.
      auto [Known, New] = Seen.try_emplace(Base, Offset);
      if (!New) {
        if (Known->second != Offset)
          Limit(Anywhere);
        return false;
      }
      const auto *I = cast<Instruction>(Base);
      if (isa<FreezeInst>(I) && !isDefined(I->getOperand(0)))
        Limit(Anywhere);
      bool Selected = false;
      for (const Value *Arm :
           llvm::drop_begin(I->operand_values(), isa<SelectInst>(I)))
        Selected |=
            fitsObject(Arm, Offset, Bytes, Alignment, Store, Seen, Limit);
      return Selected;
    }
    SmallPtrSet<const Value *, 8> Parts;
    if (isa<Constant>(Base) || dependsOnObject(Base, Parts)) {
      Limit(Anywhere);
      return false;
    }
    return true;
  }

  // Each lane is a constant that is not zero, and for a signed division not -1.
  // The least number divided by -1 has no result.
  static bool isDivisor(const Value *V, bool Signed) {
    const auto *C = dyn_cast<Constant>(V);
    auto Good = [&](const Constant *Lane) {
      const auto *Number = dyn_cast_or_null<ConstantInt>(Lane);
      return Number && !Number->isZero() && !(Signed && Number->isMinusOne());
    };
    if (!C)
      return false;
    if (const auto *Vector = dyn_cast<FixedVectorType>(C->getType()))
      return llvm::all_of(llvm::seq(Vector->getNumElements()), [&](unsigned I) {
        return Good(C->getAggregateElement(I));
      });
    return Good(C);
  }

  // The undefined behavior of one instruction. For an input that gives it, the
  // LLVM IR has no defined execution, and the machine code can show nothing of
  // it. So each operand that must be defined needs a reason (isDefined), and an
  // opcode that is not here is open. handleGuaranteedWellDefinedOps
  // (ValueTracking.cpp) has the same places, but only the pointer of cmpxchg
  // and atomicrmw. docs/supported.md has this list.
  void premises(const Instruction &I, function_ref<void(const Twine &)> Limit) {
    static constexpr StringRef Condition =
        "a branch on a value that can be poison or undef";
    auto Need = [&](bool Holds, StringRef Fact) {
      if (!Holds)
        Limit(Fact);
    };
    switch (I.getOpcode()) {
    // The attributes of the result are premises, and read() has the other ones.
    case Instruction::Ret:
      if (F.hasRetAttribute(Attribute::NoUndef))
        Need(isDefined(I.getOperand(0)),
             "a noundef result that can be poison or undef");
      return;
    // A branch without a condition.
    case Instruction::UncondBr:
      return;
    case Instruction::CondBr:
      return Need(isDefined(cast<CondBrInst>(I).getCondition()), Condition);
    case Instruction::Switch:
      return Need(isDefined(cast<SwitchInst>(I).getCondition()), Condition);
    // The compiler can remove a branch to this block and its condition. In the
    // first block, no execution is defined. body() has the rule for a stub.
    case Instruction::Unreachable:
      if (!isStub(F))
        Limit(I.getParent()->isEntryBlock() ? "an execution to unreachable"
                                            : "a branch to unreachable");
      return;
    case Instruction::UDiv:
    case Instruction::URem:
      return Need(isDivisor(I.getOperand(1), false),
                  "a division by a value that can be zero, poison or undef");
    case Instruction::SDiv:
    case Instruction::SRem:
      return Need(
          isDivisor(I.getOperand(1), true),
          "a division by a value that can be zero, -1, poison or undef");
    case Instruction::Load:
    case Instruction::Store:
      return access(I, getLoadStorePointerOperand(&I),
                    F.getDataLayout().getTypeStoreSize(getLoadStoreType(&I)),
                    getLoadStoreAlignment(&I), isa<LoadInst>(I),
                    isa<StoreInst>(I), Limit);
    // LangRef does not give a result for a comparison with poison.
    case Instruction::AtomicCmpXchg:
    case Instruction::AtomicRMW: {
      const auto *Exchange = dyn_cast<AtomicCmpXchgInst>(&I);
      access(I, I.getOperand(0),
             F.getDataLayout().getTypeStoreSize(I.getOperand(1)->getType()),
             Exchange ? Exchange->getAlign()
                      : cast<AtomicRMWInst>(I).getAlign(),
             true, true, Limit);
      return Need(llvm::all_of(llvm::drop_begin(I.operand_values()),
                               [&](const Value *V) { return isDefined(V); }),
                  "an atomic operation on a value that can be poison or undef");
    }
    case Instruction::Alloca:
      return Need(isa<ConstantInt>(cast<AllocaInst>(I).getArraySize()),
                  "an alloca with a variable size");
    case Instruction::Call:
      return callPremises(cast<CallBase>(I), Limit);
    // For poison or undef these give poison or undef, and createsPoison has the
    // operations that give it for other operands. The place that uses the
    // result has the premise.
    case Instruction::FNeg:
    case Instruction::Add:
    case Instruction::FAdd:
    case Instruction::Sub:
    case Instruction::FSub:
    case Instruction::Mul:
    case Instruction::FMul:
    case Instruction::FDiv:
    case Instruction::FRem:
    case Instruction::Shl:
    case Instruction::LShr:
    case Instruction::AShr:
    case Instruction::And:
    case Instruction::Or:
    case Instruction::Xor:
    case Instruction::GetElementPtr:
    case Instruction::Trunc:
    case Instruction::ZExt:
    case Instruction::SExt:
    case Instruction::FPToUI:
    case Instruction::FPToSI:
    case Instruction::UIToFP:
    case Instruction::SIToFP:
    case Instruction::FPTrunc:
    case Instruction::FPExt:
    case Instruction::PtrToInt:
    case Instruction::PtrToAddr:
    case Instruction::IntToPtr:
    case Instruction::BitCast:
    case Instruction::AddrSpaceCast:
    case Instruction::ICmp:
    case Instruction::FCmp:
    case Instruction::PHI:
    case Instruction::Select:
    case Instruction::ExtractElement:
    case Instruction::InsertElement:
    case Instruction::ShuffleVector:
    case Instruction::ExtractValue:
    case Instruction::InsertValue:
    case Instruction::Freeze:
    // The operation has no operand.
    case Instruction::Fence:
      return;
    // For example an indirect branch, whose address must be one of the listed
    // blocks, or a terminator that unwinds.
    default:
      Limit((I.isTerminator() ? "a terminator " : "an instruction ") +
            Twine(I.getOpcodeName()));
    }
  }

  // body() has the list of the intrinsics and the attributes of a call.
  void callPremises(const CallBase &Call,
                    function_ref<void(const Twine &)> Limit) {
    for (unsigned I = 0, E = Call.getNumOperandBundles(); I != E; ++I) {
      auto Bundle = Call.getOperandBundleAt(I);
      // These give a value to the runtime, or name the point of convergence.
      if (!Bundle.isDeoptOperandBundle() &&
          Bundle.getTagName() != "convergencectrl")
        Limit("an operand bundle " + Bundle.getTagName() + " of a call");
    }
    const Value *Called = Call.getCalledOperand()->stripPointerCasts();
    const auto *Callee = dyn_cast<Function>(Called);
    if (!Callee) {
      // An alias has a target in this file, and an ifunc has a resolver.
      if (isa<GlobalValue>(Called))
        Limit("a call of a function with a body in this file");
      else if (Call.isInlineAsm())
        Limit("inline assembly");
      else
        address(Called, "a call of", Limit, {0});
      return;
    }
    // An undefined weak function has the address zero.
    address(Callee, "a call of", Limit, {0});
    // The body can have undefined behavior or no end, and its attributes are
    // facts of it. The tool does not read them.
    if (!Callee->isDeclaration())
      Limit("a call of a function with a body in this file");
    if (Callee->getFunctionType() != Call.getFunctionType() ||
        Callee->getCallingConv() != Call.getCallingConv())
      Limit("a call with another type or convention than the function");
    if (!Callee->isIntrinsic())
      return;
    if (const auto *Memory = dyn_cast<AnyMemIntrinsic>(&Call)) {
      if (!isDefined(Memory->getLength()))
        Limit("a length that can be poison or undef");
      // Without a byte there is no access.
      const auto *Length = dyn_cast<ConstantInt>(Memory->getLength());
      if (Length && Length->isZero())
        return;
      if (Length && Length->getValue().getActiveBits() <= 32) {
        auto Size = TypeSize::getFixed(Length->getZExtValue());
        access(Call, Memory->getRawDest(), Size,
               Memory->getDestAlign().valueOrOne(), false, true, Limit);
        if (const auto *Move = dyn_cast<AnyMemTransferInst>(&Call))
          access(Call, Move->getRawSource(), Size,
                 Move->getSourceAlign().valueOrOne(), true, false, Limit);
        return;
      }
      Limit("an access with a variable size");
    }
    if (!Call.mayReadOrWriteMemory() || Call.onlyAccessesInaccessibleMemory())
      return;
    for (const Value *Arg : Call.args())
      if (Arg->getType()->isPointerTy()) {
        address(Arg, "an access through", Limit, {0});
        // These have no access. The lifetime has a rule of its own.
        if (!isa<LifetimeIntrinsic, AnyMemIntrinsic>(Call) &&
            Call.getIntrinsicID() != Intrinsic::ptr_annotation &&
            Call.getIntrinsicID() != Intrinsic::var_annotation)
          Limit("an access with an unknown size");
      }
  }

  // These say nothing about the behavior. Each other metadata of only the new
  // side prevents a proof, for example:
  //
  // * !tbaa, !tbaa.struct, !alias.scope, !noalias and !llvm.access.group: two
  //   accesses do not overlap or do not depend on each other.
  // * !invariant.load: the memory never changes.
  // * !mmra: it relaxes the order of an atomic operation or a fence.
  // * !amdgpu.uniform: the threads of a wave have equal values. The selection
  //   of a scalar instruction depends on it (AMDGPUInstrInfo::isUniformMMO).
  static bool silentMetadata(StringRef Kind) {
    static const StringSet<> Names{
        // Counts and locations of the source.
        "prof", "srcloc",
        // The cost of a branch.
        "unpredictable",
        // Text for remarks. "does not impact the semantics" (LangRef).
        "annotation",
        // A pass for a sanitizer does not add a check here.
        "nosanitize",
        // The cache does not keep the bytes. It does not change them.
        "nontemporal"};
    return Names.contains(Kind);
  }

  // These also say nothing about the behavior. An attribute of this list
  // selects a register, advises the compiler, or permits it less.
  static bool silentAttribute(Attribute Attr) {
    if (Attr.isStringAttribute()) {
      static const StringSet<> Names{
          // The machine facts of each side have the target and its state.
          "target-cpu", "target-features", "tune-cpu", "amdgpu-ieee",
          "amdgpu-dx10-clamp", "amdgpu-lds-size",
          // The frame, the registers and the schedule of a later pass.
          "frame-pointer", "stack-protector-buffer-size",
          "min-legal-vector-width", "no-jump-tables", "amdgpu-agpr-alloc",
          "amdgpu-num-sgpr", "amdgpu-num-vgpr", "amdgpu-memory-bound",
          "amdgpu-wave-limiter",
          // The model does not observe the exception flags.
          "no-trapping-math"};
      StringRef Name = Attr.getKindAsString();
      return Names.contains(Name) ||
             ((Name.ends_with("-fp-math") || Name == "less-precise-fpmad") &&
              Attr.getValueAsString() == "false");
    }
    switch (Attr.getKindAsEnum()) {
    case Attribute::InReg:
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
    // More executions are defined.
    case Attribute::NullPointerIsValid:
    // The mode of each side is in its claim (fpEnvironment).
    case Attribute::DenormalFPEnv:
      return true;
    default:
      return false;
    }
  }

  // The attributes of an argument exclude each input for which the value does
  // not have them. The machine code does not have this premise.
  void argumentAttributes(const CallBase &Call,
                          function_ref<void(const Twine &)> Limit,
                          function_ref<void(const Twine &)> Compare) const {
    const Function *Callee = Call.getCalledFunction();
    for (unsigned I = 0, E = Call.arg_size(); I != E; ++I) {
      auto Read = [&](AttributeSet Set, bool Same) {
        for (Attribute Attr : Set)
          if (!harmlessCallArgument(*Call.getArgOperand(I), Attr))
            Limit(Attr.getAsString() + " of an argument of a call");
          else if (!Same && !silentAttribute(Attr))
            Compare(Attr.getAsString() + " of an argument of a call");
      };
      Read(Call.getAttributes().getParamAttrs(I), false);
      if (Callee)
        Read(Callee->getAttributes().getParamAttrs(I), Callee->isIntrinsic());
    }
  }
  bool harmlessCallArgument(const Value &Arg, Attribute Attr) const {
    if (Attr.isStringAttribute())
      return false;
    switch (Attr.getKindAsEnum()) {
    // These select the register or its high bits, or the type of an operand.
    case Attribute::InReg:
    case Attribute::ZExt:
    case Attribute::SExt:
    case Attribute::NoExt:
    case Attribute::ElementType:
    case Attribute::ImmArg:
    // The callee keeps these. None is a premise for the value of the pointer.
    // For llvm.memcpy, noalias is one, and the call is open.
    case Attribute::Captures:
    case Attribute::NoAlias:
    case Attribute::NoFree:
    case Attribute::ReadNone:
    case Attribute::ReadOnly:
    case Attribute::WriteOnly:
      return true;
    case Attribute::Alignment:
      return Attr.getValueAsInt() == 1;
    case Attribute::NoUndef:
      return isDefined(&Arg);
    default:
      return false;
    }
  }

  // LLVM defines the result of an intrinsic, so its declaration adds nothing.
  static SmallVector<Attribute> resultAttributes(const CallBase &Call) {
    SmallVector<Attribute> Result;
    llvm::append_range(Result, Call.getAttributes().getRetAttrs());
    const Function *Callee = Call.getCalledFunction();
    if (Callee && !Callee->isIntrinsic())
      llvm::append_range(Result, Callee->getAttributes().getRetAttrs());
    return Result;
  }
  bool harmlessCallResult(const CallBase &Call, Attribute Attr) const {
    auto ID = Call.getIntrinsicID();
    // The definition of these operations gives the range of the result.
    if (Attr.hasAttribute(Attribute::Range))
      return ID == Intrinsic::ctlz || ID == Intrinsic::cttz ||
             ID == Intrinsic::ctpop;
    if (!Attr.hasAttribute(Attribute::NoUndef))
      return false;
    // Another module selects a defined result.
    if (!ID) {
      const Function *Callee = Call.getCalledFunction();
      return Callee && Callee->isDeclaration();
    }
    return !createsPoison(Call) &&
           llvm::all_of(Call.args(),
                        [&](const Value *Arg) { return isDefined(Arg); });
  }

  // The attributes of the call, of its result and of the declaration of its
  // callee. LLVM gives an intrinsic the same declaration in each module.
  static void callAttributes(const CallBase &Call,
                             function_ref<void(const Twine &)> Compare) {
    SmallVector<AttributeList, 2> Lists{Call.getAttributes()};
    const Function *Callee = Call.getCalledFunction();
    if (Callee && !Callee->isIntrinsic())
      Lists.push_back(Callee->getAttributes());
    for (const AttributeList &List : Lists)
      for (const AttributeSet &Set : {List.getRetAttrs(), List.getFnAttrs()})
        for (Attribute Attr : Set)
          if (!silentAttribute(Attr))
            Compare(Attr.getAsString() + " of a call");
  }

  // One text for two bodies that state the same facts. A body refers to types,
  // global variables and other functions, so the text has the content of each
  // of them. A number of a metadata node or of an
  // attribute group belongs to its module, so the text has their content.
  class BodyText {
    ModuleText &Printed;
    std::string Text;
    raw_string_ostream OS{Text};
    SmallSetVector<const GlobalValue *, 8> Reached;
    SmallPtrSet<const Constant *, 16> Seen;
    DenseMap<const Metadata *, unsigned> Nodes;
    SmallVector<StringRef> Kinds;

    // The name of a type does not have its content.
    void type(Type *Ty) {
      if (!hasNamedType(Ty))
        return;
      if (auto *Struct = dyn_cast<StructType>(Ty))
        OS << (Struct->isOpaque()   ? "opaque{"
               : Struct->isPacked() ? "<{"
                                    : "{");
      for (Type *Part : Ty->subtypes()) {
        Part->print(OS, false, /*NoDetails=*/true);
        type(Part);
        OS << ' ';
      }
      OS << '}';
    }
    void attributes(const AttributeList &List) {
      List.print(OS);
      for (unsigned Index : List.indexes())
        for (Attribute Attr : List.getAttributes(Index))
          if (Attr.isTypeAttribute() && Attr.getValueAsType())
            type(Attr.getValueAsType());
    }
    void node(const Metadata *Node) {
      if (const auto *String = dyn_cast_or_null<MDString>(Node)) {
        OS << toHex(String->getString()) << "s ";
      } else if (const auto *Value = dyn_cast_or_null<ValueAsMetadata>(Node)) {
        Value->getValue()->printAsOperand(OS);
        operand(Value->getValue());
        OS << ' ';
      } else if (const auto *Tuple = dyn_cast_or_null<MDNode>(Node)) {
        auto [It, New] = Nodes.try_emplace(Node, Nodes.size());
        OS << Tuple->getMetadataID() << ':' << It->second;
        if (New && !isa<DILocation>(Tuple)) {
          OS << (Tuple->isDistinct() ? "d(" : "(");
          for (const MDOperand &Op : Tuple->operands())
            node(Op.get());
          OS << ')';
        }
        OS << ' ';
      } else {
        OS << "none ";
      }
    }
    void metadata(ArrayRef<std::pair<unsigned, MDNode *>> Entries) {
      for (const auto &Entry : Entries)
        if (Entry.first != LLVMContext::MD_dbg &&
            !silentMetadata(Kinds[Entry.first])) {
          OS << Kinds[Entry.first] << ' ';
          node(Entry.second);
        }
    }
    void operand(const Value *V) {
      type(V->getType());
      if (const auto *Data = dyn_cast<MetadataAsValue>(V))
        node(Data->getMetadata());
      if (const auto *Address = dyn_cast<GEPOperator>(V))
        type(Address->getSourceElementType());
      const auto *C = dyn_cast<Constant>(V);
      if (const auto *Global = dyn_cast<GlobalValue>(V))
        Reached.insert(Global);
      else if (C && Seen.insert(C).second)
        for (const Value *Op : C->operand_values())
          operand(Op);
    }
    void instruction(const Instruction &I) {
      SmallVector<std::pair<unsigned, MDNode *>> Entries;
      I.getAllMetadataOtherThanDebugLoc(Entries);
      metadata(Entries);
      if (const auto *Call = dyn_cast<CallBase>(&I))
        attributes(Call->getAttributes());
      type(I.getType());
      if (const auto *Address = dyn_cast<GEPOperator>(&I))
        type(Address->getSourceElementType());
      if (const auto *Alloca = dyn_cast<AllocaInst>(&I))
        type(Alloca->getAllocatedType());
      for (const Value *Op : I.operand_values())
        operand(Op);
      OS << '\n';
    }
    void global(const GlobalValue &Global, bool First) {
      // The facts of the compared function have its own attributes, so its
      // first line does not count.
      const auto &Lines = Printed.read(Global);
      if (!First)
        OS << Lines.Head;
      OS << Lines.Rest;
      type(Global.getValueType());
      if (const auto *Object = dyn_cast<GlobalObject>(&Global);
          Object && !First) {
        SmallVector<std::pair<unsigned, MDNode *>> Entries;
        Object->getAllMetadata(Entries);
        metadata(Entries);
        if (const Comdat *Group = Object->getComdat())
          Group->print(OS);
      }
      if (const auto *Variable = dyn_cast<GlobalVariable>(&Global))
        OS << Variable->getAttributes().getAsString();
      // The initializer, the target of an alias, or the personality.
      for (const Value *Op : Global.operand_values())
        operand(Op);
      const auto *Body = dyn_cast<Function>(&Global);
      if (!Body)
        return;
      if (!First)
        attributes(Body->getAttributes());
      for (const Argument &Arg : Body->args()) {
        Arg.printAsOperand(OS);
        OS << '\n';
      }
      for (const Instruction &I : instructions(*Body))
        instruction(I);
    }

  public:
    BodyText(ModuleText &Printed) : Printed(Printed) {}
    std::string read(const Function &F) {
      F.getContext().getMDKindNames(Kinds);
      Reached.insert(&F);
      // The list grows in this loop.
      for (unsigned I = 0; I != Reached.size(); ++I)
        global(*Reached[I], I == 0);
      return Text;
    }
  };

  // The IRTranslator gives a call of a listed intrinsic one of these results.
  // Each other intrinsic is open, for example llvm.assume, llvm.invariant.start
  // and llvm.experimental.noalias.scope.decl.
  bool harmlessIntrinsic(const CallBase &Call, Intrinsic::ID ID) const {
    switch (ID) {
    // The execution ends here for each value. The machine code has the trap.
    case Intrinsic::trap:
    // The operand is only the number of the failed check in the trap.
    case Intrinsic::ubsantrap:
    // The thread ends here for each value.
    case Intrinsic::amdgcn_endpgm:
    // This is llvm.cond.loop(true). An execution that comes here stays in a
    // loop without an end, so the call excludes no input.
    case Intrinsic::looptrap:
    // The execution continues after this trap.
    case Intrinsic::debugtrap:
    // The call reads its operands, and each value of them is permitted.
    case Intrinsic::fake_use:
    // The operands are constants for the profile, and none is a program value.
    case Intrinsic::pseudoprobe:
    // These calls have no effect.
    case Intrinsic::donothing:
    case Intrinsic::sideeffect:
    // Debug data.
    case Intrinsic::dbg_assign:
    case Intrinsic::dbg_declare:
    case Intrinsic::dbg_label:
    case Intrinsic::dbg_value:
    // The result is the first operand. The expected value is a probability.
    case Intrinsic::expect:
    case Intrinsic::expect_with_probability:
    // The result is the first operand. The text is for a tool.
    case Intrinsic::annotation:
    case Intrinsic::ptr_annotation:
    case Intrinsic::var_annotation:
      return true;
    // The bytes of the object are undefined outside of its lifetime. If one
    // alloca has markers, each of them must have two.
    case Intrinsic::lifetime_start:
    case Intrinsic::lifetime_end:
      return llvm::all_of(instructions(F),
                          [](const Instruction &I) {
                            const auto *Object = dyn_cast<AllocaInst>(&I);
                            return !Object || isAliveAtAccesses(*Object);
                          }) &&
             isa<AllocaInst>(Call.getArgOperand(0));
    // If the flag is set, the least number or zero gives poison. After the
    // legalizer the machine code can give this input a value.
    case Intrinsic::abs:
    case Intrinsic::ctlz:
    case Intrinsic::cttz:
      return cast<ConstantInt>(Call.getArgOperand(1))->isZero();
    // The same for a large amount or index.
    case Intrinsic::ushl_sat:
    case Intrinsic::sshl_sat:
    case Intrinsic::vector_extract:
    case Intrinsic::vector_insert:
      return !createsPoison(Call);
    // One generic instruction calculates the result, and it has all operands of
    // the call.
    case Intrinsic::ctpop:
    case Intrinsic::bitreverse:
    case Intrinsic::bswap:
    case Intrinsic::fshl:
    case Intrinsic::fshr:
    case Intrinsic::umin:
    case Intrinsic::umax:
    case Intrinsic::smin:
    case Intrinsic::smax:
    case Intrinsic::umulh:
    case Intrinsic::smulh:
    case Intrinsic::ucmp:
    case Intrinsic::scmp:
    case Intrinsic::uadd_sat:
    case Intrinsic::sadd_sat:
    case Intrinsic::usub_sat:
    case Intrinsic::ssub_sat:
    case Intrinsic::uadd_with_overflow:
    case Intrinsic::sadd_with_overflow:
    case Intrinsic::usub_with_overflow:
    case Intrinsic::ssub_with_overflow:
    case Intrinsic::umul_with_overflow:
    case Intrinsic::smul_with_overflow:
    case Intrinsic::ptrmask:
    // The same for a floating-point value. The flags are on the instruction.
    case Intrinsic::fabs:
    case Intrinsic::copysign:
    case Intrinsic::canonicalize:
    case Intrinsic::is_fpclass:
    case Intrinsic::minnum:
    case Intrinsic::maxnum:
    case Intrinsic::minimum:
    case Intrinsic::maximum:
    case Intrinsic::minimumnum:
    case Intrinsic::maximumnum:
    case Intrinsic::fma:
    case Intrinsic::fmuladd:
    case Intrinsic::sqrt:
    case Intrinsic::ldexp:
    case Intrinsic::frexp:
    case Intrinsic::modf:
    case Intrinsic::ceil:
    case Intrinsic::floor:
    case Intrinsic::trunc:
    case Intrinsic::rint:
    case Intrinsic::nearbyint:
    case Intrinsic::round:
    case Intrinsic::roundeven:
    case Intrinsic::fptosi_sat:
    case Intrinsic::fptoui_sat:
    // The approximate functions, also as one instruction.
    case Intrinsic::sin:
    case Intrinsic::cos:
    case Intrinsic::exp:
    case Intrinsic::exp2:
    case Intrinsic::log:
    case Intrinsic::log2:
    case Intrinsic::log10:
    case Intrinsic::pow:
    case Intrinsic::powi:
    // The same for a vector.
    case Intrinsic::vector_reduce_add:
    case Intrinsic::vector_reduce_mul:
    case Intrinsic::vector_reduce_and:
    case Intrinsic::vector_reduce_or:
    case Intrinsic::vector_reduce_xor:
    case Intrinsic::vector_reduce_umin:
    case Intrinsic::vector_reduce_umax:
    case Intrinsic::vector_reduce_smin:
    case Intrinsic::vector_reduce_smax:
    case Intrinsic::vector_reduce_fadd:
    case Intrinsic::vector_reduce_fmul:
    case Intrinsic::vector_reduce_fmin:
    case Intrinsic::vector_reduce_fmax:
    case Intrinsic::vector_reduce_fminimum:
    case Intrinsic::vector_reduce_fmaximum:
    case Intrinsic::stepvector:
    case Intrinsic::vscale:
    // These permit each two ranges. llvm.memcpy does not: the ranges must be
    // equal or have no common byte, and its loads and stores do not show this.
    case Intrinsic::memmove:
    case Intrinsic::memset:
    case Intrinsic::memset_inline:
    // The number of an input register. "amdgpu-flat-work-group-size" limits it.
    case Intrinsic::amdgcn_workitem_id_x:
    case Intrinsic::amdgcn_workitem_id_y:
    case Intrinsic::amdgcn_workitem_id_z:
    // The control flow of a wave. The machine code has a branch for it.
    case Intrinsic::amdgcn_if:
    case Intrinsic::amdgcn_else:
    case Intrinsic::amdgcn_if_break:
    case Intrinsic::amdgcn_loop:
    case Intrinsic::amdgcn_end_cf:
    // The thread waits, and no value changes.
    case Intrinsic::amdgcn_s_barrier:
    case Intrinsic::amdgcn_s_sleep:
    // The model has the instruction for each of these (Binding.cpp,
    // ScalarOps.cpp, ClosedRewrite.cpp, Tracking.cpp).
    case Intrinsic::amdgcn_readfirstlane:
    case Intrinsic::amdgcn_readlane:
    case Intrinsic::amdgcn_groupstaticsize:
    case Intrinsic::amdgcn_frexp_exp:
    case Intrinsic::amdgcn_frexp_mant:
    case Intrinsic::amdgcn_sffbh:
    case Intrinsic::amdgcn_cvt_pk_bf8_f32:
    case Intrinsic::amdgcn_cvt_pk_fp8_f32:
    case Intrinsic::riscv_orc_b:
    // The same for the saturating operations of RegisterBytes.cpp and the
    // stores of Interleave.cpp.
    case Intrinsic::aarch64_neon_facge:
    case Intrinsic::aarch64_neon_facgt:
    case Intrinsic::aarch64_neon_sqabs:
    case Intrinsic::aarch64_neon_sqneg:
    case Intrinsic::aarch64_neon_sqadd:
    case Intrinsic::aarch64_neon_uqadd:
    case Intrinsic::aarch64_neon_sqsub:
    case Intrinsic::aarch64_neon_uqsub:
    case Intrinsic::aarch64_neon_suqadd:
    case Intrinsic::aarch64_neon_usqadd:
    case Intrinsic::aarch64_neon_sqdmulh:
    case Intrinsic::aarch64_neon_sqrdmulh:
    case Intrinsic::aarch64_neon_sqrdmlah:
    case Intrinsic::aarch64_neon_sqrdmlsh:
    case Intrinsic::aarch64_neon_sshl:
    case Intrinsic::aarch64_neon_ushl:
    case Intrinsic::aarch64_neon_srshl:
    case Intrinsic::aarch64_neon_urshl:
    case Intrinsic::aarch64_neon_sqshl:
    case Intrinsic::aarch64_neon_uqshl:
    case Intrinsic::aarch64_neon_sqrshl:
    case Intrinsic::aarch64_neon_uqrshl:
    case Intrinsic::aarch64_neon_st2:
    case Intrinsic::aarch64_neon_st3:
    case Intrinsic::aarch64_neon_st4:
      return true;
    default:
      return false;
    }
  }

  // AMDGPUUsage: "Asserts a memory operation does not access bytes in host
  // memory, or remote connected peer device memory", and "Asserts a memory
  // access does not access bytes allocated in fine-grained allocated memory".
  static bool isMemoryKind(StringRef Kind) {
    return Kind == "amdgpu.no.remote.memory" ||
           Kind == "amdgpu.no.fine.grained.memory";
  }
  // The caller selects the memory of a global or flat pointer argument. The
  // claim has the address and the bytes, and no kind of memory. For each
  // counterexample, all memory of the caller can be coarse-grained memory of
  // this device, and then each of these facts is true. The loader selects the
  // memory of a global variable, and the host that of a byref argument.
  // This needs that no claim has the address of a global variable. With such
  // an address, a counterexample could need a pointer that is equal to it, and
  // the caller does not select that memory. Today each AMDGPU function with a
  // G_GLOBAL_VALUE is UNSUPPORTED. gmir validate accepts one for AArch64, but
  // it does not use these facts.
  static bool isCallerMemory(const Instruction &I) {
    const Value *Base = getLoadStorePointerOperand(&I);
    if (const auto *Update = dyn_cast<AtomicRMWInst>(&I))
      Base = Update->getPointerOperand();
    if (const auto *Exchange = dyn_cast<AtomicCmpXchgInst>(&I))
      Base = Exchange->getPointerOperand();
    if (!Base)
      return false;
    while (const auto *Address = dyn_cast<GEPOperator>(Base))
      Base = Address->getPointerOperand();
    const auto *Arg = dyn_cast<Argument>(Base);
    unsigned Space = Base->getType()->getPointerAddressSpace();
    return Arg && !Arg->hasPointeeInMemoryValueAttr() &&
           (Space == AMDGPUAS::FLAT_ADDRESS ||
            Space == AMDGPUAS::GLOBAL_ADDRESS);
  }

  static bool harmlessMetadata(StringRef Kind) {
    static const StringSet<> Names{
        // Debug data, profiles, sanitizers and inline assembly.
        "prof", "unpredictable", "nosanitize", "srcloc", "annotation",
        // The memory operand has these, and readIRFacts reads them there.
        "tbaa", "tbaa.struct", "alias.scope", "noalias", "nontemporal",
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
      for (Attribute Attr : Attrs.getParamAttrs(Arg.getArgNo())) {
        auto Name = Attr.getAsString() + " of argument " +
                    std::to_string(Arg.getArgNo());
        if (Attr.isStringAttribute() || !harmlessArgument(Attr, Arg.getType()))
          open(Attr, Name);
        else if (!silentAttribute(Attr))
          Statements.insert(Name);
      }
    for (Attribute Attr : Attrs.getRetAttrs())
      if (Attr.isStringAttribute() ||
          !harmlessResult(Attr, F.getReturnType())) {
        auto Name = Attr.getAsString() + " of the result";
        if (stateResult(Attr, F.getReturnType()))
          Result.Names.push_back(Name);
        else
          open(Attr, Name);
      } else if (!silentAttribute(Attr)) {
        Statements.insert(Attr.getAsString() + " of the result");
      }
    for (Attribute Attr : Attrs.getFnAttrs())
      if (!harmlessFunction(Attr)) {
        if (stateReturn(Attr))
          Result.Names.push_back(Attr.getAsString());
        else
          open(Attr, Attr.getAsString());
      } else if (!silentAttribute(Attr)) {
        Statements.insert(Attr.getAsString());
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

// The name of an argument or an instruction, as in the snapshot. Two functions
// with the same text have the same names.
using ValueName = std::pair<std::string, uint64_t>;
ValueName nameOf(const Function &F, const Value *V) {
  if (const auto *Arg = dyn_cast<Argument>(V))
    return {"argument", Arg->getArgNo()};
  uint64_t Position = 0;
  for (const Instruction &I : instructions(F)) {
    if (&I == V)
      break;
    ++Position;
  }
  return {"instruction", Position};
}

// An access of the machine code with an address from the LLVM IR.
struct MachineAccess {
  // The number of the instruction.
  uint64_t Row;
  ValueName Base;
  uint64_t Offset, Size, Alignment;
  unsigned Space;
  // The LLVM IR block, if only one machine block comes from it.
  std::optional<unsigned> Block;
  bool First, Load, Store;
};

// An older snapshot does not have the names, so it gives no access.
std::vector<MachineAccess> machineAccesses(const O &Facts, const Function &F) {
  std::vector<MachineAccess> Result;
  const auto &Blocks = array(Facts, "blocks");
  const auto *Objects = Facts.getArray("memoryObjects");
  if (snapshotVersion(Facts) < 21 || !Objects || Blocks.empty())
    return Result;
  std::map<unsigned, unsigned> Count;
  std::map<unsigned, unsigned> Origin;
  for (const auto &B : Blocks)
    if (auto Position = obj(B).getInteger("irBlock")) {
      ++Count[*Position];
      Origin[num(obj(B), "bb")] = *Position;
    }
  SmallVector<const Instruction *> Instructions;
  for (const Instruction &I : instructions(F))
    Instructions.push_back(&I);
  for (auto [Number, Row] : llvm::enumerate(array(Facts, "mi"))) {
    const auto &MI = obj(Row);
    if (flag(MI, "return") || flag(MI, "call"))
      continue;
    unsigned Block = num(MI, "bb");
    std::optional<uint64_t> Length;
    if (isBlock(str(MI, "mnemonic"))) {
      Length = blockLength(Facts, MI);
      // Without a byte there is no access.
      if (!Length || !*Length)
        continue;
    }
    for (const auto &V : array(MI, "memory")) {
      const auto &Mem = obj(V);
      const auto *Object = Mem.getObject("object");
      uint64_t Bytes, Alignment;
      int64_t Offset;
      if (!Object || str(*Object, "kind") != "ir" || !flag(Mem, "precise") ||
          !Mem.getString("bytes") || flag(Mem, "scalable") ||
          Mem.getString("bytes")->getAsInteger(10, Bytes) ||
          StringRef(str(Mem, "align")).getAsInteger(10, Alignment) ||
          StringRef(str(Mem, "offset")).getAsInteger(10, Offset))
        continue;
      Bytes = Length.value_or(Bytes);
      const auto *Name =
          obj((*Objects)[num(*Object, "local")]).getArray("value");
      if (!Name)
        continue;
      uint64_t Position = *(*Name)[1].getAsUINT64();
      const Value *Pointer = nullptr;
      if ((*Name)[0] == "argument") {
        if (Position < F.arg_size())
          Pointer = F.getArg(Position);
      } else if (Position < Instructions.size()) {
        Pointer = Instructions[Position];
      }
      if (!Pointer || !Pointer->getType()->isPointerTy())
        continue;
      uint64_t Constant;
      const auto *Base = baseOf(Pointer, F.getDataLayout(), Constant);
      if (!isa<Argument, Instruction>(Base))
        continue;
      unsigned Flags = num(Mem, "flags");
      auto From = Origin.find(Block);
      bool One = From != Origin.end() && Count[From->second] == 1;
      Result.push_back({Number, nameOf(F, Base), Constant + Offset, Bytes,
                        Alignment, unsigned(num(Mem, "addressSpace")),
                        One ? std::optional(From->second) : std::nullopt,
                        Block == num(obj(Blocks[0]), "bb"),
                        (Flags & MachineMemOperand::MOLoad) != 0,
                        (Flags & MachineMemOperand::MOStore) != 0});
    }
  }
  return Result;
}

// Each execution that comes to the access of the LLVM IR makes an access of the
// machine code with these bytes and at least this alignment. SameBody: the
// names of the instructions and the blocks have one meaning. Without it, only
// an argument has one. Rows gets the machine instructions that count.
bool hasAccess(const IRAccess &A, const ValueName &Base,
               ArrayRef<MachineAccess> Machine, bool SameBody,
               std::set<uint64_t> *Rows = nullptr) {
  bool Input = Base.first == "argument";
  if (!Input && !SameBody)
    return false;
  // The distance from the access of the LLVM IR.
  auto Distance = [&](const MachineAccess &M) {
    return static_cast<int64_t>(M.Offset - A.Offset);
  };
  uint64_t Alignment = 1;
  auto Covers = [&](bool MachineAccess::*Direction) {
    SmallVector<const MachineAccess *> Good;
    for (const auto &M : Machine)
      if (M.Base == Base && M.Space == A.Space && M.*Direction &&
          ((Input && M.First) || (SameBody && M.Block == A.Block))) {
        Good.push_back(&M);
        if (Rows)
          Rows->insert(M.Row);
        Alignment = std::max(Alignment, MinAlign(M.Alignment, Distance(M)));
      }
    uint64_t End = 0;
    for (bool More = true; More && End < A.Size;) {
      More = false;
      for (const auto *M : Good) {
        int64_t Start = Distance(*M);
        if (Start > static_cast<int64_t>(End) ||
            Start + static_cast<int64_t>(M->Size) <= static_cast<int64_t>(End))
          continue;
        End = Start + M->Size;
        More = true;
      }
    }
    return End >= A.Size;
  };
  return (!A.Load || Covers(&MachineAccess::Load)) &&
         (!A.Store || Covers(&MachineAccess::Store)) && Alignment >= A.Align;
}

constexpr StringRef LostAccess =
    "an access in the LLVM IR that the machine code does not have";

// The program of the old side has the accesses of these instructions. Only
// these two kinds of claims have the address and the alignment of an access.
bool claimsAccesses(const O &Binding, const std::set<uint64_t> &Rows) {
  const auto *Memory = Binding.getObject("memory");
  if (!Memory || (Memory->getString("model") != "sequential" &&
                  Memory->getString("model") != FloatFlowModel))
    return false;
  std::set<uint64_t> Claimed;
  if (const auto *List =
          obj(array(Binding, "effects")[0]).getArray("accessRows"))
    for (const auto &Row : *List)
      Claimed.insert(integer(Row));
  return llvm::all_of(Rows, [&](uint64_t Row) { return Claimed.count(Row); });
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
  std::unique_ptr<ModuleText> Printed;
};
ModuleCache::ModuleCache() = default;
ModuleCache::~ModuleCache() = default;

static std::string typeText(Type *Ty) {
  std::string Text;
  raw_string_ostream(Text) << *Ty;
  return Text;
}

ModuleText &ModuleCache::printed(const Module &M) {
  for (auto &[Text, Slot] : Entries)
    if (Slot->M.get() == &M) {
      if (!Slot->Printed)
        Slot->Printed = std::make_unique<ModuleText>(M);
      return *Slot->Printed;
    }
  llvm_unreachable("a module that this cache does not have");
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

// The triple and the data layout of the text. LLVM replaces the layout of a
// file before it reads the functions. A file without a layout has the one of
// the target.
static std::string writtenLayout(const O &Side) {
  const auto &Facts = object(Side, "facts");
  auto TT = str(Facts, "triple"), Target = str(Facts, "layout");
  auto File = Facts.getString("fileLayout").value_or("");
  return TT + '\n' +
         UpgradeDataLayoutString(File.empty() ? StringRef(Target) : File, TT);
}

IRFacts readIRFacts(const Pair &P, bool Interface, ModuleCache &Modules,
                    ArrayRef<Strings> Commands) {
  IRFacts Result;
  const O *Sides[] = {&obj(P.old), &obj(P.now)};
  BodyUse Use;
  LLVMContext Context;
  for (const auto *Side : Sides)
    Use.add(Context, object(*Side, "facts"));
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
  StringRef Units[2];
  std::set<std::string> BodyFacts[2];
  std::vector<IRAccess> Accesses[2];
  BodyUse Effects[2] = {Use, Use};
  for (unsigned I : {0u, 1u})
    if (Functions[I])
      addBody(Effects[I], *Functions[I]);
  bool Stubs = llvm::all_of(
      Functions, [](const Function *F) { return F && Reader::isStub(*F); });
  readMachine(Result, Parsed[0], Parsed[1], Shared);
  readCommands(Result, Commands, Functions, Shared);
  for (unsigned I : {0u, 1u}) {
    std::set<std::string> Open, Unlike;
    const Function *F = Functions[I];
    // An unnamed function has only its number in the machine code.
    if (!F) {
      Open.insert("no IR function with the name of the machine function");
    } else {
      Reader Read{*F,         Use,
                  Effects[I], Interface,
                  Stubs,      Triple(str(object(*Sides[I], "facts"), "triple")),
                  {}};
      Read.read();
      Open = std::move(Read.Open);
      Accesses[I] = std::move(Read.Accesses);
      auto Machine = machineAccesses(object(*Sides[I], "facts"), *F);
      // For a proof, the target side has the premise if its own machine code
      // has it.
      if (llvm::any_of(Accesses[I], [&](const IRAccess &A) {
            return !hasAccess(A, nameOf(*F, A.Base), Machine, true);
          }))
        Read.Body.insert(LostAccess.str());
      // One module gives each number and each name one meaning.
      if (Parsed[0] != Parsed[1])
        Unlike = std::move(Read.Unlike);
      Read.Statements.insert(Read.Body.begin(), Read.Body.end());
      Result.Statements[I].assign(Read.Statements.begin(),
                                  Read.Statements.end());
      BodyFacts[I] = std::move(Read.Body);
      Result.Result[I] = std::move(Read.Result);
      // The inputs of a claim are registers.
      if (Use.StackInputs)
        Open.insert(Read.Pointers.begin(), Read.Pointers.end());
      else
        Result.Pointers[I].assign(Read.Pointers.begin(), Read.Pointers.end());
      Result.Offsets.insert(Read.Offsets.begin(), Read.Offsets.end());
      if (!Read.Pointers.empty())
        Units[I] = Read.pointerUnits();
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
  if (Units[0].empty() || Units[1].empty() || Units[0] == Units[1])
    Result.PointerUnits = Units[Units[0].empty()];
  // The names of these facts do not have the instruction or the operands.
  // One module can come from two files with different layouts.
  bool SameBody =
      Functions[0] && Functions[1] &&
      !(BodyFacts[0].empty() && BodyFacts[1].empty() && Accesses[0].empty() &&
        Accesses[1].empty()) &&
      writtenLayout(*Sides[0]) == writtenLayout(*Sides[1]) &&
      (Parsed[0] == Parsed[1] ||
       Reader::BodyText(Modules.printed(*Parsed[0])).read(*Functions[0]) ==
           Reader::BodyText(Modules.printed(*Parsed[1])).read(*Functions[1]));
  // Two equal bodies have the same accesses, so this is no fact of one side.
  if (SameBody)
    for (unsigned I : {0u, 1u})
      if (llvm::is_contained(Result.Statements[I], LostAccess) &&
          !llvm::is_contained(Result.Statements[!I], LostAccess))
        Result.Statements[!I].push_back(LostAccess.str());
  // Two functions with the same type have each argument in the same registers.
  bool SameInputs =
      Functions[0] && Functions[1] &&
      (Parsed[0] == Parsed[1] ||
       (!llvm::any_of(Functions[0]->args(),
                      [](const Argument &Arg) {
                        return Reader::hasNamedType(Arg.getType());
                      }) &&
        typeText(Functions[0]->getFunctionType()) ==
            typeText(Functions[1]->getFunctionType())));
  for (unsigned Old : {0u, 1u}) {
    const auto &Facts = object(*Sides[Old], "facts");
    std::vector<MachineAccess> Machine;
    if (Functions[Old])
      Machine = machineAccesses(Facts, *Functions[Old]);
    for (unsigned I : {0u, 1u})
      for (const auto &A : Accesses[I]) {
        if (Result.AllAccesses.empty())
          Result.AllAccesses.push_back(
              "an access in the LLVM IR that the claim does not have");
        if ((I == Old || SameBody || SameInputs) &&
            hasAccess(A, nameOf(*Functions[I], A.Base), Machine,
                      I == Old || SameBody, &Result.AccessRows[Old]))
          continue;
        if (Result.Accesses[Old].empty())
          Result.Accesses[Old].push_back("an access in the LLVM IR that the "
                                         "old side of the claim does not have");
      }
  }
  if (Functions[0] && Functions[1] && !SameBody)
    for (unsigned I : {0u, 1u})
      for (const auto &Fact : BodyFacts[I])
        if (!llvm::is_contained(Result.Unlike[I], Fact))
          Result.Unlike[I].push_back(Fact);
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

void IRFacts::statePointers(O &Binding) const {
  if (!hasPointers())
    return;
  if (PointerUnits.empty())
    return;
  std::set<unsigned> Widths;
  if (const auto *List = Binding.getArray("widths"))
    for (const auto &Width : *List)
      Widths.insert(integer(Width));
  else if (const auto *Dag = Binding.getObject("dag");
           Binding.get("blocks") || (Dag && Dag->getArray("inputs")))
    for (auto [Width, Index] : entryRegisters(Binding))
      Widths.insert(Width);
  else
    // A store interleave and a register transfer have no list of inputs, and
    // their claims have no place for the premise.
    return;
  // GMIR.PointerUnits.reads. The kernel also checks it.
  bool Words = PointerUnits == "words";
  if (llvm::any_of(Widths, [&](unsigned Width) {
        return Words ? Width != 32 && Width != 64 : Width > 64;
      }))
    return;
  A List;
  for (uint64_t Offset : Offsets)
    if (Offset)
      List.push_back(std::to_string(Offset));
  Binding["notNull"] = O{{"units", PointerUnits}, {"offsets", std::move(List)}};
}

void IRFacts::limitChoices(O &Binding) const {
  if (ResultBits && (Binding.get("fixExtensions") || Binding.get("fixChoices")))
    Binding["resultBits"] = *ResultBits;
}

std::string IRFacts::pointerNames() const {
  std::set<std::string> All(Pointers[0].begin(), Pointers[0].end());
  All.insert(Pointers[1].begin(), Pointers[1].end());
  return llvm::join(All, ", ");
}

std::string IRFacts::refutationGap(const O &Binding, bool Total,
                                   bool Reverse) const {
  std::set<std::string> All(Open[0].begin(), Open[0].end());
  All.insert(Open[1].begin(), Open[1].end());
  const auto &Missing = claimsAccesses(Binding, AccessRows[Reverse])
                            ? Accesses[Reverse]
                            : AllAccesses;
  All.insert(Missing.begin(), Missing.end());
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
      if (!llvm::is_contained(Old, Fact) && !llvm::is_contained(Only, Fact))
        Only.push_back(Fact);
  };
  Add(Open[!Reverse], Open[Reverse]);
  Add(Statements[!Reverse], Statements[Reverse]);
  Add(Result[!Reverse].Names, Result[Reverse].Names);
  Add(Pointers[!Reverse], Pointers[Reverse]);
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
