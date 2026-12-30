//===- TextMIR.cpp - Normalize partial MIR blocks for review --------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "TextMIR.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Support/Regex.h"
#include <map>
#include <set>

namespace mir {
// Replace a private lane-zero insertion followed by extraction of that lane.
// Check the complete register use counts before discarding any definitions.
static O foldSplatSeeds(StringRef Text) {
  Regex Reg(VReg);
  SmallVector<StringRef> Match;
  DenseMap<StringRef, unsigned> Counts;
  StringRef Rest = Text;
  while (Reg.match(Rest, &Match)) {
    ++Counts[Match[0]];
    Rest = Rest.drop_front(Match[0].end() - Rest.begin());
  }
  SmallVector<StringRef> Lines;
  Text.split(Lines, '\n');
  Regex Seed(
      ("^" + VReg + R"(:_\((<vscale x [1-9][0-9]* x i64>)\) = G_IMPLICIT_DEF$)")
          .str());
  Regex Constant(
      ("^" + VReg + R"(:_\(i64\) = G_CONSTANT i64 (-?[0-9]+)$)").str());
  A Result;
  for (size_t I = 0; I < Lines.size(); ++I) {
    SmallVector<StringRef> Undef, Value, Index;
    if (I + 4 >= Lines.size() || !Seed.match(Lines[I], &Undef) ||
        !Constant.match(Lines[I + 1], &Value) ||
        !Constant.match(Lines[I + 2], &Index) || Index[2] != "0") {
      Result.push_back(Lines[I]);
      continue;
    }
    auto [Insert, Write] = Lines[I + 3].split(':');
    auto [Extract, Read] = Lines[I + 4].split(':');
    StringRef Type = Undef[2];
    if (!Reg.match(Insert, &Match) || Match[0] != Insert ||
        !Reg.match(Extract, &Match) || Match[0] != Extract ||
        Write != ("_(" + Type + ") = G_INSERT_VECTOR_ELT " + Undef[1] + ", " +
                  Value[1] + "(i64), " + Index[1] + "(i64)")
                     .str() ||
        Read != ("_(i64) = G_EXTRACT_VECTOR_ELT " + Insert + "(" + Type +
                 "), " + Index[1] + "(i64)")
                    .str()) {
      Result.push_back(Lines[I]);
      continue;
    }
    if (Counts[Undef[1]] != 2 || Counts[Value[1]] != 2 ||
        Counts[Index[1]] != 3 || Counts[Insert] != 2)
      return O{{"error", "shared insert/extract seed"}};
    Result.push_back((Extract + ":_(i64) = G_CONSTANT i64 " + Value[2]).str());
    I += 4;
  }
  return O{{"lines", std::move(Result)}};
}

static std::string
renameRegisters(StringRef Code, const DenseMap<StringRef, std::string> &Names) {
  SmallVector<StringRef> Match;
  Regex Reg(VReg);
  std::string Body;
  StringRef Rest(Code);
  while (Reg.match(Rest, &Match)) {
    StringRef Name = Match[0];
    Body += Rest.take_front(Name.begin() - Rest.begin());
    auto It = Names.find(Name);
    Body += It == Names.end() ? ("%v" + Name.drop_front()).str() : It->second;
    Rest = Rest.drop_front(Name.end() - Rest.begin());
  }
  Body += Rest;
  return Body;
}

static O textComputation(StringRef Text, bool Fixture) {
  SmallVector<StringRef> Lines, Match;
  Text.split(Lines, '\n');
  if (Lines.size() < 2 || Lines.back().empty() ||
      !Regex("^bb\\.[^:]+:$").match(Lines.front()))
    return O{{"error", "expected a single basic block"}};
  Regex Input(
      ("^" + VReg + ":_\\(" + RegType + "\\) = COPY (\\$[A-Za-z_0-9]+)$")
          .str());
  Regex Output(
      ("^(\\$[A-Za-z_0-9]+) = COPY " + VReg + "\\(" + RegType + "\\)$").str());
  Regex Copy(("^" + VReg + ":_\\(" + RegType + "\\) = COPY " + VReg + "\\(" +
              RegType + "\\)$")
                 .str());
  Regex Generic("^%.* = ([a-z]+ )*G_[A-Za-z_0-9]+ .*");
  Regex Unmodeled("::|\\$|(^|[^A-Za-z_0-9])(implicit|undef)([^A-Za-z_0-9]|$)");
  std::map<StringRef, std::pair<StringRef, StringRef>> Live, Outputs;
  std::string Code;
  StringRef Return;
  if (!Fixture || !Output.match(Lines.back()))
    Return = Lines.pop_back_val();
  for (StringRef Line : ArrayRef(Lines).drop_front()) {
    if (Line.starts_with("liveins:") && Code.empty() && Outputs.empty())
      continue;
    if (Code.empty() && Outputs.empty() && Input.match(Line, &Match) &&
        Live.try_emplace(Match[3], Match[1], Match[2]).second)
      continue;
    if (Output.match(Line, &Match) &&
        Outputs.try_emplace(Match[1], Match[2], Match[3]).second)
      continue;
    if (!Outputs.empty() ||
        (!Copy.match(Line) && (!Generic.match(Line) || Unmodeled.match(Line))))
      return O{{"error", "unmodeled instruction " + Line.str()}};
    Code += Line.str() + "\n";
  }
  if (Outputs.empty())
    return O{{"error", "missing output copies"}};
  if (!Return.empty()) {
    auto [Op, Args] = Return.split(' ');
    if (Op != "RET_ReallyLR" && Op != "PseudoRET" && Op != "RetRA" &&
        Op != "SI_RETURN")
      return O{{"error", "unmodeled return boundary"}};
    if (Op != Return) {
      std::set<StringRef> Seen;
      SmallVector<StringRef> Registers;
      Args.split(Registers, ", ");
      for (StringRef Arg : Registers) {
        if (!Arg.consume_front("implicit ") || !Outputs.count(Arg) ||
            !Seen.insert(Arg).second)
          return O{{"error", "unmodeled return boundary"}};
      }
      if (Seen.size() != Outputs.size())
        return O{{"error", "unmodeled return boundary"}};
    }
  }
  A Inputs, Results;
  std::string Header;
  DenseMap<StringRef, std::string> Names;
  for (const auto &[Phys, Port] : Live) {
    auto Name = "%in" + utostr(Inputs.size());
    if (!Names.try_emplace(Port.first, Name).second)
      return O{{"error", "duplicate live-in"}};
    Header +=
        ((Inputs.empty() ? "inputs " : ", ") + Name + ":_(" + Port.second + ")")
            .str();
    Inputs.push_back(A{Phys, Port.second});
  }
  for (const auto &[Phys, Port] : Outputs) {
    Code += ((Results.empty() ? "ret " : ", ") + Port.first).str();
    Results.push_back(A{Phys, Port.second});
  }
  return O{{"boundary", Return.empty() ? V(nullptr) : V(Return)},
           {"live", std::move(Inputs)},
           {"outputs", std::move(Results)},
           {"inputs", Header.empty() ? "" : Header + "\n"},
           {"body", renameRegisters(Code, Names) + "\n"}};
}

// AArch64 also uses 64-bit vector indices under ILP32.
static unsigned vectorIndexWidth(StringRef Arch) {
  if (Arch == "aarch64" || Arch == "aarch64_be" || Arch == "aarch64_32" ||
      Arch == "arm64" || Arch == "arm64_32" || Arch == "arm64e")
    return 64;
  if (Arch == "r600" || checkBackend(Arch) == "amd")
    return 32;
  return 0;
}

// Check the original definition before projection or folding can remove it.
static std::string checkIndices(ArrayRef<StringRef> Lines, StringRef Arch) {
  unsigned Width = vectorIndexWidth(Arch);
  if (!Width)
    return {};

  DenseMap<StringRef, StringRef> Types;
  Regex Definition((VReg + ":_\\(" + RegType + "\\)").str());
  SmallVector<StringRef> Match;
  for (StringRef Line : Lines) {
    while (Definition.match(Line, &Match)) {
      Types[Match[1]] = Match[2];
      Line = Line.drop_front(Match[0].end() - Line.begin());
    }
  }
  Regex Element(R"((^|[^a-zA-Z0-9_])G_(INSERT|EXTRACT)_VECTOR_ELT[[:space:]])");
  Regex Use(("^" + VReg + "(\\(" + RegType + "\\))?$").str());
  for (StringRef Line : Lines) {
    if (!Element.match(Line))
      continue;
    auto Index = Line.rsplit(',').second.trim();
    auto Type = Use.match(Index, &Match) ? Types.lookup(Match[1])
                                         : Index.split(' ').first;
    if (Type.empty() || !StringRef("isf").contains(Type.front()) ||
        Type.drop_front() != utostr(Width))
      return ("expected " + utostr(Width) + "-bit vector index for " + Arch)
          .str();
  }
  return {};
}

// Preserve exact payloads and signed zeros. The legacy 64-bit spelling of a
// single must represent an exact float and cannot specify a NaN payload.
static std::optional<APInt> floatBits(StringRef Format, StringRef Text) {
  const fltSemantics *Semantics = StringSwitch<const fltSemantics *>(Format)
                                      .Case("half", &APFloat::IEEEhalf())
                                      .Case("bfloat", &APFloat::BFloat())
                                      .Case("float", &APFloat::IEEEsingle())
                                      .Case("double", &APFloat::IEEEdouble())
                                      .Default(nullptr);
  if (!Semantics)
    return std::nullopt;
  const auto &Sem = *Semantics;
  unsigned Width = APFloat::semanticsSizeInBits(Sem);
  if (Text.consume_front("f0x") ||
      (Format == "half" && Text.consume_front("0xH")) ||
      (Format == "bfloat" && Text.consume_front("0xR"))) {
    if (Text.size() != Width / 4 || !llvm::all_of(Text, llvm::isHexDigit))
      return std::nullopt;
    return APInt(Width, Text, 16);
  }
  if (Width >= 32 && Regex("^0x[0-9a-fA-F]{16}$").match(Text)) {
    APFloat Value(APFloat::IEEEdouble(), APInt(64, Text.drop_front(2), 16));
    bool LosesInfo;
    if (Width == 32 && (Value.isNaN() ||
                        Value.convert(Sem, APFloat::rmNearestTiesToEven,
                                      &LosesInfo) != APFloat::opOK ||
                        LosesInfo))
      return std::nullopt;
    return Value.bitcastToAPInt();
  }

  SmallVector<StringRef> Match;
  bool Negative = Text.starts_with("-");
  if (Text == "+inf" || Text == "-inf")
    return APFloat::getInf(Sem, Negative).bitcastToAPInt();
  if (Text == "+qnan" || Text == "-qnan")
    return APFloat::getQNaN(Sem, Negative).bitcastToAPInt();
  if (Regex(R"(^[+-](s?)nan\(0x([0-9a-fA-F]+)\)$)").match(Text, &Match)) {
    uint64_t Bits;
    bool Signaling = !Match[1].empty();
    if (Match[2].getAsInteger(16, Bits) ||
        Bits >> (APFloat::semanticsPrecision(Sem) - 2) || (Signaling && !Bits))
      return std::nullopt;
    APInt Payload(Width, Bits);
    return (Signaling ? APFloat::getSNaN(Sem, Negative, &Payload)
                      : APFloat::getQNaN(Sem, Negative, &Payload))
        .bitcastToAPInt();
  }
  if (!Regex(R"(^[+-]?[0-9]+\.[0-9]*([eE][+-]?[0-9]{1,4})?$)").match(Text) &&
      !Regex(R"(^[+-]?0x[0-9a-fA-F]+\.[0-9a-fA-F]*p[+-]?[0-9]{1,5}$)")
           .match(Text))
    return std::nullopt;
  Text.consume_front("+");
  APFloat Value(Sem);
  auto Status = Value.convertFromString(Text, APFloat::rmNearestTiesToEven);
  if (!Status) {
    consumeError(Status.takeError());
    return std::nullopt;
  }
  if ((*Status & APFloat::opOverflow) ||
      ((*Status & APFloat::opUnderflow) && Value.isZero()))
    return std::nullopt;
  return Value.bitcastToAPInt();
}

static O lowerInstructions(ArrayRef<StringRef> Lines, StringRef Arch,
                           StringRef Text) {
  if (Text.contains("_VECTOR_ELT")) {
    if (auto Error = checkIndices(Lines, Arch); !Error.empty())
      return O{{"error", std::move(Error)}};
  }
  Regex GPR(("^" + VReg +
             R"(:gpr\(([si](1|8|16|32|64)|p0)\) = (COPY|G_[a-zA-Z_0-9]+) .+$)")
                .str());
  Regex Null(("^" + VReg + R"(:_\(p0\) = G_CONSTANT i64 0$)").str());
  Regex Compare(
      ("^" + VReg + R"(:_\((<([0-9]+) x [is](8|16|32|64)>)\) = (G_ICMP .+)$)")
          .str());
  Regex Select(("^(.+ = G_SELECT )" + VReg +
                R"(\((<([0-9]+) x [is](8|16|32|64)>)\)(, .+)$)")
                   .str());
  Regex BitOp(
      ("^" + VReg +
       R"(:_\((i[0-9]+)\) = G_INTRINSIC intrinsic\(@llvm\.(pext|pdep)\), )" +
       VReg + R"(\((i[0-9]+)\), )" + VReg + R"(\((i[0-9]+)\)$)")
          .str());
  Regex Target(" = (G_AMDGPU_[SU]M(IN|AX)3|G_ORC_B) ");
  Regex Shift(("^" + VReg +
               R"(:_\((<[0-9]+ x [is](8|16|32|64)>)\) = G_V([AL]SHR) )" + VReg +
               R"((\((<[^<>]+>)\))?, ([0-9]+)$)")
                  .str());
  Regex Byte(("^" + VReg +
              R"(:_\(([fs]32)\) = G_AMDGPU_CVT_F32_UBYTE([0-3]) )" + VReg +
              R"((\([is]32\))?$)")
                 .str());
  Regex FP(("^" + VReg + ":_\\(" + RegType +
            "\\) = G_FCONSTANT ([a-zA-Z_0-9]+) (.+)$")
               .str());

  std::string Prefix = "%lower";
  while (Text.contains(Prefix))
    Prefix += "_";
  bool Arm = Arch == "aarch64" || Arch == "arm64";
  bool AMD = checkBackend(Arch) == "amd";
  A Code, Expanded;
  SmallVector<StringRef> M;
  for (StringRef Source : Lines) {
    std::string Temp = Prefix + utostr(Code.size());
    std::string Line = Source.str();
    if (Arm && GPR.match(Line)) {
      Line.replace(Line.find(":gpr("), 5, ":_(");
      Expanded.push_back("typed general-purpose register");
    }
    // AArch64 represents true lanes by all ones and tests the low bit.
    if (Arm && Null.match(Line, &M)) {
      Line = (M[1] + ":_(p0) = G_INTTOPTR i64 0").str();
      Expanded.push_back("integral null pointer");
    } else if (Arm && Compare.match(Line, &M)) {
      Code.push_back((Temp + ":_(<" + M[3] + " x i1>) = " + M[5]).str());
      Line = (M[1] + ":_(" + M[2] + ") = G_SEXT " + Temp).str();
      Expanded.push_back("vector comparison mask");
    } else if (Arm && Select.match(Line, &M)) {
      Code.push_back((Temp + ":_(<" + M[4] + " x i1>) = G_TRUNC " + M[2] + "(" +
                      M[3] + ")")
                         .str());
      Line = (M[1] + Temp + M[6]).str();
      Expanded.push_back("vector condition low bit");
    } else if (BitOp.match(Line, &M) && M[2] == M[5] && M[2] == M[7]) {
      auto Op = "G_" + M[3].upper();
      Line = (M[1] + ":_(" + M[2] + ") = " + Op + " " + M[4] + "(" + M[2] +
              "), " + M[6] + "(" + M[2] + ")")
                 .str();
      Expanded.push_back(std::move(Op));
    } else if (Target.match(Line, &M)) {
      if (M[1] == "G_ORC_B") {
        if (Arch != "riscv32" && Arch != "riscv64")
          return O{{"error", "expected RISC-V triple"}};
      } else if (!AMD) {
        return O{{"error", "expected AMDGPU triple"}};
      }
      Expanded.push_back(M[1].str());
    } else if (Shift.match(Line, &M) && (M[7].empty() || M[7] == M[2])) {
      unsigned Amount, Width;
      if (Arch != "aarch64" || M[8].getAsInteger(10, Amount) ||
          M[3].getAsInteger(10, Width) || !Amount || Amount >= Width)
        return O{{"error", "unsupported vector shift"}};
      Code.push_back(
          (Temp + ":_(" + M[2] + ") = G_SPLAT_VECTOR i" + M[3] + " " + M[8])
              .str());
      Expanded.push_back(("G_V" + M[4]).str());
      Line = (M[1] + ":_(" + M[2] + ") = G_" + M[4] + " " + M[5] + ", " + Temp)
                 .str();
    } else if (Byte.match(Line, &M)) {
      if (!AMD)
        return O{{"error", "expected AMDGPU triple"}};
      Code.push_back((Temp + ":_(i32) = G_UBFX " + M[4] + ", i32 " +
                      utostr(8 * (M[3][0] - '0')) + ", i32 8")
                         .str());
      Expanded.push_back(("G_AMDGPU_CVT_F32_UBYTE" + M[3]).str());
      Line = (M[1] + ":_(" + M[2] + ") = G_UITOFP " + Temp).str();
    } else if (FP.match(Line, &M)) {
      // The text slice model accepts only explicitly typed half and
      // unambiguous 32- and 64-bit scalar formats.
      auto Keyword = StringSwitch<StringRef>(M[2])
                         .Case("f16", "half")
                         .Cases({"s32", "i32", "f32"}, "float")
                         .Cases({"s64", "i64", "f64"}, "double")
                         .Default("");
      if (Keyword != M[3])
        return O{{"error", "G_FCONSTANT format mismatch"}};
      auto Bits = floatBits(Keyword, M[4]);
      if (!Bits)
        return O{{"error", "invalid G_FCONSTANT literal or format"}};
      unsigned Width = Bits->getBitWidth();
      auto Hex = utohexstr(Bits->getZExtValue(), /*LowerCase=*/true, Width / 4);
      Line = (M[1] + ":_(" + M[2] + ") = G_CONSTANT i" + utostr(Width) + " 0x" +
              Hex)
                 .str();
      Expanded.push_back("G_FCONSTANT");
    }
    Code.push_back(std::move(Line));
  }
  return O{{"lines", std::move(Code)}, {"expanded", std::move(Expanded)}};
}

// Only report a change confined to memory operands. This comparison does
// not establish validity or equivalence of either access.
static O memoryChanges(const O &Request) {
  const A &Left = array(Request, "base");
  const A &Right = array(Request, "head");
  if (Left.size() != Right.size())
    return {};
  Regex Access("(^|[^A-Za-z_0-9])G_(([SZ]EXT)?LOAD|STORE) ");
  A Changes;
  for (size_t I = 0; I < Left.size(); ++I) {
    if (Left[I] == Right[I])
      continue;
    auto Before = Left[I].getAsString();
    auto After = Right[I].getAsString();
    if (!Before || !After || !Before->contains(" :: "))
      return {};
    auto [Op, Old] = Before->split(" :: ");
    auto [Other, New] = After->split(" :: ");
    if (Op != Other || New.empty() || !Access.match(Op))
      return {};
    Changes.push_back(
        O{{"line", I + 1}, {"base", Old.str()}, {"head", New.str()}});
  }
  if (Changes.empty())
    return {};
  return O{{"status", "MEMORY_OPERAND_CHANGE"},
           {"changes", std::move(Changes)}};
}

// Keep the original memory operand on the narrow access. The trace checks
// ordering, address space, volatility and the complete operand afterwards.
static O expandAccesses(ArrayRef<StringRef> Lines, StringRef Text) {
  Regex Store(("^G_STORE " + VReg + R"(\(([is][1-9][0-9]{0,2})\), )" + VReg +
               R"(\(p0\) :: (\(store \(([is][1-9][0-9]{0,2})\).*)$)")
                  .str());
  Regex Load(("^" + VReg + R"(:_\(([is][1-9][0-9]{0,2})\) = (G_[SZ]EXT)LOAD )" +
              VReg +
              R"(\((p[0-9]+)\) :: (\(load \(([is][1-9][0-9]{0,2})\).*)$)")
                 .str());
  std::string Prefix = "%loaded";
  while (Text.contains(Prefix))
    Prefix += "_";
  A Result;
  SmallVector<StringRef> M;
  for (auto [I, Line] : enumerate(Lines)) {
    bool IsLoad = Load.match(Line, &M);
    if (!IsLoad && !Store.match(Line, &M)) {
      Result.push_back(Line);
      continue;
    }
    unsigned Bits, Narrow;
    StringRef Type = M.back();
    if (M[2].drop_front().getAsInteger(10, Bits) ||
        Type.drop_front().getAsInteger(10, Narrow) || Narrow >= Bits) {
      if (IsLoad)
        return O{{"error", "expected extending scalar load"}};
      Result.push_back(Line);
      continue;
    }
    std::string Temp = Prefix + utostr(I);
    if (IsLoad) {
      Result.push_back((Temp + ":_(" + Type + ") = G_LOAD " + M[4] + "(" +
                        M[5] + ") :: " + M[6])
                           .str());
      Result.push_back(
          (M[1] + ":_(" + M[2] + ") = " + M[3] + " " + Temp + "(" + Type + ")")
              .str());
    } else {
      Result.push_back(
          (Temp + ":_(" + Type + ") = G_TRUNC " + M[1] + "(" + M[2] + ")")
              .str());
      Result.push_back(
          ("G_STORE " + Temp + "(" + Type + "), " + M[3] + "(p0) :: " + M[4])
              .str());
    }
  }
  return O{{"lines", std::move(Result)}};
}

// A split and an unsplit access must describe the same contiguous bytes of
// one live-in pointer. The caller compares both footprints before proving the
// scalar rewrites, under the recorded assumption of defined pointer additions.
static O projectBytes(const A &Block, O Live, std::string Original, bool Little,
                      bool Store) {
  std::string Body;
  SmallVector<StringRef> Roots;
  if (Store) {
    auto [Code, Outputs] = StringRef(Original).rsplit("ret ");
    if (Outputs.empty())
      return O{{"error", "missing store roots"}};
    Outputs.trim().split(Roots, ", ");
    Body = Code.str();
  }
  Regex Pointer(("^" + VReg + R"(:_\(p0\) = COPY (\$[A-Za-z_0-9]+)$)").str());
  Regex Constant(
      ("^" + VReg + R"(:_\([is]64\) = G_CONSTANT i64 ([0-9]{1,3})$)").str());
  Regex Add(("^" + VReg + R"(:_\(p0\) = (nuw inbounds )?G_PTR_ADD )" + VReg +
             R"((\(p0\))?, )" + VReg + R"((\([is]64\))?$)")
                .str());
  StringRef Kind = Store ? "store" : "load";
  StringRef Direction = Store ? "into" : "from";
  StringRef Type = R"(\(([is])([1-9][0-9]{0,2})\))";
  Regex Access(
      ((Store ? "^G_STORE " : "^") + VReg + (Store ? "" : ":_") + Type +
       (Store ? ", " : " = G_LOAD ") + VReg + R"(\(p0\) :: \()" + Kind +
       R"( \(([is][0-9]+)\)( )" + Direction +
       R"( unknown-address \+ ([0-9]+))?, align (1|2|4|8|16|32|64)\)$)")
          .str());
  std::string Prefix = "%byte";
  SmallVector<StringRef> Lines, M;
  for (const V &Item : Block) {
    auto Line = Item.getAsString();
    if (!Line)
      return O{{"error", "expected MIR line"}};
    Lines.push_back(*Line);
    while (Line->contains(Prefix))
      Prefix += "_";
  }
  DenseMap<StringRef, std::pair<StringRef, uint64_t>> Pointers;
  DenseMap<StringRef, unsigned> Constants;
  std::map<uint64_t, Align> Footprint;
  std::map<uint64_t, std::string> Written;
  StringRef Base;
  std::string Code;
  unsigned Serial = 0;
  for (StringRef Line : Lines) {
    if (Pointer.match(Line, &M)) {
      Pointers[M[1]] = {M[2], 0};
      continue;
    }
    if (Constant.match(Line, &M)) {
      M[2].getAsInteger(10, Constants[M[1]]);
      continue;
    }
    if (Add.match(Line, &M)) {
      auto Ptr = Pointers.find(M[3]);
      auto Delta = Constants.find(M[5]);
      if (Ptr != Pointers.end() && Delta != Constants.end()) {
        auto [Reg, Offset] = Ptr->second;
        Pointers[M[1]] = {Reg, Offset + Delta->second};
      }
      continue;
    }
    if (!Line.contains(" :: "))
      continue;
    if (!Access.match(Line, &M) || M[5] != (M[2] + M[3]).str() ||
        !Pointers.count(M[4]))
      return O{{"error", ("expected aligned ordinary scalar " + Kind).str()}};
    auto [Reg, Start] = Pointers.lookup(M[4]);
    if (Base.empty())
      Base = Reg;
    if (Base != Reg)
      return O{{"error", "expected contiguous byte range"}};
    if (!M[7].empty() && M[7] != utostr(Start))
      return O{{"error", "inconsistent memory offset"}};
    unsigned Bits, Alignment;
    if (M[3].getAsInteger(10, Bits) || Bits > 160 || Bits % 8 ||
        M[8].getAsInteger(10, Alignment))
      return O{{"error", "unsupported split access width"}};
    unsigned Count = Bits / 8;
    for (unsigned I = 0; I < Count; ++I)
      if (!Footprint.emplace(Start + I, commonAlignment(Align(Alignment), I))
               .second)
        return O{{"error", "overlapping accesses"}};
    ++Serial;
    std::string Value = M[1].str();
    if (Store) {
      if (Serial > Roots.size() || Roots[Serial - 1] != Value)
        return O{{"error", "store root mismatch"}};
    } else if (!Live.erase("load" + utostr(Serial))) {
      continue;
    }
    std::string Acc;
    for (unsigned I = 0; I < Count; ++I) {
      uint64_t Offset = Start + (Little ? I : Count - 1 - I);
      std::string Name = Prefix + utostr(Offset);
      if (Store) {
        if (Count > 1)
          Code += Name + ":_(i8) = G_EXTRACT " + Value + ", " + utostr(8 * I) +
                  "\n";
        Written[Offset] = Count == 1 ? Value : Name;
        continue;
      }
      Live["byte" + utostr(Offset)] = A{Name, "i8"};
      std::string Result = Value + ":_(" + M[5].str() + ") = ";
      if (Count == 1) {
        Code += Result + "COPY " + Name + "(i8)\n";
        continue;
      }
      std::string Ty = "i" + utostr(Bits);
      std::string Def = ":_(" + Ty + ") = ";
      Code += Name + "ext" + Def + "G_ZEXT " + Name + "\n";
      if (!I) {
        Acc = Name + "ext";
        continue;
      }
      Code += Name + "sh" + Def + "G_SHL " + Name + "ext, " + Ty + " " +
              utostr(8 * I) + "\n";
      Code += (I + 1 == Count ? Result : Name + "or" + Def) + "G_OR " + Acc +
              ", " + Name + "sh\n";
      Acc = Name + "or";
    }
  }
  if (Footprint.empty() || Footprint.rbegin()->first + 1 != Footprint.size())
    return O{{"error", "expected contiguous byte range"}};
  A Bytes;
  // Alignment at offset zero also constrains the later split accesses.
  for (auto [Offset, Local] : Footprint) {
    Align Implied = commonAlignment(Footprint.begin()->second, Offset);
    Bytes.push_back(A{Offset, A{Base.str(), std::max(Local, Implied).value()}});
  }
  if (Store) {
    Strings Outputs;
    for (const auto &Entry : Written)
      Outputs.push_back(Entry.second);
    for (StringRef Root : ArrayRef(Roots).drop_front(Serial))
      Outputs.push_back(Root.str());
    Body += Code + "ret " + join(Outputs, ", ") + "\n";
  } else {
    Body = Code + Original;
  }
  return O{{"bytes", std::move(Bytes)},
           {"live", std::move(Live)},
           {"body", std::move(Body)}};
}

// Only instructions without side effects can be discarded during slicing.
// A dead division still needs a separate check for a possible trap.
static bool isSliceInstruction(StringRef Op) {
  static constexpr StringLiteral Ops[] = {"COPY",
                                          "G_ABDS",
                                          "G_ABDU",
                                          "G_ABS",
                                          "G_ADD",
                                          "G_AMDGPU_SMAX3",
                                          "G_AMDGPU_SMIN3",
                                          "G_AMDGPU_UMAX3",
                                          "G_AMDGPU_UMIN3",
                                          "G_AND",
                                          "G_ANYEXT",
                                          "G_ASHR",
                                          "G_ASSERT_ALIGN",
                                          "G_ASSERT_SEXT",
                                          "G_ASSERT_ZEXT",
                                          "G_BITCAST",
                                          "G_BITREVERSE",
                                          "G_BSWAP",
                                          "G_BUILD_VECTOR",
                                          "G_BUILD_VECTOR_TRUNC",
                                          "G_CLMUL",
                                          "G_CLMULH",
                                          "G_CLMULR",
                                          "G_CONCAT_VECTORS",
                                          "G_CONSTANT",
                                          "G_CONSTANT_FOLD_BARRIER",
                                          "G_CTLS",
                                          "G_CTLZ",
                                          "G_CTLZ_ZERO_POISON",
                                          "G_CTPOP",
                                          "G_CTTZ",
                                          "G_CTTZ_ZERO_POISON",
                                          "G_EXTRACT",
                                          "G_EXTRACT_SUBVECTOR",
                                          "G_EXTRACT_VECTOR_ELT",
                                          "G_FABS",
                                          "G_FCMP",
                                          "G_FCOPYSIGN",
                                          "G_FMAXIMUM",
                                          "G_FNEG",
                                          "G_FPEXT",
                                          "G_FPTOSI",
                                          "G_FPTOSI_SAT",
                                          "G_FPTOUI",
                                          "G_FPTOUI_SAT",
                                          "G_FPTRUNC",
                                          "G_FREEZE",
                                          "G_FSHL",
                                          "G_FSHR",
                                          "G_ICMP",
                                          "G_INSERT",
                                          "G_INSERT_SUBVECTOR",
                                          "G_INSERT_VECTOR_ELT",
                                          "G_INTTOPTR",
                                          "G_IS_FPCLASS",
                                          "G_LSHR",
                                          "G_MERGE_VALUES",
                                          "G_MUL",
                                          "G_OR",
                                          "G_ORC_B",
                                          "G_PDEP",
                                          "G_PEXT",
                                          "G_PTRMASK",
                                          "G_PTRTOINT",
                                          "G_PTR_ADD",
                                          "G_ROTL",
                                          "G_ROTR",
                                          "G_SADDE",
                                          "G_SADDO",
                                          "G_SADDSAT",
                                          "G_SAVGCEIL",
                                          "G_SAVGFLOOR",
                                          "G_SBFX",
                                          "G_SCMP",
                                          "G_SDIV",
                                          "G_SDIVFIX",
                                          "G_SDIVFIXSAT",
                                          "G_SDIVREM",
                                          "G_SELECT",
                                          "G_SEXT",
                                          "G_SEXT_INREG",
                                          "G_SHL",
                                          "G_SHUFFLE_VECTOR",
                                          "G_SITOFP",
                                          "G_SMAX",
                                          "G_SMIN",
                                          "G_SMULH",
                                          "G_SMULL",
                                          "G_SMULO",
                                          "G_SPLAT_VECTOR",
                                          "G_SREM",
                                          "G_SSHLSAT",
                                          "G_SSUBE",
                                          "G_SSUBO",
                                          "G_SSUBSAT",
                                          "G_SUB",
                                          "G_TRUNC",
                                          "G_TRUNC_SSAT_S",
                                          "G_TRUNC_SSAT_U",
                                          "G_TRUNC_USAT_U",
                                          "G_UADDE",
                                          "G_UADDO",
                                          "G_UADDSAT",
                                          "G_UAVGCEIL",
                                          "G_UAVGFLOOR",
                                          "G_UBFX",
                                          "G_UCMP",
                                          "G_UDIV",
                                          "G_UDIVFIX",
                                          "G_UDIVFIXSAT",
                                          "G_UDIVREM",
                                          "G_UITOFP",
                                          "G_UMAX",
                                          "G_UMIN",
                                          "G_UMULH",
                                          "G_UMULL",
                                          "G_UMULO",
                                          "G_UNMERGE_VALUES",
                                          "G_UREM",
                                          "G_USHLSAT",
                                          "G_USUBE",
                                          "G_USUBO",
                                          "G_USUBSAT",
                                          "G_XOR",
                                          "G_ZEXT"};
  return is_contained(Ops, Op);
}

namespace {
struct SliceInstruction {
  SmallVector<StringRef, 2> Defs, Uses;
  std::string Text;
};

struct SliceTrace {
  A Lines, Effects, Outputs, Roots;
  O Live;
  std::string Body, Return;
  bool IntegerOutput = true;
};

// Both blocks share value numbers. Include flags, operand order, all result
// types and the result slot. Independent choices always get fresh numbers.
struct SliceValues {
  std::map<std::string, unsigned> Numbers;
  unsigned Next = 0;
  unsigned intern(const V &Key) {
    auto [It, Inserted] = Numbers.try_emplace(bytes(Key), Next);
    if (Inserted)
      ++Next;
    return It->second;
  }
};
} // namespace

static std::string traceBlock(SliceTrace &Trace, SliceValues &Values,
                              const A &Block, bool Fixture, bool Original) {
  SmallVector<StringRef> Lines, M;
  for (const auto &Item : Block) {
    auto Line = Item.getAsString();
    if (!Line || Line->contains('\n'))
      return "expected MIR line";
    Lines.push_back(*Line);
  }
  if (Lines.empty() || !Regex("^bb\\.[^:]+:$").match(Lines.front()))
    return "expected one block";
  Regex Output(
      ("^(\\$[A-Za-z_0-9]+) = COPY " + VReg + "\\(" + RegType + "\\)$").str());
  if (!Fixture || !Output.match(Lines.back())) {
    Trace.Return = Lines.pop_back_val().str();
    if (Trace.Return.empty())
      return "unmodeled return boundary";
  }
  if (Lines.empty())
    return "missing observable output";
  auto Instructions = ArrayRef(Lines).drop_front();
  O Expanded = expandAccesses(Instructions, join(Instructions, "\n"));
  if (auto Error = Expanded.getString("error"))
    return Error->str();
  Trace.Lines = std::move(*Expanded.getArray("lines"));

  Regex Input(
      ("^" + VReg + ":_\\(" + RegType + "\\) = COPY (\\$[A-Za-z_0-9]+)$")
          .str());
  Regex Def(("^" + VReg + ":_\\(" + RegType + "\\)$").str());
  Regex Use((VReg + "(\\(" + RegType + "\\))?").str());
  Regex Load(("^G_LOAD " + VReg + "\\((p[0-9]+)\\)$").str());
  Regex Store(("^G_STORE " + VReg + "\\(" + RegType + "\\), " + VReg +
               "\\((p[0-9]+)\\)$")
                  .str());
  Regex Multiple(R"(\)[[:space:]]*,[[:space:]]*\()");
  Regex Ordered(
      R"((^|[^A-Za-z_0-9])(atomic|unordered|monotonic|acquire|release|seq_cst)([^A-Za-z_0-9]|$))");
  Regex Memory(
      (R"REG(^\(((invariant|dereferenceable|"amdgpu-noclobber") )*(volatile load|load|store) \()REG" +
       RegType + R"(\)([ ,].*)?\)$)")
          .str());
  Regex Opcode("^([a-z]+ )*(G_[A-Za-z_0-9]+|COPY) ");
  Regex Invalid(R"(\$|;|(^|[^%A-Za-z_0-9])(implicit|undef)([^A-Za-z_0-9]|$))");
  Regex Shuffle(R"(shufflemask\(([0-9]+|undef)(, *([0-9]+|undef))*\)$)");
  Regex Constant("^G_CONSTANT i[1-9][0-9]* (-?[0-9]+|0x[0-9a-fA-F]+)$");

  DenseMap<StringRef, StringRef> Types;
  DenseMap<StringRef, unsigned> Numbers;
  std::map<std::string, StringRef> Live;
  std::set<StringRef> InputRegs;
  std::map<StringRef, StringRef> Outputs;
  SmallVector<SliceInstruction> Code;
  SmallVector<StringRef> Roots;
  bool Prologue = true;
  StringRef Previous;
  auto Valid = [&](StringRef Reg, StringRef Type) {
    return Types.contains(Reg) && (Type.empty() || Type == Types.lookup(Reg));
  };
  auto IsInteger = [](StringRef Type) {
    return Type.starts_with("i") || Type.starts_with("s");
  };
  for (const auto &Item : Trace.Lines) {
    StringRef Line = *Item.getAsString();
    if (Types.empty() && Line.starts_with("liveins:"))
      continue;
    if (Output.match(Line, &M)) {
      if (!Outputs.emplace(M[1], M[2]).second)
        return "duplicate output";
      if (!Valid(M[2], M[3]))
        return "unknown or mistyped " + M[2].str();
      if (InputRegs.count(M[2]))
        Trace.IntegerOutput = false;
      continue;
    }
    if (!Outputs.empty() && Line.contains('$'))
      return "physical use after output copy";
    if (Input.match(Line, &M)) {
      StringRef Reg = M[1], Type = M[2], Phys = M[3];
      Trace.IntegerOutput &= IsInteger(Type);
      auto [It, Inserted] = Live.try_emplace(Phys.str(), Reg);
      if (!Inserted) {
        StringRef First = It->second;
        if (!Original || !Prologue || Previous != Phys ||
            Types.lookup(First) != Type)
          return "duplicate live-in";
        Code.push_back(
            {{Reg},
             {First},
             (Reg + ":_(" + Type + ") = COPY " + First + "(" + Type + ")")
                 .str()});
      }
      if (!Types.try_emplace(Reg, Type).second)
        return "duplicate definition " + Reg.str();
      Numbers[Reg] = Values.intern(A{Type, Phys});
      Previous = Phys;
      InputRegs.insert(Reg);
      continue;
    }
    Prologue = false;
    auto [Stmt, MMO] = Line.split(" :: ");
    auto [LHS, RHS] = Stmt.split(" = ");
    if (Stmt != Line) {
      bool IsLoad = Load.match(RHS, &M);
      if (!IsLoad && !Store.match(Stmt, &M))
        return "unmodeled memory instruction " + Line.str();
      if (Multiple.match(MMO))
        return "expected one memory operand";
      if (Ordered.match(MMO))
        return "ordered memory access";
      StringRef Addr = M[IsLoad ? 1 : 3], Ptr = M[IsLoad ? 2 : 4];
      if (IsLoad && !Def.match(LHS, &M))
        return "invalid load result";
      StringRef Reg = M[1], Type = M[2];
      StringRef Kind =
          IsLoad
              ? (MMO.starts_with("(volatile load ") ? "volatile load" : "load")
              : "store";
      if (!IsLoad && !Valid(Reg, Type))
        return "unknown or mistyped " + Reg.str();
      if (!Memory.match(MMO, &M) || M[3] != Kind || M[4] != Type)
        return "expected full-width " + Kind.str();
      if (!Valid(Addr, Ptr))
        return "unknown or mistyped " + Addr.str();
      Trace.Effects.push_back(
          A{Kind, Type.str(), Numbers.lookup(Addr), MMO.str()});
      if (IsLoad) {
        if (!Types.try_emplace(Reg, Type).second)
          return "duplicate definition " + Reg.str();
        auto Key = "load" + utostr(Trace.Effects.size());
        Numbers[Reg] = Values.intern(A{Type, Key});
        Live[Key] = Reg;
      } else {
        Roots.push_back(Reg);
      }
      continue;
    }
    bool Implicit = RHS == "G_IMPLICIT_DEF";
    StringRef Op;
    if (!Implicit) {
      if (!Opcode.match(RHS, &M) || !isSliceInstruction(M[2]))
        return "unmodeled instruction " + Line.str();
      Op = M[2];
      StringRef Checked = Line;
      if (Op == "G_SHUFFLE_VECTOR" && Shuffle.match(Line, &M))
        Checked = Line.drop_back(M[0].size());
      if (Invalid.match(Checked))
        return "unmodeled instruction " + Line.str();
      if (Op == "G_FREEZE") {
        StringRef Arg = RHS;
        if (!Original || !Arg.consume_front("G_FREEZE ") ||
            !Use.match(Arg, &M) || M[0] != Arg)
          return "expected unflagged freeze of a register";
      }
    }
    Trace.IntegerOutput &=
        Constant.match(RHS) ||
        is_contained(ArrayRef<StringRef>{"G_MERGE_VALUES", "G_UNMERGE_VALUES",
                                         "G_EXTRACT", "G_AND", "G_MUL",
                                         "G_UBFX", "G_SBFX"},
                     RHS.split(' ').first);
    SliceInstruction Inst;
    Inst.Text = Line.str();
    SmallVector<StringRef> Bindings, ResultTypes;
    LHS.split(Bindings, ',');
    for (StringRef Binding : Bindings) {
      if (!Def.match(Binding.trim(), &M))
        return "expected typed register, got " + Binding.trim().str();
      Inst.Defs.push_back(M[1]);
      ResultTypes.push_back(M[2]);
      Trace.IntegerOutput &= IsInteger(M[2]);
    }
    if (Implicit && Bindings.size() != 1)
      return "expected one implicit result";
    A Key;
    StringRef Rest = RHS;
    while (Use.match(Rest, &M)) {
      if (!Valid(M[1], M[3]))
        return "unknown or mistyped " + M[1].str();
      Inst.Uses.push_back(M[1]);
      Key.push_back(Rest.take_front(M[0].begin() - Rest.begin()));
      Key.push_back(Numbers.lookup(M[1]));
      Rest = Rest.drop_front(M[0].end() - Rest.begin());
    }
    Key.push_back(Rest);
    for (StringRef Type : ResultTypes)
      Key.push_back(Type);
    bool Choice = Implicit || Op == "G_ANYEXT" || Op == "G_FREEZE";
    for (auto [Slot, Reg] : enumerate(Inst.Defs)) {
      if (!Types.try_emplace(Reg, ResultTypes[Slot]).second)
        return "duplicate definition " + Reg.str();
      Numbers[Reg] = Choice ? Values.Next++ : Values.intern(A{A(Key), Slot});
    }
    Code.push_back(std::move(Inst));
  }
  if (Outputs.empty() && Roots.empty())
    return "missing observable output";
  if (!Trace.Return.empty() || !Fixture) {
    auto [Op, Args] = StringRef(Trace.Return).split(' ');
    if (Trace.Return != "S_ENDPGM 0" || !Outputs.empty()) {
      if (Op != "RET_ReallyLR" && Op != "PseudoRET" && Op != "RetRA" &&
          Op != "SI_RETURN" && Op != "SI_RETURN_TO_EPILOG")
        return "unmodeled return boundary";
      if (Op != Trace.Return) {
        SmallVector<StringRef> Ports;
        Args.split(Ports, ", ");
        std::set<StringRef> Seen;
        for (StringRef Port : Ports) {
          if (!Port.consume_front("implicit ") || !Outputs.count(Port))
            return "unmodeled return boundary";
          Seen.insert(Port);
        }
        if (Seen.size() != Outputs.size())
          return "unmodeled return boundary";
      }
    }
  }
  for (auto [Phys, Reg] : Outputs) {
    Trace.Outputs.push_back(A{Phys.str(), Types.lookup(Reg).str()});
    Roots.push_back(Reg);
  }
  std::set<StringRef> Needed(Roots.begin(), Roots.end());
  SmallVector<StringRef> Body;
  Regex Trap("(^|[^A-Za-z_0-9])G_[SU](DIV|REM)");
  for (const auto &Inst : reverse(Code)) {
    if (llvm::any_of(Inst.Defs, [&](StringRef R) { return Needed.count(R); })) {
      Body.push_back(Inst.Text);
      Needed.insert(Inst.Uses.begin(), Inst.Uses.end());
    } else if (Trap.match(Inst.Text)) {
      return "dead division may trap";
    }
  }
  for (StringRef Line : reverse(Body))
    Trace.Body += Line.str() + "\n";
  Trace.Body += "ret " + join(Roots, ", ") + "\n";
  for (StringRef Reg : Roots)
    Trace.Roots.push_back(Numbers.lookup(Reg));
  for (const auto &[Name, Reg] : Live)
    if (Needed.count(Reg))
      Trace.Live[Name] = A{Reg, Types.lookup(Reg)};
  return {};
}

// Partial dumps can lack a triple. Match region-core's storage units for
// physical COPY inputs. Mixed FP widths can refer to either ARM or AArch64.
static bool hasOverlappingInputs(const O &Before, const O &After) {
  std::map<StringRef, unsigned> Sides;
  for (const auto &Entry : Before)
    if (StringRef(Entry.first).starts_with("$"))
      Sides[Entry.first] |= 1;
  for (const auto &Entry : After)
    if (StringRef(Entry.first).starts_with("$"))
      Sides[Entry.first] |= 2;
  if (Sides.size() < 2)
    return false;

  Regex FP("^[bhsdqz][0-9]+$");
  std::set<char> Widths;
  for (auto [Reg, Side] : Sides)
    if (FP.match(Reg.drop_front()))
      Widths.insert(Reg[1]);
  Regex GPR("^[wx][0-9]+$");
  Regex Group("^([vsat]gpr|ttmp)[0-9]+$");
  Regex Special(
      "^(sp_reg|fp_reg|scc|vcc|vcc_lo|vcc_hi|exec|exec_lo|exec_hi|m0|mode)$");
  Regex Aperture(
      "^(src_((shared|private)_(base|limit)|flat_scratch_base))(_lo|_hi)?$");
  auto Units = [&](StringRef Name) -> Strings {
    Name.consume_back("_lo16");
    Name.consume_back("_hi16");
    if (GPR.match(Name))
      return {("x" + Name.drop_front()).str()};
    if (Widths.size() < 2 && FP.match(Name))
      return {("z" + Name.drop_front()).str()};
    if (Special.match(Name))
      return {Name.split('_').first.str()};
    SmallVector<StringRef> Match, Parts;
    if (Aperture.match(Name, &Match))
      return {Match[1].str()};
    Name.split(Parts, '_');
    Strings Result;
    StringRef Family;
    for (StringRef Part : Parts) {
      if (!Group.match(Part, &Match) || (!Family.empty() && Family != Match[1]))
        return {};
      Family = Match[1];
      Result.push_back(Part.str());
    }
    return Result;
  };
  std::map<std::string, StringRef> Owner;
  unsigned Exclusive = 0, Unknown = 0;
  for (auto [Reg, Side] : Sides) {
    auto Storage = Units(Reg.drop_front());
    if (Side != 3) {
      Exclusive |= Side;
      if (Storage.empty())
        Unknown |= Side;
    }
    for (const auto &Unit : Storage)
      if (Owner.try_emplace(Unit, Reg).first->second != Reg)
        return true;
  }
  // An unknown name can alias another view when both sides introduce
  // distinct inputs. A shared name always denotes the same input.
  return Exclusive == 3 && Unknown;
}

// Match the observable boundary before assigning shared SSA inputs. A split
// is allowed only with an explicit byte order and identical byte footprints.
O projectSlices(const O &Request) {
  SliceTrace Before, After;
  SliceValues Values;
  bool Fixture = flag(Request, "fixture"), Original = flag(Request, "original");
  if (auto Error =
          traceBlock(Before, Values, array(Request, "base"), Fixture, Original);
      !Error.empty())
    return O{{"error", std::move(Error)}};
  if (auto Error =
          traceBlock(After, Values, array(Request, "head"), Fixture, Original);
      !Error.empty())
    return O{{"error", std::move(Error)}};
  O Info;
  bool HasMemory = !Before.Effects.empty();
  if (Before.Effects == After.Effects) {
    Info["memory"] = std::move(Before.Effects);
    if (Before.Roots == After.Roots)
      Info["unchanged"] = true;
  } else {
    std::set<StringRef> Kinds;
    for (auto *Trace : {&Before, &After})
      for (const auto &Effect : Trace->Effects)
        Kinds.insert(*arr(Effect)[0].getAsString());
    if (Kinds.count("volatile load"))
      return O{
          {"error",
           "different volatile events (order, address, width or metadata)"}};
    size_t Old = Before.Effects.size(), New = After.Effects.size();
    if (std::min(Old, New) != 1 || Old == New)
      return O{{"error", "different memory order, address, type or metadata"}};
    auto Little = Request.getBoolean("little");
    if (!Little)
      return O{{"error", "memory split needs an explicit byte order"}};
    if (Kinds.size() != 1)
      return O{{"error", "mixed loads and stores"}};
    A Footprint;
    for (auto *Trace : {&Before, &After}) {
      O Split =
          projectBytes(Trace->Lines, std::move(Trace->Live),
                       std::move(Trace->Body), *Little, Kinds.count("store"));
      if (Split.get("error"))
        return Split;
      if (Trace == &Before)
        Footprint = array(Split, "bytes");
      else if (Footprint != array(Split, "bytes"))
        return O{{"error", "different byte footprint or alignment"}};
      Trace->Live = object(Split, "live");
      Trace->Body = str(Split, "body");
    }
    Info["memory"] =
        O{{"bytes", std::move(Footprint)},
          {"endian", *Little ? "little" : "big"},
          {"base", std::move(Before.Effects)},
          {"head", std::move(After.Effects)},
          {"assumption",
           "valid byte range and defined pointer additions on both sides"}};
  }
  if (Before.Return != After.Return)
    return O{{"error", "different physical boundaries"}};
  if (Before.Outputs != After.Outputs) {
    if (!Original || HasMemory || !Before.IntegerOutput ||
        !After.IntegerOutput || Before.Outputs.size() != 1 ||
        After.Outputs.size() != 1)
      return O{{"error", "different physical boundaries"}};
    const A &Old = arr(Before.Outputs.front()),
            &New = arr(After.Outputs.front());
    if (Old[0] != New[0] || !((Old[1] == "s32" && New[1] == "i32") ||
                              (Old[1] == "i32" && New[1] == "s32") ||
                              (Old[1] == "s64" && New[1] == "i64") ||
                              (Old[1] == "i64" && New[1] == "s64")))
      return O{{"error", "different physical boundaries"}};
    Info["integerOutput"] =
        O{{"register", Old[0]}, {"source", Old[1]}, {"target", New[1]}};
  }
  if (hasOverlappingInputs(Before.Live, After.Live))
    return O{{"error", "overlapping live-in registers"}};
  A Inputs, Outputs;
  for (const auto &Port : Before.Outputs)
    Outputs.push_back(arr(Port)[0]);
  std::map<StringRef, StringRef> Types;
  for (auto *Trace : {&Before, &After})
    for (const auto &Entry : Trace->Live) {
      StringRef Type = *arr(Entry.second)[1].getAsString();
      auto [It, Inserted] = Types.emplace(Entry.first, Type);
      if (!Inserted && It->second != Type)
        return O{{"error", "different live-in types"}};
    }
  DenseMap<StringRef, std::string> Names[2];
  std::string Header;
  for (auto [Phys, Type] : Types) {
    auto Name = "%in" + utostr(Inputs.size());
    Header +=
        ((Inputs.empty() ? "inputs " : ", ") + Name + ":_(" + Type + ")").str();
    Inputs.push_back(Phys.str());
    if (auto *Pair = Before.Live.getArray(Phys))
      Names[0][*(*Pair)[0].getAsString()] = Name;
    if (auto *Pair = After.Live.getArray(Phys))
      Names[1][*(*Pair)[0].getAsString()] = Name;
  }
  Info["inputs"] = std::move(Inputs);
  Info["outputs"] = std::move(Outputs);
  return O{{"info", std::move(Info)},
           {"inputs", Header.empty() ? "" : Header + "\n"},
           {"src", renameRegisters(Before.Body, Names[0])},
           {"dst", renameRegisters(After.Body, Names[1])}};
}

// Keep lowering, path expansion and the original block evidence in one
// request. An unchanged pair of projected roots alone cannot justify
// skipping a CFG proof or a target-specific expansion.
static O compareMIR(const O &Request, StringRef Triple) {
  O Change = memoryChanges(Request);
  if (!Change.empty())
    return Change;

  StringRef Arch = Triple.split('-').first;
  bool Fixture = flag(Request, "fixture");
  StringRef Layout = Request.getString("layout").value_or("");
  O Fields = layoutFields(Layout);
  O Pair{{"fixture", Fixture}, {"little", Fields["littleEndian"]}};
  O Expanded, Printed;
  bool Freeze = false, PointerAdd = false, OnlyConstants = true;
  for (StringRef Side : {"base", "head"}) {
    SmallVector<StringRef> Lines;
    for (const auto &Item : array(Request, Side)) {
      auto Line = Item.getAsString();
      if (!Line || Line->contains('\n'))
        return O{{"error", "expected MIR line"}};
      Lines.push_back(*Line);
    }
    auto Text = join(Lines, "\n");
    O Lowered = lowerInstructions(Lines, Arch, Text);
    if (Lowered.get("error"))
      return Lowered;
    auto &Ops = *Lowered.getArray("expanded");
    OnlyConstants &=
        llvm::all_of(Ops, [](const V &Op) { return Op == "G_FCONSTANT"; });
    Expanded[Side] = std::move(Ops);
    auto &Code = *Lowered.getArray("lines");
    Lines.clear();
    bool CFG = false;
    for (const auto &Item : Code) {
      StringRef Line = *Item.getAsString();
      Freeze |= Line.contains(" = G_FREEZE ");
      PointerAdd |= Line.contains("G_PTR_ADD");
      CFG |= !Lines.empty() && Line.starts_with("bb.");
      Lines.push_back(Line);
    }
    if (!CFG) {
      Pair[Side] = std::move(Code);
      continue;
    }
    O Flat = flattenMIR(Lines);
    if (Flat.get("error"))
      return Flat;
    Printed[Side] = std::move(*Flat.getArray("printed"));
    Pair[Side] = std::move(*Flat.getArray("lines"));
  }

  bool CFG = !Printed.empty();
  bool Changed =
      !array(Expanded, "base").empty() || !array(Expanded, "head").empty();
  Pair["original"] = !Changed && !CFG;
  O Projection = projectSlices(Pair);
  if (Projection.get("error"))
    return Projection;
  auto &Info = *Projection.getObject("info");
  bool Memory = Info.getObject("memory") || !array(Info, "memory").empty();
  auto Inputs = str(Projection, "inputs");
  std::string Code = str(Projection, "src") + "=>\n" + str(Projection, "dst");
  if (Freeze && (CFG || Memory || !StringRef(Code).contains(" = G_FREEZE ")))
    return O{{"error", "unsupported freeze region"}};

  // Split accesses may have consumed the pointer addition before projection.
  std::string Obligation = Inputs + Code;
  if (PointerAdd ||
      Regex("(^|[^a-zA-Z_0-9])p0([^a-zA-Z_0-9]|$)").match(Obligation)) {
    if (Layout.empty())
      return O{{"error", "missing DataLayout for p0"}};
    if (!Fields.getArray("p0"))
      return O{{"error", "unsupported p0 layout"}};
  }
  if (Changed) {
    Expanded["triple"] = Triple;
    Info["expanded"] = std::move(Expanded);
  }
  if (CFG)
    Info["controlFlow"] = "acyclic guarded returns";

  // Scalar unmerges order by bit significance. A vector regrouping
  // additionally needs the target's lane order, never an inferred p0 width.
  if (StringRef(Code).contains("G_BITCAST") ||
      (StringRef(Code).contains("G_UNMERGE_VALUES") &&
       StringRef(Obligation).contains('<'))) {
    bool AMD = Fixture && checkBackend(Arch) == "amd";
    if (!Fields.getBoolean("littleEndian").value_or(false) &&
        !(AMD && Layout.empty()))
      return O{{"error", "unknown or big-endian bitcast"}};
    if (AMD)
      Info["byteOrderSource"] =
          Layout.empty() ? ("little-endian AMDGPU triple " + Triple).str()
                         : "DataLayout";
  }
  bool SameCFG = !CFG || (Fixture && Printed.size() == 2 &&
                          Printed["base"] == Printed["head"]);
  bool Skip = flag(Request, "forward") &&
              Info.getBoolean("unchanged").value_or(false) &&
              (!Changed || (!CFG && OnlyConstants)) && SameCFG;
  return O{{"boundary", std::move(Info)},
           {"obligation", std::move(Obligation)},
           {"skip", Skip},
           {"freeze", Freeze}};
}

O parseMIRText(StringRef Mode, StringRef Triple, StringRef Text) {
  if (Mode == "modules" || Mode == "pr-modules")
    return embeddedModules(Text, Mode == "pr-modules");
  if (Mode == "machine-lines" || Mode == "snapshot")
    return readMachineText(Text, Mode == "snapshot");
  if (Mode == "scalar")
    return parseMIRScalar(Text);
  if (Mode == "documents") {
    SmallVector<StringRef> Lines;
    Text.split(Lines, '\n');
    return parseMIRDocuments(Lines);
  }
  if (Mode == "capture-names")
    return checkCaptureNames(Text);
  if (Mode == "frames")
    return O{{"frames", parseDumpFrames(Text)}};
  if (Mode == "bytes" || Mode == "memory-changes" || Mode == "project" ||
      Mode == "compare" || Mode == "stages" || Mode == "pairs" ||
      Mode == "unchanged" || Mode == "sections" || Mode == "printer" ||
      Mode == "vscale" || Mode == "vscale-bound") {
    auto Request = json::parse(Text);
    if (!Request)
      return O{{"error", toString(Request.takeError())}};
    if (auto *Object = Request->getAsObject()) {
      if (Mode == "vscale" || Mode == "vscale-bound")
        return projectVScale(*Object, Mode == "vscale-bound");
      if (Mode == "printer")
        return printedMIR(*Object);
      if (Mode == "sections")
        return compareMIRSections(*Object);
      if (Mode == "unchanged")
        return unchangedPassFunctions(*Object);
      if (Mode == "pairs")
        return pairDumpFrames(*Object);
      if (Mode == "stages")
        return snapshotStages(*Object);
      if (Mode == "compare")
        return compareMIR(*Object, Triple);
      if (Mode == "project")
        return projectSlices(*Object);
      if (Mode == "bytes")
        return projectBytes(array(*Object, "lines"), object(*Object, "live"),
                            str(*Object, "body"), flag(*Object, "little"),
                            flag(*Object, "store"));
      return memoryChanges(*Object);
    }
    return O{{"error", "invalid MIR request"}};
  }
  if (Mode == "constant") {
    auto [Format, Literal] = Text.split(' ');
    if (auto Bits = floatBits(Format, Literal))
      return O{{"bits", utohexstr(Bits->getZExtValue())}};
    return O{{"error", "fp-constant: invalid literal or format"}};
  }
  if (Mode == "index-width") {
    unsigned Width = vectorIndexWidth(Triple.split('-').first);
    return O{{"width", Width ? V(Width) : V(nullptr)}};
  }
  if (Mode == "block" || Mode == "fixture")
    return textComputation(Text, Mode == "fixture");
  SmallVector<StringRef> Lines;
  if (!Text.empty())
    Text.split(Lines, '\n');
  if (Mode == "accesses")
    return expandAccesses(Lines, Text);
  if (Mode == "cfg")
    return flattenMIR(Lines);
  auto Arch = Triple.split('-').first;
  if (Mode == "lower")
    return lowerInstructions(Lines, Arch, Text);
  if (Text.contains("_VECTOR_ELT"))
    if (auto Error = checkIndices(Lines, Arch); !Error.empty())
      return O{{"error", std::move(Error)}};
  if (Mode == "splat")
    return foldSplatSeeds(Text);
  return O{{"error", "unknown MIR text mode"}};
}
} // namespace mir
