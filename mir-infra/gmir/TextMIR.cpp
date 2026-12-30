//===- TextMIR.cpp - Normalize partial MIR blocks for review --------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/Support/Regex.h"
#include <map>
#include <set>

namespace mir {
// Text dumps and partial FileCheck blocks have no MachineFunction. Accept
// only the normalized, single-block spelling with explicit physical copies.
static constexpr StringLiteral VReg =
    R"((%[A-Za-z_][A-Za-z_0-9]*|%0|%[1-9][0-9]*))";
static constexpr StringLiteral RegType =
    R"((bf16|p[0-9]+|s1024|[isf][1-9][0-9]{0,2}|<[^<>]+>))";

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
  return O{{"boundary", Return.empty() ? V(nullptr) : V(Return)},
           {"live", std::move(Inputs)},
           {"outputs", std::move(Results)},
           {"inputs", Header.empty() ? "" : Header + "\n"},
           {"body", Body + "\n"}};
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

O parseMIRText(StringRef Mode, StringRef Triple, StringRef Text) {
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
  auto Arch = Triple.split('-').first;
  if (Text.contains("_VECTOR_ELT"))
    if (auto Error = checkIndices(Lines, Arch); !Error.empty())
      return O{{"error", std::move(Error)}};
  if (Mode == "splat")
    return foldSplatSeeds(Text);
  if (Mode == "lower")
    return lowerInstructions(Lines, Arch, Text);
  return O{{"error", "unknown MIR text mode"}};
}
} // namespace mir
