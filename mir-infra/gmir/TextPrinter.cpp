//===- TextPrinter.cpp - Compare MIR and machine dump spelling ------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "TextMIR.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Support/Regex.h"
#include <algorithm>

namespace mir {
// The pinned llc prints these complete masks with -print-regmask-num-regs=-1.
// Keep the register order. A truncated mask cannot identify a calling
// convention.
static StringRef maskDigest(StringRef Name) {
  static constexpr std::pair<StringLiteral, StringLiteral> Masks[] = {
      {"csr_64",
       "6e8678a82620f9002c9f5681257393b0b268b6341840c0e875088a5230c4f93d"},
      {"csr_32",
       "46073b2862bec808960cb99bb54254213e9934df54280b28164a076b63c8a9dd"},
      {"csr_aarch64_aapcs",
       "e490495c1a8e079acfee3941835f4566e344da2b667640a477d014bfce2a7870"},
      {"csr_darwin_aarch64_aapcs",
       "e490495c1a8e079acfee3941835f4566e344da2b667640a477d014bfce2a7870"},
      {"csr_amdgpu",
       "3776843ed18a086a02f9f8f747485d1c4377b04fd2f15f37b20ddb2facc069c0"},
      {"csr_amdgpu_gfx90ainsts",
       "e051ff09a9fd135d55bb2e54e91b711786e42e10aef73028ffa6e10ba390a8cf"},
      {"csr_amdgpu_si_gfx_gfx90ainsts",
       "53063950d975643808f3b4bc9715df6c595c0bc76623efe7b80293d2491762bb"},
      {"csr_amdgpu_si_gfx",
       "f2ea2d9c07f7befda8721b46f7fa78ccb312d0886d7292bb02141afd1cc2c6cf"},
      {"csr_o32",
       "68fbbe2813219790eacf0d3f0f158ba0723885ea8b918ba95e2d6bfe308145a6"},
      {"csr_n64",
       "99d59b651b4739bb0d3c2c698141d9ff1ce323a2fe9ee407bea4f1aba5a2b78e"},
      {"csr_ilp32_lp64",
       "898645a781455c2425c2f60609ff159cd7821d96573a532a160140ee47abab64"},
      {"csr_ilp32d_lp64d",
       "74f6ae692ec797c0756040c94250f50bc46057dfe7a7effbf7aeed15c69eb7d5"},
      {"csr_aapcs",
       "325d142641620c4352cb2c034efb591901a224426399f673ba023ff3b3d33da8"},
  };
  for (auto [Key, Digest] : Masks)
    if (Key == Name)
      return Digest;
  return {};
}

namespace {
struct Printer {
  Regex Quoted{R"mir(`[^`]*`|"([^"\\]|\\.)*")mir"};
  Regex Comment{R"( /\*[^*/]*\*/)"};
  Regex Location{R"(, debug-location ![0-9]+$)"};
  Regex DebugValue{
      R"mir(^DBG_VALUE (%[[:alnum:]_]+:[[:alnum:]_]+|\$[[:alnum:]_]+)(\([^()"]+\))?, \$noreg, !"[0-9]+", !DIExpression\(\), debug-location ![0-9]+$)mir"};
  Regex Register{(VReg + R"((\.[a-zA-Z_][[:alnum:]_]*)?)").str()};
  Regex Mask{
      R"((^|[[:space:]])(csr_[[:alnum:]_]+|<regmask (\$[[:alnum:]_]+ )*\$[[:alnum:]_]+>)(,|$))"};
  StringMap<StringRef> Classes;

  bool collectClasses(const O &Properties, const A &Body) {
    if (const A *Registers = Properties.getArray("registers")) {
      for (const V &Row : *Registers) {
        const O *Entry = Row.getAsObject();
        if (!Entry)
          continue;
        auto ID = Entry->getString("id");
        auto Class = Entry->getString("class");
        if (ID && Class &&
            Classes.try_emplace(("%" + *ID).str(), *Class).first->second !=
                *Class)
          return false;
      }
    }
    for (const V &Row : Body) {
      const A *Operands = obj(Row).getArray("operands");
      if (!Operands)
        continue;
      for (const V &Operand : *Operands) {
        const O &Item = obj(Operand);
        auto Reg = Item.getString("register");
        auto Class = Item.getString("classOrBank");
        if (!Reg || !Reg->starts_with("%") || !Class || Class->empty() ||
            !Item.getBoolean("definition").value_or(false))
          continue;
        if (Classes.try_emplace(*Reg, *Class).first->second != *Class)
          return false;
      }
    }
    return true;
  }

  // Preserve byte offsets so edits never touch a quoted operand.
  std::string maskStrings(StringRef Line) {
    std::string Result = Line.str();
    SmallVector<StringRef> Match;
    StringRef Rest = Line;
    while (Quoted.match(Rest, &Match)) {
      size_t Pos = Match[0].begin() - Line.begin();
      std::fill_n(Result.begin() + Pos, Match[0].size(), ' ');
      Rest = Line.drop_front(Pos + Match[0].size());
    }
    return Result;
  }

  // MIRPrinter omits classes on uses. MachineFunction::print repeats them
  // after the subregister, including for named virtual registers.
  void expandClasses(std::string &Line, StringRef Masked) {
    SmallVector<StringRef> Match;
    StringRef Rest = Masked;
    size_t Added = 0;
    while (Register.match(Rest, &Match)) {
      auto Reg = Match[1];
      auto Token = Match[0];
      Rest = Masked.drop_front(Token.end() - Masked.begin());
      auto Class = Classes.lookup(Reg);
      if (Class.empty() || Rest.ltrim().starts_with(":"))
        continue;
      if (Token.begin() != Masked.begin()) {
        char Prev = Token.begin()[-1];
        if (isAlnum(Prev) || StringRef("_.$").contains(Prev))
          continue;
      }
      if (!Rest.empty() &&
          (isAlnum(Rest.front()) || StringRef("_.-").contains(Rest.front())))
        continue;
      if (Token != Reg && (Reg == "%ir" || Reg == "%subreg" || Reg == "%bb" ||
                           Reg == "%const" || Reg == "%stack"))
        continue;
      Line.insert(Token.end() - Masked.begin() + Added, (":" + Class).str());
      Added += Class.size() + 1;
    }
  }

  bool normalizeMasks(std::string &Line, bool YAML, A &Digests) {
    std::string Masked = maskStrings(Line);
    StringRef Rest = Masked;
    SmallVector<StringRef> Match;
    std::string Result;
    while (Mask.match(Rest, &Match)) {
      StringRef Token = Match[2];
      if (YAML) {
        auto Digest = maskDigest(Token);
        if (Digest.empty())
          return false;
        Digests.push_back(Digest);
      } else {
        Digests.push_back(sha(Token));
      }
      Result.append(Line, Rest.begin() - Masked.data(),
                    Token.begin() - Rest.begin());
      Result += "<regmask>";
      Rest = Rest.drop_front(Token.end() - Rest.begin());
    }
    Result.append(Line, Rest.begin() - Masked.data());
    Line = std::move(Result);
    return true;
  }
};
} // namespace

// This normalization is only for binding a snapshot to a dump frame. The
// checker receives the original instructions, including all annotations.
O printedMIR(const O &Request) {
  auto Mode = Request.getString("mode");
  const A *Body = Request.getArray("body");
  const A *Blocks = Request.getArray("blocks");
  if (!Body || !Blocks || (Mode != "instructions" && Blocks->empty()))
    return O{{"error", "missing machine blocks"}};
  const O *Properties = Request.getObject("properties");
  Printer P;
  A Lines;
  if (Mode == "instructions") {
    A Starts;
    for (const V &Block : *Blocks)
      Starts.push_back(field(obj(Block), "start"));
    for (const V &Row : *Body) {
      if (!obj(Row).get("opcode"))
        continue;
      auto Line = str(obj(Row), "text");
      size_t End = P.maskStrings(Line).find(';');
      Lines.push_back(StringRef(Line).take_front(End).rtrim().str());
    }
    return O{{"lines", A{std::move(Starts), std::move(Lines)}}};
  }
  if (Mode != "selected" && Mode != "witness")
    return O{{"error", "unknown printer mode"}};
  if (Properties && !P.collectClasses(*Properties, *Body))
    return O{{"error", "conflicting register classes"}};
  unsigned Start = num(obj(Blocks->front()), "start");
  if (Start >= Body->size())
    return O{{"error", "missing machine blocks"}};
  for (size_t I = Start; I < Body->size(); ++I) {
    const O &Row = obj((*Body)[I]);
    std::string Line = str(Row, "text");
    if (Mode == "selected") {
      if (Properties && Row.get("opcode"))
        P.expandClasses(Line, P.maskStrings(Line));
      Lines.push_back(std::move(Line));
      continue;
    }
    if (!Properties && Row.get("slotIndex"))
      Line = StringRef(Line).split('\t').second.ltrim().str();
    if (!Properties && StringRef(Line).starts_with("predecessors:"))
      continue;
    std::string Masked = P.maskStrings(Line);
    if (auto End = Masked.find(';'); End != std::string::npos) {
      Line = StringRef(Line).take_front(End).rtrim().str();
      Masked.resize(Line.size());
    }
    SmallVector<StringRef> Match;
    if (Properties) {
      while (P.Comment.match(Masked, &Match)) {
        size_t Pos = Match[0].begin() - Masked.data(), Size = Match[0].size();
        Line.erase(Pos, Size);
        Masked.erase(Pos, Size);
      }
      if (Row.get("opcode"))
        P.expandClasses(Line, Masked);
    } else {
      // Debugify removes synthetic uses and locations before writing YAML.
      if (P.DebugValue.match(Line))
        continue;
      if (P.Location.match(Masked, &Match))
        Line.resize(Match[0].begin() - Masked.data());
    }
    A Digests;
    const A *Masks = Row.getArray("registerMasks");
    if (Masks && !Masks->empty() &&
        !P.normalizeMasks(Line, Properties != nullptr, Digests))
      return O{{"error", "unknown register mask"}};
    if (!Line.empty())
      Lines.push_back(A{std::move(Line), std::move(Digests)});
  }
  return O{{"lines", std::move(Lines)}};
}
} // namespace mir
