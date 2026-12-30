//===- TextFrames.cpp - Match LLVM machine pass dumps --------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "TextMIR.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Support/Regex.h"

namespace mir {
bool isSafeCaptureName(StringRef Name) {
  return !Name.empty() && llvm::all_of(Name, [](char C) {
    return isAlnum(C) || StringRef("-_.$").contains(C);
  });
}

// Check the original input before llc can print a name as part of a dump
// delimiter. Quoted IR identifiers can cross line boundaries.
O checkCaptureNames(StringRef Text) {
  Regex Block(R"(^bb\.[0-9]+\.([^(:]*)( \(.*\))?:)");
  Regex Quoted(R"ir([@%]"([^"]*)")ir");
  SmallVector<StringRef> Match;
  for (StringRef Line : llvm::split(Text, '\n')) {
    StringRef Name;
    if (Line.starts_with("name")) {
      StringRef Rest = Text.substr(Line.begin() - Text.begin() + 4).ltrim();
      if (!Rest.consume_front(":"))
        continue;
      Name = Rest.split('\n').first.trim(" \t");
      if (Name.size() >= 2 && Name.front() == Name.back() &&
          (Name.front() == '"' || Name.front() == '\''))
        Name = Name.drop_front().drop_back();
    } else if (Block.match(Line.ltrim(), &Match)) {
      Name = Match[1];
    }
    if (!Name.empty() && !isSafeCaptureName(Name))
      return O{{"unsafe", Name.str()}};
  }
  while (Quoted.match(Text, &Match)) {
    if (!Match[1].empty() && !isSafeCaptureName(Match[1]))
      return O{{"unsafe", Match[1].str()}};
    Text = Text.drop_front(Match[0].end() - Text.begin());
  }
  return O{};
}

A parseDumpFrames(StringRef Text) {
  Regex Legacy(
      R"(^# \*\*\* IR Dump (Before|After) (.+) \(([^()]+)\) \*\*\*:$)");
  Regex NewPM(
      R"(^[;#] \*\*\* IR Dump (Before|After) ([^[:space:]]+) on ([^[:space:]]+) \*\*\*$)");
  Regex Start("^# Machine code for function (.*):( .*)?$");
  Regex End("^# End machine code for function (.*)\\.$");
  Regex Marker("^# (Machine|End machine) code for function([^[:alnum:]_]|$)");
  A Frames;
  SmallVector<StringRef> Header;
  unsigned Index = 0;
  bool LegacyPM = false;
  const char *Begin = nullptr;
  auto Finish = [&](const char *Stop) {
    if (!Begin)
      return;
    StringRef Body(Begin, Stop - Begin);
    // Include truncated delimiters. A partial last instance must not
    // silently turn an earlier complete instance into the final one.
    StringRef First, Last;
    unsigned Count = 0;
    for (StringRef Line : llvm::split(Body, '\n')) {
      Line = Line.trim();
      if (!Line.starts_with("# ") || !Marker.match(Line))
        continue;
      if (!Count++)
        First = Line;
      Last = Line;
    }
    if (!Count)
      return;
    SmallVector<StringRef> Match;
    StringRef Name = Start.match(First, &Match) ? Match[1] : StringRef();
    bool Complete = Count == 2 && !Name.empty() && End.match(Last, &Match) &&
                    Match[1] == Name && (LegacyPM || Header[3] == Name);
    Frames.push_back(O{{"index", Index - 1},
                       {"position", Header[1].str()},
                       {"name", Header[2].str()},
                       {"id", (LegacyPM ? Header[3] : Header[2]).str()},
                       {"manager", LegacyPM ? "legacy" : "new"},
                       {"function", Name.str()},
                       {"text", Body.str()},
                       {"complete", Complete}});
  };
  for (StringRef Line : llvm::split(Text, '\n')) {
    if (!Line.starts_with("# *** IR Dump ") &&
        !Line.starts_with("; *** IR Dump "))
      continue;
    SmallVector<StringRef> Next;
    StringRef Title = Line.rtrim(" \t");
    bool IsLegacy = Legacy.match(Title, &Next);
    if (!IsLegacy && !NewPM.match(Title, &Next))
      continue;
    Finish(Line.begin());
    ++Index;
    Header = std::move(Next);
    LegacyPM = IsLegacy;
    Begin = Line.end();
  }
  Finish(Text.end());
  return Frames;
}

// A non-machine dump still consumes a position in the original log.
static StringRef collectInstances(const A &Frames, A &Pairs) {
  if (Frames.empty())
    return "no dump frame";
  DenseMap<std::pair<StringRef, StringRef>, unsigned> Counts;
  for (size_t I = 0; I < Frames.size(); I += 2) {
    const O &Before = obj(Frames[I]);
    if (I + 1 == Frames.size() || !flag(Before, "complete"))
      return "incomplete dump frame";
    const O &After = obj(Frames[I + 1]);
    if (!flag(After, "complete"))
      return "incomplete dump frame";
    unsigned Index = num(Before, "index");
    if (field(Before, "manager") != field(After, "manager") ||
        num(After, "index") != Index + 1)
      return "non-adjacent or incompatible dump frames";
    if (Before.getString("position") != "Before" ||
        After.getString("position") != "After" ||
        field(Before, "id") != field(After, "id") ||
        field(Before, "name") != field(After, "name") ||
        field(Before, "function") != field(After, "function"))
      return "Before frame without its After frame";
    auto Key =
        std::make_pair(*Before.getString("id"), *Before.getString("function"));
    Pairs.push_back(O{{"id", field(Before, "id")},
                      {"name", field(Before, "name")},
                      {"function", field(Before, "function")},
                      {"manager", field(Before, "manager")},
                      {"indices", A{Index, Index + 1}},
                      {"occurrence", Counts[Key]++},
                      {"before", field(Before, "text")},
                      {"after", field(After, "text")}});
  }
  return {};
}

O pairDumpFrames(const O &Request) {
  if (const A *Frames = Request.getArray("frames")) {
    A Pairs;
    if (auto Error = collectInstances(*Frames, Pairs); !Error.empty())
      return O{{"error", Error}};
    return O{{"pairs", std::move(Pairs)}};
  }
  O Checks;
  auto Fail = [&](StringRef Reason) {
    Checks["reason"] = Reason.str();
    return O{{"checks", std::move(Checks)}};
  };
  const V *Number = Request.get("occurrence");
  auto Occurrence = Number ? Number->getAsUINT64() : std::nullopt;
  if (!Occurrence)
    return Fail("invalid occurrence");
  auto Missing = [&](size_t Count) {
    return Fail("occurrence " + std::to_string(*Occurrence) + " of " +
                std::to_string(Count));
  };
  auto Log = Request.getString("log");
  if (!Log)
    return Fail("no dump frame");
  auto Frames = parseDumpFrames(*Log);
  for (const V &Row : Frames)
    if (!flag(obj(Row), "complete"))
      return Fail("incomplete dump frame");
  bool Explicit = Request.getArray("passes") != nullptr;
  A Pipeline;
  if (Explicit) {
    Pipeline = array(Request, "passes");
    if (Pipeline.empty() || llvm::any_of(Pipeline, [](const V &Pass) {
          return Pass.getAsString().value_or("").empty();
        }))
      return Fail("empty pass list");
  } else {
    Pipeline.push_back(field(Request, "first"));
    if (field(Request, "last") != Pipeline.front())
      Pipeline.push_back(field(Request, "last"));
  }
  const V &Name = field(Request, "function");
  if (Pipeline.size() == 1) {
    A Pairs;
    if (auto Error = collectInstances(Frames, Pairs); !Error.empty())
      return Fail(Error);
    const O *Selected = nullptr;
    unsigned Count = 0, Matches = 0;
    for (const V &Value : Pairs) {
      const O &Pair = obj(Value);
      if (field(Pair, "function") != Name ||
          (Pipeline.front() != nullptr &&
           field(Pair, "id") != Pipeline.front()))
        continue;
      ++Count;
      if (field(Pair, "occurrence").getAsUINT64() == Occurrence) {
        ++Matches;
        Selected = &Pair;
      }
    }
    Checks["frames"] = Count;
    if (Matches != 1)
      return Missing(Count);
    if (Explicit) {
      Checks["indices"] = field(*Selected, "indices");
      Checks["passes"] = std::move(Pipeline);
      Checks["occurrence"] = *Occurrence;
      Checks["scope"] = "pass";
    }
    return O{{"checks", std::move(Checks)},
             {"before", field(*Selected, "before")},
             {"after", field(*Selected, "after")}};
  }

  // A range binds only the endpoints. For an explicit pipeline every pass
  // must have both frames, in order, even in the runs we did not select.
  SmallVector<const O *> Rows;
  for (const V &Frame : Frames)
    if (field(obj(Frame), "function") == Name)
      Rows.push_back(&obj(Frame));
  size_t Width = Explicit ? 2 * Pipeline.size() : 2;
  if (Rows.size() % Width)
    return Fail("incomplete pipeline");
  for (size_t I = 0; I < Rows.size(); I += Width) {
    for (size_t J = 0; J < Width; ++J) {
      const O &Row = *Rows[I + J];
      if (field(Row, "id") != Pipeline[Explicit ? J / 2 : J] ||
          Row.getString("position") != (J % 2 ? "After" : "Before") ||
          field(Row, "manager") != field(*Rows[I], "manager"))
        return Fail("unexpected pass order or manager");
    }
    for (size_t J = 1; J < Width; ++J)
      if (num(*Rows[I + J], "index") != num(*Rows[I], "index") + J)
        return Fail("interleaved pipeline");
  }
  if (*Occurrence >= Rows.size() / Width)
    return Missing(Rows.size() / Width);
  auto Run = ArrayRef(Rows).slice(*Occurrence * Width, Width);
  A Indices;
  for (const O *Row : Run)
    Indices.push_back(field(*Row, "index"));
  Checks["frames"] = Rows.size();
  Checks["indices"] = std::move(Indices);
  Checks["passes"] = std::move(Pipeline);
  Checks["occurrence"] = *Occurrence;
  Checks["scope"] = Explicit ? "pipeline" : "range";
  return O{{"checks", std::move(Checks)},
           {"before", field(*Run.front(), "text")},
           {"after", field(*Run.back(), "text")}};
}

// Compare complete function documents, including registers, live-ins and
// frame metadata. Changes outside a function affect the entire module.
namespace {
struct Snapshot {
  SmallVector<StringRef> Lines, Shared;
  StringMap<ArrayRef<StringRef>> Functions;

  std::string read(StringRef Text) {
    Text.split(Lines, '\n');
    O Result = parseMIRDocuments(Lines);
    if (auto Error = Result.getString("error"))
      return Error->str();
    unsigned Next = 0;
    for (const V &Item : array(Result, "documents")) {
      const O &Doc = obj(Item);
      unsigned Begin = num(Doc, "begin"), End = num(Doc, "end");
      Shared.append(Lines.begin() + Next, Lines.begin() + Begin);
      Functions[*Doc.getString("name")] =
          ArrayRef(Lines).slice(Begin, End - Begin);
      Next = End;
    }
    Shared.append(Lines.begin() + Next, Lines.end());
    return {};
  }
};
} // namespace

static bool isLegalizedPair(ArrayRef<StringRef> Before,
                            ArrayRef<StringRef> After, StringRef First,
                            StringRef Last) {
  if (Before.size() != After.size())
    return false;
  for (auto [Old, New] : llvm::zip_equal(Before, After)) {
    StringRef Suffix = Old;
    if (Suffix.consume_front("legalized: ") && Suffix.ltrim(" ") == "false") {
      if (!New.ends_with("true") || New.drop_back(4) != Old.drop_back(5))
        return false;
    } else if (Old != New) {
      return false;
    }
  }
  auto [Header, Body] = First.split('\n');
  return Last.consume_front(Header) && Last.consume_front(", Legalized\n") &&
         Last == Body;
}

O unchangedPassFunctions(const O &Request) {
  auto Log = Request.getString("log");
  auto Left = Request.getString("before");
  auto Right = Request.getString("after");
  if (!Log || !Left || !Right || !Request.getArray("passes"))
    return O{{"error", "missing pass capture"}};
  const A &Passes = array(Request, "passes");
  A Pairs, Same;
  if (Passes.size() != 1 ||
      !collectInstances(parseDumpFrames(*Log), Pairs).empty())
    return O{{"same", A{}}};
  Snapshot Before, After;
  if (auto Error = Before.read(*Left); !Error.empty())
    return O{{"error", Error}};
  if (auto Error = After.read(*Right); !Error.empty())
    return O{{"error", Error}};
  if (Before.Shared != After.Shared ||
      Before.Functions.size() != After.Functions.size() ||
      llvm::any_of(Before.Functions, [&](const auto &Entry) {
        return !After.Functions.contains(Entry.getKey());
      }))
    return O{{"same", A{}}};

  DenseMap<StringRef, unsigned> Counts;
  for (const V &Pair : Pairs)
    ++Counts[*obj(Pair).getString("function")];
  const V &Pass = Passes.front();
  for (const V &Item : Pairs) {
    const O &Pair = obj(Item);
    StringRef Name = *Pair.getString("function");
    if (Counts[Name] != 1 || field(Pair, "id") != Pass ||
        !Before.Functions.contains(Name))
      continue;
    auto Old = Before.Functions.lookup(Name),
         New = After.Functions.lookup(Name);
    StringRef First = Pair.getString("before")->trim();
    StringRef Last = Pair.getString("after")->trim();
    // Allow a stage change only if both printers record the transition.
    if (Old == New ? First == Last
                   : (Pass == "legalizer" || Pass == "LegalizerPass") &&
                         isLegalizedPair(Old, New, First, Last))
      Same.push_back(Name.str());
  }
  return O{{"same", std::move(Same)}};
}
} // namespace mir
