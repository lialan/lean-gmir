//===- ReplayReport.cpp - The question that accepted evidence answers -----===//
//
// SPDX-License-Identifier: MIT
//
// Evidence has its own request, and it has no signature. So a replay cannot
// know if the request is the one of the reader. It shows the request, and it
// shows the rows that no kernel check covers. Nothing here changes the answer
// of a replay.
//
//===----------------------------------------------------------------------===//
#include "ProofRun.h"
#include "llvm/ADT/StringSwitch.h"

namespace mir {
namespace {
// The output has the names of the open rows only if there are not more.
constexpr unsigned MaxNames = 50;

// The kernel checks a claim again only for these words.
bool isChecked(StringRef Status) {
  return Status == "PROVED" || Status == "LICENSED" || Status == "REFUTED";
}

struct ReplayReport {
  const CommandChecks &State;
  const Options &Base;
  O Counts, Checked;
  A Names, Runs;
  // The runs of `gmir pass` for each saved input.
  std::map<std::string, std::set<std::string>> RunsByInput;
  std::map<std::string, Strings> LinesByInput;
  // The number of RUN lines that do not start with llc.
  std::map<std::string, unsigned> OtherLines;
  unsigned OpenRows = 0;

  static void increase(O &Numbers, StringRef Key, int64_t By = 1) {
    Numbers[Key.str()] = Numbers.getInteger(Key).value_or(0) + By;
  }

  void addRow(const std::string &Name, const O &Row) {
    auto Status = str(Row, "status");
    if (!isChecked(Status) && ++OpenRows <= MaxNames)
      Names.push_back(Name);
    // A rewrite has one object for each of two directions. A function has the
    // first direction in the row itself.
    std::string First = Status;
    if (const auto *Forward = Row.getObject("forward"))
      First = str(*Forward, "status");
    else if (auto Forward = Row.getString("forwardStatus"))
      First = Forward->str();
    if (isChecked(First))
      increase(Checked, "new_refines_old");
    if (const auto *Reverse = Row.getObject("reverse"))
      if (isChecked(str(*Reverse, "status")))
        increase(Checked, "old_refines_new");
  }

  void addRows(const O *Rows, const std::string &Prefix) {
    if (!Rows)
      return;
    std::map<std::string, const V *> Sorted;
    for (const auto &[Name, Row] : *Rows)
      Sorted[Name.str()] = &Row;
    for (const auto &[Name, Row] : Sorted)
      addRow(Prefix + Name, obj(*Row));
  }

  static void addDirection(O &Question, bool Forward) {
    Question["direction"] = Forward ? "new_refines_old" : "both";
  }

  // The request of one comparison, without the text of an interface.
  void addRun(const O &Run, const std::string &Directory) {
    auto Dir = Directory.empty() ? Base.out : Base.out / Directory;
    O Question;
    // A source check of `gmir review` has no request of its own.
    if (fs::exists(Dir / "request.json"))
      Question = obj(load(Dir / "request.json"));
    O Inputs;
    for (const auto *Name :
         {"input.ll", "input.mir", "right.mir", "delta.json", "capture.json"})
      if (fs::exists(Dir / Name))
        Inputs[Name] = sha(readFile((Dir / Name).native()));
    if (auto Interface = Question.getString("interface"))
      Inputs["interface"] = sha(*Interface);
    if (auto Forward = Question.getBoolean("forward"))
      if (!Question.getBoolean("diffOnly").value_or(false))
        addDirection(Question, *Forward);
    for (StringRef Key : {"interface", "forward", "leanSeconds"})
      Question.erase(Key);
    if (Question.getString("mode").value_or("") == "pass") {
      const auto *Name = flag(Question, "file") ? "input.mir" : "input.ll";
      auto Digest = str(Inputs, Name);
      RunsByInput[Digest].insert(str(Question, "run"));
      unsigned Count;
      auto Lines = commands(readFile((Dir / Name).native()), &Count);
      OtherLines[Digest] = Count - Lines.size();
      LinesByInput[Digest] = std::move(Lines);
    }
    Question["inputs"] = std::move(Inputs);
    if (auto It = State.Targets.find(Dir.native()); It != State.Targets.end()) {
      A Targets;
      for (const auto &[Triple, CPU] : It->second)
        Targets.push_back(O{{"triple", Triple}, {"cpu", CPU}});
      Question["targets"] = std::move(Targets);
    }
    if (!Directory.empty())
      Question["directory"] = Directory;
    if (const auto *Comparison = Run.get("comparison"))
      Question["comparison"] = *Comparison;
    Runs.push_back(std::move(Question));
  }

  void addReport(const O &Report, const std::string &Prefix) {
    if (const auto *Pulls = Report.getArray("prs"))
      for (const auto &Pull : *Pulls) {
        auto Number = num(object(obj(Pull), "pullRequest"), "pr");
        addReport(obj(Pull), "pr-" + std::to_string(Number) + "/");
      }
    if (const auto *List = Report.getArray("runs"))
      for (const auto &Item : *List) {
        const auto &Run = obj(Item);
        auto Directory = Prefix + Run.getString("directory").value_or("").str();
        addRun(Run, Directory);
        auto Name = Directory.empty() ? "" : Directory + "/";
        addRows(Run.getObject("functions"), Name);
        addRows(Run.getObject("validation"), Name + "validation/");
      }
    addRows(Report.getObject("functions"), Prefix);
    if (const auto *Results = Report.getArray("results"))
      for (const auto &Row : *Results) {
        addRow(str(obj(Row), "file"), obj(Row));
        increase(Counts, str(obj(Row), "status"));
      }
    // The counts of a list of PRs have the counts of each PR.
    if (!Prefix.empty())
      return;
    for (StringRef Key : {"counts", "validationCounts"})
      if (const auto *Numbers = Report.getObject(Key))
        for (const auto &[Status, Number] : *Numbers)
          increase(Counts, Status.str(), integer(Number));
  }

  O question() {
    O Request = obj(load(Base.out / "request.json"));
    auto Format = str(Request, "format");
    std::string Command =
        StringSwitch<std::string>(StringRef(Format).split('/').first)
            .Cases({"NativeRewriteRequest", "NativePRRequest", "NativePRList"},
                   "verify")
            .Case("NativeTranslationRequest", "validate")
            .Case("NativeReviewRequest", "review")
            .Case("NativePassRequest", "pass")
            .Default("");
    // Other requests name the command in the mode of each comparison.
    if (Command.empty() && !Runs.empty())
      Command = str(obj(Runs.front()), "mode");
    if (Command == "expectation")
      Command = "verify";
    O Result{{"command", Command}};
    // With --run, the evidence does not have each RUN line of an input. The
    // requests of a PR and of a review have their own lists.
    if (StringRef(Format).starts_with("RequestList/") ||
        StringRef(Format).starts_with("CaptureRequest/")) {
      A Missing;
      for (const auto &[Input, Lines] : LinesByInput)
        for (const auto &Line : Lines)
          if (!RunsByInput[Input].count(Line))
            Missing.push_back(O{{"input", Input}, {"run", Line}});
      if (!Missing.empty())
        Result["runsNotInEvidence"] = std::move(Missing);
      unsigned Skipped = 0;
      for (const auto &Entry : OtherLines)
        Skipped += Entry.second;
      if (Skipped)
        Result["skippedRunLines"] = Skipped;
    }
    if (auto Equiv = Request.getBoolean("equiv"))
      addDirection(Result, !*Equiv);
    else if (Command == "validate")
      addDirection(Result, false);
    // One comparison has only its own request.
    if (Runs.size() != 1 || obj(Runs.front()).get("directory"))
      Result["request"] = std::move(Request);
    if (!Runs.empty())
      Result["runs"] = std::move(Runs);
    return Result;
  }

  void print(const O &Report, O Answer) {
    addReport(Report, "");
    unsigned Closed = 0, Open = 0;
    for (const auto &[Status, Number] : Counts)
      (isChecked(Status) ? Closed : Open) += integer(Number);
    Checked["total"] = Closed;
    O NotChecked{{"total", Open}};
    if (OpenRows <= MaxNames)
      NotChecked["names"] = std::move(Names);
    Answer["counts"] = std::move(Counts);
    Answer["checked"] = std::move(Checked);
    Answer["notChecked"] = std::move(NotChecked);
    Answer["question"] = question();
    // OStream::attribute and the other functions that take a block are inline.
    // If this file instantiates one, the linker can take its closure from here
    // and the rest from LLVM. GCC and Clang store the captures of a closure in
    // different orders, so that mix of compilers exchanges two pointers.
    json::OStream J(outs());
    J.objectBegin();
    for (const auto *Key :
         {"libraryChecks", "status", "storedChecks", "summary", "counts",
          "checked", "notChecked", "question"})
      if (const auto *Value = Answer.get(Key)) {
        J.attributeBegin(Key);
        J.value(*Value);
        J.attributeEnd();
      }
    J.objectEnd();
    outs() << '\n';
  }
};
} // namespace

// The new fields come after the fields of older versions.
void CommandChecks::printReplay(const Options &Base, const O &Report) const {
  O Answer{{"status", "ACCEPTED"}, {"summary", field(Report, "summary")}};
  addChecks(Answer);
  ReplayReport{*this, Base, {}, {}, {}, {}}.print(Report, std::move(Answer));
}
} // namespace mir
