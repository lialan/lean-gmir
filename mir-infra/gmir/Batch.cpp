//===- Batch.cpp - Dispatch verification jobs and combine reports ---------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "Diagnostic.h"
#include "Driver.h"
#include "IRFacts.h"
#include "PassRun.h"
#include "Report.h"
#include "RewriteRun.h"
#include <utility>

namespace mir {
namespace {
struct Session {
  Options RequestOptions;
  Evidence &Files;
  CommandChecks State;
  ModuleCache Modules;
  std::string Manifest;
  // The command of --run for several inputs, or empty.
  std::string SelectedRun;

  // Make the list of runs again from the saved inputs. Without --run,
  // `gmir pass` runs each RUN line of each input in order. The lists of other
  // commands have their own checks, see run().
  void checkRuns(const Options &Base, unsigned Count) {
    std::string Mode;
    Strings Expected;
    std::string Input;
    O Common;
    // The passes of the runs, and if one of them comes from --pass.
    std::set<std::string> Passes;
    bool Requested = false;
    // Old evidence of --run does not have the command in the list. It looks
    // like a list from which runs were removed, so the text names both.
    auto CheckList = [](bool Valid) {
      require(Valid,
              "RUN line replay mismatch: the runs are not the RUN lines of the "
              "saved input files. If an older version of gmir made this "
              "evidence with --run, make the evidence again");
    };
    for (unsigned I = 0; I < Count; ++I) {
      auto Dir = Base.out / ("run-" + std::to_string(I));
      O Child = obj(load(Dir / "request.json"));
      if (!I)
        Mode = str(Child, "mode");
      require(str(Child, "mode") == Mode, "mixed commands in a list");
      if (Mode != "pass") {
        require((Mode == "expectation" || Mode == "offline") &&
                    SelectedRun.empty(),
                "unexpected comparison in a list");
        continue;
      }
      auto Run = str(Child, "run");
      bool MIR = flag(Child, "file");
      auto Text = readFile((Dir / (MIR ? "input.mir" : "input.ll")).native());
      if (!SelectedRun.empty()) {
        require(Run == SelectedRun, "RUN line replay mismatch");
      } else {
        // The first run of an input starts the list of its RUN lines.
        if (Expected.empty()) {
          Expected = commands(Text);
          Input = Text;
        }
        CheckList(Text == Input && Run == Expected.front());
        Expected.erase(Expected.begin());
      }
      // The RUN line of a MIR input can have the pass. Otherwise it comes from
      // --pass. That option is for all runs, so a RUN line with another pass
      // is an error in the first run too.
      std::string LinePass;
      auto Pass = str(Child, "pass");
      if (MIR && inferPipeline(Run, LinePass).empty())
        require(Pass == LinePass, "the RUN line of a run has another pass");
      else
        Requested = true;
      Passes.insert(std::move(Pass));
      require(!Requested || Passes.size() == 1, "mixed passes in a list");
      // The content of the input decides `file`, see capture(). Each other
      // field comes from the options of the command.
      for (StringRef Key : {"run", "pass", "file"})
        Child.erase(Key);
      if (!I)
        Common = std::move(Child);
      else
        require(Common == Child, "mixed proof modes in a list");
    }
    CheckList(Expected.empty());
  }

  int run(std::vector<unsigned> Numbers) {
    const Options Base = RequestOptions;
    Diagnostic Context(Base.replay ? "replay" : "request",
                       Base.replay ? "REPLAY_FAILED" : "INVALID_REQUEST",
                       (Base.replay ? Base.out : Base.source).native());
    if (Base.replay)
      inventory(Base.out);
    if (Base.command == "validate")
      return validateTranslation(State, RequestOptions, Files);
    std::vector<Options> Jobs;
    V Pull(nullptr);
    if (Base.replay) {
      auto Index = load(Base.out / "request.json");
      auto Format = str(obj(Index), "format");
      require((Format == "NativeReviewRequest/v1") == !Base.BaseLLC.empty(),
              "supply both trusted compilers only for review replay");
      if (Format == "NativePRList/v1") {
        for (const auto &Number : array(obj(Index), "prs"))
          Numbers.push_back(integer(Number));
        return State.finish(Base, verifyPulls(Base, Numbers), Files);
      }
      bool PRRequest =
          Format == "NativePRRequest/v1" || Format == "NativePRRequest/v2";
      require(Base.PRTools.empty() || PRRequest,
              "--pr-tools requires PR evidence");
      if (Format == "NativeRewriteRequest/v1")
        return replayRewrites(State, RequestOptions, Files, obj(Index));
      if (Format == "NativeTranslationRequest/v1")
        return validateTranslation(State, RequestOptions, Files);
      if (PRRequest || Format == "NativeReviewRequest/v1" ||
          Format == "NativePassRequest/v1")
        Pull = prepareComparison(Base, &obj(Index), Jobs);
      else if (str(obj(Index), "format") == "RequestList/v1") {
        auto Count = num(obj(Index), "count");
        require(Count > 1 && Count <= 256, "batch length");
        if (auto Run = obj(Index).getString("run")) {
          require(!Run->empty(), "empty --run");
          SelectedRun = Run->str();
        }
        checkRuns(Base, Count);
        Jobs.resize(Count, Base);
      } else
        Jobs.push_back(Base);
    } else if (Numbers.size() > 1) {
      return State.finish(Base, verifyPulls(Base, Numbers), Files);
    } else if (Base.PR || Base.command == "review") {
      Pull = prepareComparison(Base, nullptr, Jobs);
    } else if (Base.command == "pass") {
      SelectedRun = Base.run;
      for (auto &File : Base.sources) {
        auto Source = fs::absolute(File);
        Context.Fields["file"] = Source.string();
        auto Commands = Base.run.empty() ? commands(readFile(Source.native()))
                                         : Strings{Base.run};
        for (auto &Command : Commands) {
          auto Job = Base;
          Job.source = Source;
          Job.run = Command;
          Jobs.push_back(std::move(Job));
          require(Jobs.size() <= 256, "too many pass inputs");
        }
      }
    } else
      Jobs.push_back(Base);
    // Derive the ordered job list from a single manifest on both paths.
    // Each child must carry the same manifest, even during strict replay.
    auto First = Jobs.size() == 1 ? Base.out : Base.out / "run-0";
    std::string Mode = Base.command;
    if (!Pull.getAsObject() && Base.replay)
      Mode = str(obj(load(First / "request.json")), "mode");
    if (!Pull.getAsObject() && Mode == "expectation") {
      auto Source = Base.replay ? First / "input.mir" : Base.source;
      auto Text = readFile(Source.native());
      unsigned Count;
      auto Runs = commands(Text, &Count);
      require(Count && Count <= 256 && Runs.size() == Count,
              "expected llc RUN directives");
      require(!Base.replay || Count == Jobs.size(), "MIR RUN count mismatch");
      Jobs.resize(Count, Base);
      O Common;
      for (unsigned I = 0; I < Count; ++I) {
        auto &Job = Jobs[I];
        Job.command = "expectation";
        Job.run = Runs[I];
        if (!Base.replay)
          continue;
        auto Dir = Count == 1 ? First : Base.out / ("run-" + std::to_string(I));
        auto Child = load(Dir / "request.json");
        require(str(obj(Child), "mode") == Mode &&
                    str(obj(Child), "run") == Job.run &&
                    readFile((Dir / "input.mir").native()) == Text,
                "MIR RUN replay mismatch");
        auto &Fields = *Child.getAsObject();
        Fields.erase("run");
        if (!I)
          Common = Fields;
        else
          require(Common == Fields, "mixed MIR proof modes");
      }
    }
    bool Offline = !Pull.getAsObject() && Mode == "offline";
    if (Offline) {
      auto Dir = Base.replay ? First : Base.source;
      require(!fs::is_symlink(Dir / "capture.json"),
              "offline manifest is a link");
      Manifest = readFile((Dir / "capture.json").native());
      auto Inputs = offlineInputs(Manifest, Dir);
      require(!Base.replay || Inputs.size() == Jobs.size(),
              "offline batch length");
      Jobs.resize(Inputs.size(), Base);
      for (unsigned I = 0; I < Inputs.size(); ++I)
        Jobs[I].Offline = std::move(Inputs[I]);
      if (Base.replay && Jobs.size() == 2) {
        auto Left = load(First / "request.json");
        auto Right = load(Base.out / "run-1" / "request.json");
        require(flag(obj(Left), "diffOnly") == flag(obj(Right), "diffOnly") &&
                    obj(Left).getBoolean("total") ==
                        obj(Right).getBoolean("total") &&
                    obj(Left).getString("semanticProfile") ==
                        obj(Right).getString("semanticProfile") &&
                    obj(Left).getInteger("leanSeconds") ==
                        obj(Right).getInteger("leanSeconds"),
                "mixed offline proof modes");
      }
    }
    return State.finish(Base, runJobs(Base, Pull, Jobs), Files);
  }

  V verifyPulls(const Options &Base, ArrayRef<unsigned> Numbers) {
    require(Numbers.size() > 1 && Numbers.size() <= 256 && Base.BaseLLC.empty(),
            "expected 2 to 256 PRs without a fixed compiler pair");
    std::string Main;
    O Counts, Mode;
    A Reports;
    unsigned Checks = 0, ExpectationRefutations = 0;
    O Stored;
    std::set<unsigned> Seen;
    for (unsigned Number : Numbers) {
      require(Number && Seen.insert(Number).second, "invalid PR list");
      Options Child = Base;
      Child.PR = Number;
      auto Dir = "pr-" + std::to_string(Number);
      Child.out /= Dir;
      Child.tmp /= Dir;
      Files.expected.insert(Child.out);
      require(fs::create_directory(Child.tmp) &&
                  (Base.replay ? fs::is_directory(Child.out)
                               : fs::create_directory(Child.out)),
              "missing or invalid PR directory");
      V Saved = Base.replay ? load(Child.out / "request.json") : V(nullptr);
      if (Base.replay) {
        auto Format = str(obj(Saved), "format");
        require((Format == "NativePRRequest/v1" ||
                 Format == "NativePRRequest/v2") &&
                    num(obj(Saved), "pr") == Number,
                "PR list entry mismatch");
      }
      std::vector<Options> Jobs;
      auto Pull = prepareComparison(Child, Saved.getAsObject(), Jobs, Main);
      const auto &Request = obj(Pull);
      O Settings;
      for (const auto *Key :
           {"format", "diffOnly", "semanticProfile", "leanSeconds"})
        Settings[Key] = field(Request, Key);
      if (Main.empty()) {
        Main = str(object(Request, "pins"), "main");
        Mode = std::move(Settings);
      } else {
        require(Mode == Settings, "mixed PR verification modes");
      }
      // Each directory remains independently replayable.
      Session Check{Child, Files};
      auto Report = Check.runJobs(Child, Pull, Jobs);
      if (Check.State.audited) {
        if (State.identity == V(nullptr))
          State.identity = std::move(Check.State.identity);
        else
          require(State.identity == Check.State.identity,
                  "model changed between PRs");
        State.audited = true;
      }
      // The output of this command has its own checks, and the report has the
      // checks of the reports that it contains.
      State.LibraryRuns += Check.State.LibraryRuns;
      State.Targets.merge(Check.State.Targets);
      addStored(State.StoredChecks, Check.State.StoredChecks);
      Checks += num(obj(Report), "libraryChecks");
      if (const auto *Recorded = obj(Report).getObject("storedChecks"))
        addStored(Stored, *Recorded);
      addCounts(Counts, object(obj(Report), "counts"));
      ExpectationRefutations += object(obj(Report), "summary")
                                    .getInteger("expectationRefutations")
                                    .value_or(0);
      Reports.push_back(std::move(Report));
    }
    O Index{{"format", "NativePRList/v1"},
            {"main", Main},
            {"prs", A(Numbers)},
            {"mode", std::move(Mode)}};
    Files.artifact(Base, "request.json", bytes(O(Index)) + "\n");
    Verdict Summary;
    Summary.add(Counts);
    V Result = O{{"format", "NativePRBatch/v1"},
                 {"engine", "llvm-cpp"},
                 {"main", Main},
                 {"prs", std::move(Reports)},
                 {"counts", std::move(Counts)},
                 {"summary", Summary.summary(ExpectationRefutations)},
                 {"libraryChecks", Checks}};
    if (!Stored.empty())
      (*Result.getAsObject())["storedChecks"] = std::move(Stored);
    Files.artifact(Base, "report.json", bytes(Result) + "\n");
    return Result;
  }

  static void addStored(O &Checks, const O &More) {
    for (const auto &Item : More)
      require(Checks.try_emplace(Item.first, Item.second).first->second ==
                  Item.second,
              "library changed between PRs");
  }

  static void addCounts(O &Counts, const O &More) {
    for (const auto &KV : More) {
      // Child reports can be destroyed before the parent is serialized.
      auto Name = StringRef(KV.first).str();
      Counts[Name] = Counts.getInteger(Name).value_or(0) + integer(KV.second);
    }
  }

  V runJobs(const Options &Base, const V &Pull, std::vector<Options> &Jobs) {
    V Result(nullptr);
    const auto *PR = Pull.getAsObject();
    if (!PR && Jobs.size() == 1) {
      Options Opt = Jobs.front();
      Result = runOne(State, Opt, Files, Modules, Manifest, nullptr);
    } else {
      V Index = PR ? Pull
                   : V(O{{"format", "RequestList/v1"}, {"count", Jobs.size()}});
      // The saved inputs cannot show that --run replaced their RUN lines.
      if (!SelectedRun.empty())
        (*Index.getAsObject())["run"] = SelectedRun;
      Files.artifact(Base, "request.json", bytes(Index) + "\n");
      O Counts;
      if (PR) {
        if (auto *Tests = PR->getArray("tests"))
          for (const auto &Test : *Tests)
            Files.expected.insert(Base.out / str(obj(Test), "file"));
        unsigned Missing = num(*PR, "unsupportedTests");
        unsigned Failures = PR->getInteger("compilationFailures").value_or(0);
        if (Failures)
          Counts["COMPILATION_FAILURE"] = Failures;
        if (Missing || (!Failures && Jobs.empty()))
          Counts["UNSUPPORTED"] = std::max(1u, Missing);
      }
      O ValidationCounts, CountsByComparison;
      unsigned ExpectationRefutations = 0;
      A Runs, Digests;
      unsigned I = 0;
      std::optional<RunProofs> Proofs;
      if (Jobs.size() > 1 && !Base.replay && !Base.NoCache && !Base.diffOnly)
        Proofs.emplace();
      for (auto &Job : Jobs) {
        Options Opt = Job;
        std::string Dir = "run-" + std::to_string(I++);
        Opt.out /= Dir;
        Files.expected.insert(Opt.out);
        Opt.tmp /= Dir;
        require(fs::create_directory(Opt.tmp), "batch workspace");
        if (!Base.replay)
          require(fs::create_directory(Opt.out), "batch output");
        else
          require(!fs::is_symlink(Opt.out) && fs::is_directory(Opt.out),
                  "batch entry");
        O Run;
        std::string Digest;
        if (Job.command == "validate") {
          const auto &Test = obj(array(*PR, "inputs")[I - 1]);
          Run["status"] = Test.getString("status").value_or("UNSUPPORTED");
          Run["reason"] = str(Test, "reason");
          Run["functions"] = O{};
          Run["stop"] = Job.Stop;
          // Only the head dump is available for this independent check.
          Files.artifact(Opt, "right.mir", readFile(Job.other.native()));
        } else {
          auto Child = runOne(State, Opt, Files, Modules, Manifest,
                              Proofs ? &*Proofs : nullptr);
          Digest = sha(bytes(Child));
          const auto &Row = obj(Child);
          addCounts(Counts, object(Row, "counts"));
          Run = obj(array(Row, "runs")[0]);
          // A failed expectation need not be a compiler regression. Group
          // dispatched jobs separately from skipped tests and local slices.
          bool Scoped = PR && PR->getBoolean("scopedVerdicts").value_or(false);
          if (Scoped && Job.command == "expectation")
            ExpectationRefutations +=
                object(Row, "counts").getInteger("REFUTED").value_or(0);
          if (Scoped || (PR && PR->getBoolean("compareMIR").value_or(false))) {
            auto Name = Job.command == "expectation"
                            ? "expected_mir_refines_input"
                            : Job.Comparison;
            Run["comparison"] = Name;
            auto &Group = CountsByComparison[Name];
            if (Group == nullptr)
              Group = O{};
            addCounts(*Group.getAsObject(), object(Row, "counts"));
          }
        }
        if (!Job.TranslationSource.empty()) {
          Run["validationScope"] = "source IR vs head output";
          checkTranslation(State, Opt, Files,
                           readFile(Job.TranslationSource.native()),
                           readFile(Job.other.native()), Run, ValidationCounts);
        }
        if (PR)
          Run["test"] = array(*PR, "inputs")[I - 1];
        Run["directory"] = Dir;
        Digests.push_back(Digest.empty() ? sha(bytes(O(Run))) : Digest);
        Runs.push_back(std::move(Run));
      }
      Verdict Summary;
      Summary.add(Counts);
      Summary.add(ValidationCounts);
      auto Totals = Summary.summary(ExpectationRefutations);
      for (const auto &Run : Runs)
        if (const auto *Rows = obj(Run).getObject("validation"))
          countReplays(Totals, *Rows);
      Result = O{{"format", "NativeBatch/v1"},  {"engine", "llvm-cpp"},
                 {"runs", std::move(Runs)},     {"digests", std::move(Digests)},
                 {"counts", std::move(Counts)}, {"summary", std::move(Totals)}};
      State.recordChecks(*Result.getAsObject(), Base);
      if (PR) {
        auto &Report = *Result.getAsObject();
        bool Review = !Base.BaseLLC.empty();
        Report["format"] = Review ? "NativeReview/v1"
                           : str(*PR, "format") == "NativePassRequest/v1"
                               ? "NativePass/v1"
                               : "NativePR/v1";
        Report[Review ? "review" : "pullRequest"] = Pull;
        if (!CountsByComparison.empty())
          Report["countsByComparison"] = std::move(CountsByComparison);
        if (!ValidationCounts.empty())
          Report["validationCounts"] = std::move(ValidationCounts);
      }
      Files.artifact(Base, "report.json", bytes(Result) + "\n");
    }
    return Result;
  }
};

} // namespace

int runBatch(Options &Opt, std::vector<unsigned> Numbers) {
  Evidence Files;
  return Session{Opt, Files}.run(std::move(Numbers));
}
} // namespace mir
