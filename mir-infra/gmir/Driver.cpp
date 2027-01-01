#include "Diagnostic.h"
#include "IRFacts.h"
#include "PassRun.h"
#include "ProofRun.h"
#include "Report.h"
#include "RewriteRun.h"
#include "Workers.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <map>
#include <utility>
namespace mir {
namespace {
struct Session {
  Options opt;
  Evidence &Files;
  CommandChecks State;
  ModuleCache Modules;
  std::string Manifest;

  int run(std::vector<unsigned> Numbers) {
    const Options base = opt;
    Diagnostic Context(base.replay ? "replay" : "request",
                       base.replay ? "REPLAY_FAILED" : "INVALID_REQUEST",
                       (base.replay ? base.out : base.source).native());
    if (base.replay)
      inventory(base.out);
    if (base.command == "validate")
      return validateTranslation(State, opt, Files);
    std::vector<Options> jobs;
    V Pull(nullptr);
    if (base.replay) {
      auto index = load(base.out / "request.json");
      auto Format = str(obj(index), "format");
      require((Format == "NativeReviewRequest/v1") == !base.BaseLLC.empty(),
              "supply both trusted compilers only for review replay");
      if (Format == "NativePRList/v1") {
        for (const auto &Number : array(obj(index), "prs"))
          Numbers.push_back(integer(Number));
        return State.finish(base, verifyPulls(base, Numbers), Files);
      }
      bool PRRequest =
          Format == "NativePRRequest/v1" || Format == "NativePRRequest/v2";
      require(base.PRTools.empty() || PRRequest,
              "--pr-tools requires PR evidence");
      if (Format == "NativeRewriteRequest/v1")
        return replayRewrites(State, opt, Files, obj(index));
      if (Format == "NativeTranslationRequest/v1")
        return validateTranslation(State, opt, Files);
      if (PRRequest || Format == "NativeReviewRequest/v1" ||
          Format == "NativePassRequest/v1")
        Pull = prepareComparison(base, &obj(index), jobs);
      else if (str(obj(index), "format") == "RequestList/v1") {
        auto n = num(obj(index), "count");
        require(n > 1 && n <= 256, "batch length");
        jobs.resize(n, base);
      } else
        jobs.push_back(base);
    } else if (Numbers.size() > 1) {
      return State.finish(base, verifyPulls(base, Numbers), Files);
    } else if (base.PR || base.command == "review") {
      Pull = prepareComparison(base, nullptr, jobs);
    } else if (base.command == "pass") {
      for (auto &file : base.sources) {
        auto src = fs::absolute(file);
        Context.Fields["file"] = src.string();
        auto specs = base.run.empty() ? commands(readFile(src.native()))
                                      : Strings{base.run};
        for (auto &cmd : specs) {
          auto q = base;
          q.source = src;
          q.run = cmd;
          jobs.push_back(std::move(q));
          require(jobs.size() <= 256, "too many pass inputs");
        }
      }
    } else
      jobs.push_back(base);
    // Derive the ordered job list from a single manifest on both paths.
    // Each child must carry the same manifest, even during strict replay.
    auto First = jobs.size() == 1 ? base.out : base.out / "run-0";
    std::string Mode = base.command;
    if (!Pull.getAsObject() && base.replay)
      Mode = str(obj(load(First / "request.json")), "mode");
    if (!Pull.getAsObject() && Mode == "expectation") {
      auto Source = base.replay ? First / "input.mir" : base.source;
      auto Text = readFile(Source.native());
      unsigned Count;
      auto Runs = commands(Text, &Count);
      require(Count && Count <= 256 && Runs.size() == Count,
              "expected llc RUN directives");
      require(!base.replay || Count == jobs.size(), "MIR RUN count mismatch");
      jobs.resize(Count, base);
      O Common;
      for (unsigned I = 0; I < Count; ++I) {
        auto &Job = jobs[I];
        Job.command = "expectation";
        Job.run = Runs[I];
        if (!base.replay)
          continue;
        auto Dir = Count == 1 ? First : base.out / ("run-" + std::to_string(I));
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
      auto Dir = base.replay ? First : base.source;
      require(!fs::is_symlink(Dir / "capture.json"),
              "offline manifest is a link");
      Manifest = readFile((Dir / "capture.json").native());
      auto Inputs = offlineInputs(Manifest, Dir);
      require(!base.replay || Inputs.size() == jobs.size(),
              "offline batch length");
      jobs.resize(Inputs.size(), base);
      for (unsigned I = 0; I < Inputs.size(); ++I)
        jobs[I].Offline = std::move(Inputs[I]);
      if (base.replay && jobs.size() == 2) {
        auto Left = load(First / "request.json");
        auto Right = load(base.out / "run-1" / "request.json");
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
    return State.finish(base, runJobs(base, Pull, jobs), Files);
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
    V result(nullptr);
    const auto *PR = Pull.getAsObject();
    if (!PR && Jobs.size() == 1) {
      Options opt = Jobs.front();
      result = runOne(State, opt, Files, Modules, Manifest);
    } else {
      V Index = PR ? Pull
                   : V(O{{"format", "RequestList/v1"}, {"count", Jobs.size()}});
      Files.artifact(Base, "request.json", bytes(Index) + "\n");
      O counts;
      if (PR) {
        if (auto *Tests = PR->getArray("tests"))
          for (const auto &Test : *Tests)
            Files.expected.insert(Base.out / str(obj(Test), "file"));
        unsigned Missing = num(*PR, "unsupportedTests");
        unsigned Failures = PR->getInteger("compilationFailures").value_or(0);
        if (Failures)
          counts["COMPILATION_FAILURE"] = Failures;
        if (Missing || (!Failures && Jobs.empty()))
          counts["UNSUPPORTED"] = std::max(1u, Missing);
      }
      O ValidationCounts, CountsByComparison;
      unsigned ExpectationRefutations = 0;
      A runs, digests;
      unsigned i = 0;
      for (auto &Job : Jobs) {
        Options opt = Job;
        std::string dir = "run-" + std::to_string(i++);
        opt.out /= dir;
        Files.expected.insert(opt.out);
        opt.tmp /= dir;
        require(fs::create_directory(opt.tmp), "batch workspace");
        if (!Base.replay)
          require(fs::create_directory(opt.out), "batch output");
        else
          require(!fs::is_symlink(opt.out) && fs::is_directory(opt.out),
                  "batch entry");
        O Run;
        std::string Digest;
        if (Job.command == "validate") {
          const auto &Test = obj(array(*PR, "inputs")[i - 1]);
          Run["status"] = Test.getString("status").value_or("UNSUPPORTED");
          Run["reason"] = str(Test, "reason");
          Run["functions"] = O{};
          Run["stop"] = Job.Stop;
          // Only the head dump is available for this independent check.
          Files.artifact(opt, "right.mir", readFile(Job.other.native()));
        } else {
          auto Child = runOne(State, opt, Files, Modules, Manifest);
          Digest = sha(bytes(Child));
          const auto &Row = obj(Child);
          addCounts(counts, object(Row, "counts"));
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
          checkTranslation(State, opt, Files,
                           readFile(Job.TranslationSource.native()),
                           readFile(Job.other.native()), Run, ValidationCounts);
        }
        if (PR)
          Run["test"] = array(*PR, "inputs")[i - 1];
        Run["directory"] = dir;
        digests.push_back(Digest.empty() ? sha(bytes(O(Run))) : Digest);
        runs.push_back(std::move(Run));
      }
      Verdict v;
      v.add(counts);
      v.add(ValidationCounts);
      auto Totals = v.summary(ExpectationRefutations);
      for (const auto &Run : runs)
        if (const auto *Rows = obj(Run).getObject("validation"))
          countReplays(Totals, *Rows);
      result = O{{"format", "NativeBatch/v1"},  {"engine", "llvm-cpp"},
                 {"runs", std::move(runs)},     {"digests", std::move(digests)},
                 {"counts", std::move(counts)}, {"summary", std::move(Totals)}};
      State.recordChecks(*result.getAsObject(), Base);
      if (PR) {
        auto &Report = *result.getAsObject();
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
      Files.artifact(Base, "report.json", bytes(result) + "\n");
    }
    return result;
  }
};

// Read the limits of a search and the use of the library store. Each
// command that starts Lean accepts them.
static std::vector<char *> searchOptions(Options &Opt, ArrayRef<char *> Args) {
  std::vector<char *> Rest;
  bool Seen[2] = {};
  for (; !Args.empty(); Args = Args.drop_front()) {
    StringRef Name = Args.front();
    if (Name == "--no-cache") {
      Opt.NoCache = true;
      continue;
    }
    if (Name == "--check-library") {
      Opt.CheckLibrary = true;
      continue;
    }
    bool Time = Name == "--lean-seconds";
    if (!Time && Name != "--witness-queries") {
      Rest.push_back(Args.front());
      continue;
    }
    require(!std::exchange(Seen[Time], true), "duplicate " + Name);
    require(Time || Opt.command != "replay",
            "replay makes no search: --witness-queries");
    Args = Args.drop_front();
    unsigned Value;
    bool Valid = !Args.empty() &&
                 llvm::all_of(StringRef(Args.front()), isDigit) &&
                 !StringRef(Args.front()).getAsInteger(10, Value) &&
                 Value <= 1000000 && (Value || !Time);
    require(Valid, Name + (Time ? " expects an integer from 1 to 1000000"
                                : " expects an integer from 0 to 1000000"));
    if (Time)
      Opt.LeanSeconds = Value;
    else
      Opt.WitnessQueries = Value;
  }
  return Rest;
}

int mainImpl(int argc, char **argv) {
  if (argc == 2 &&
      (StringRef(argv[1]) == "--help" || StringRef(argv[1]) == "-h")) {
    outs() << "usage: gmir COMMAND [OPTIONS]\n"
              "  analyze, check, eval, prove, export-lean, verify, review, "
              "validate, pass, diff, offline, replay, extract-combine\n"
              "Limits of a proof or a counterexample search:\n"
              "  --lean-seconds N     time for each Lean process (default 90)\n"
              "  --witness-queries N  queries that make a witness smaller "
              "(default: at most 400, 0: keep the first one)\n"
              "Check of the Lean library, one time for each content:\n"
              "  --check-library      make the check also if it succeeded "
              "before\n"
              "  --no-cache           do not use or store a success "
              "(GMIR_LIBRARY_STORE=0: the same),\n"
              "                       and give each proof and counterexample\n"
              "                       to Lean again in the replay of a new "
              "certificate\n";
    return 0;
  }
  require(argc >= 3, "expected a command and arguments (see gmir --help)");
  Options o;
  auto Executable =
      sys::fs::getMainExecutable(argv[0], reinterpret_cast<void *>(&mainImpl));
  require(!Executable.empty(), "cannot locate native executable");
  o.bin = fs::path(Executable).parent_path();
  o.root = o.bin.parent_path().parent_path();
  o.command = argv[1];
  if (o.command == "run-text" || o.command == "ir-info" ||
      o.command == "mir-text") {
    require(argc == (o.command == "mir-text" ? 4 : 3), "expected a text mode");
    auto Input = MemoryBuffer::getSTDIN();
    require(bool(Input), "cannot read input text");
    StringRef Text = (*Input)->getBuffer();
    O Result;
    if (o.command == "mir-text")
      Result = parseMIRText(argv[2], argv[3], Text);
    else if (o.command == "ir-info")
      Result = irInfo(argv[2], Text);
    else
      Result = parseRunText(argv[2], Text);
    outs() << V(std::move(Result)) << '\n';
    return 0;
  }
  if (o.command == "run-options") {
    require(argc >= 4, "expected mode and architecture");
    SmallVector<StringRef> Tokens(argv + 4, argv + argc);
    outs() << V(runOptions(argv[2], argv[3], Tokens)) << '\n';
    return 0;
  }
  if (o.command == "check-combiner") {
    require(argc == 6, "expected mode, pipeline, target and selector");
    outs() << V(checkCombiner(argv[2], argv[3], argv[4], argv[5])) << '\n';
    return 0;
  }
  if (o.command == "extract-combine") {
    if (argc == 3 && StringRef(argv[2]) == "--help") {
      outs() << "usage: gmir extract-combine LLVM_INCLUDE RULE_OR_GROUP\n";
      return 0;
    }
    require(argc == 4, "expected an LLVM include directory and selector");
    outs() << V(extractCombines(argv[2], argv[3])) << '\n';
    return 0;
  }
  if (o.command == "verify" && argc == 3 && StringRef(argv[2]) == "--help") {
    outs()
        << "usage: gmir verify FILE... [--equiv] [--explain] [--no-cache]\n"
           "       gmir verify --mir-checks TEST.mir [--equiv | --diff-only]\n"
           "       gmir verify --pr NUMBER... [--pr-tools FILE | --base-llc "
           "FILE --head-llc "
           "FILE] [--equiv | --diff-only]\n"
           "All forms accept --output DIR and --strict-ci.\n";
    return 0;
  }
  if (o.command == "validate" && argc == 3 && StringRef(argv[2]) == "--help") {
    outs() << "usage: gmir validate SOURCE.ll TARGET.mir [--output DIR] "
              "[--strict-ci]\n";
    return 0;
  }
  if (o.command == "review" && argc == 3 && StringRef(argv[2]) == "--help") {
    outs() << "usage: gmir review (NUMBER | TEST...) --base-llc FILE "
              "--head-llc FILE "
              "[--diff-only] [--output DIR] [--strict-ci]\n";
    return 0;
  }
  SmallString<256> TempPath;
  require(!sys::fs::createUniqueDirectory("gmir-native", TempPath),
          "temporary directory");
  o.tmp = TempPath.str().str();
  setWorkerScratch(o.tmp);
  std::atexit(cleanupWorkers);
  // The child of bindFunctionPath, see there.
  if (o.command == "check-functions") {
    require(argc == 4, "expected a rewrite and a direction");
    auto Reply = bindRewriteFunctions(o, readFile(argv[2]),
                                      StringRef(argv[3]) == "reverse");
    bool Defect = Reply.get("error");
    outs() << V(std::move(Reply)) << '\n';
    return Defect ? DriverDefect : 0;
  }
  if (o.command == "analyze")
    return analyzeTracking(o, ArrayRef(argv + 2, argc - 2));
  if (const char *Limit = std::getenv("GMIR_LEAN_SECONDS")) {
    unsigned Seconds;
    require(!StringRef(Limit).getAsInteger(10, Seconds) && Seconds > 0,
            "GMIR_LEAN_SECONDS must be a positive integer");
    o.LeanSeconds = std::min(Seconds, Options::DefaultLeanSeconds);
  }
  if (const char *Store = std::getenv("GMIR_LIBRARY_STORE")) {
    StringRef Value = Store;
    require(Value == "0" || Value == "1", "GMIR_LIBRARY_STORE must be 0 or 1");
    o.Store = Value == "1";
  }
  auto Rest = searchOptions(o, ArrayRef(argv, argc));
  argv = Rest.data();
  argc = Rest.size();
  ArrayRef<char *> Args(argv + 2, argc - 2);
  bool VerifyFiles =
      o.command == "verify" && llvm::none_of(Args, [](StringRef Arg) {
        return Arg == "--pr" || Arg == "--mir-checks";
      });
  if (o.command == "prove" || o.command == "check" || o.command == "eval" ||
      o.command == "export-lean" || VerifyFiles ||
      (o.command == "replay" && llvm::none_of(Args, [](StringRef Arg) {
         return Arg == "--evidence";
       }))) {
    CommandChecks State;
    Evidence Files;
    return runRewrite(State, o, Files, Args);
  }
  o.replay = o.command == "replay";
  require(o.command == "pass" || o.command == "diff" ||
              o.command == "offline" || o.command == "verify" ||
              o.command == "review" || o.command == "validate" || o.replay,
          "unsupported native command");
  Strings files;
  bool Equiv = false;
  std::vector<unsigned> Numbers;
  for (int i = 2; i < argc; i++) {
    StringRef arg = argv[i];
    auto next = [&]() {
      require(++i < argc, "missing argument");
      return std::string(argv[i]);
    };
    if (o.command == "validate" && arg.starts_with("-"))
      require(arg == "--output" || arg == "--strict-ci",
              "unexpected argument " + arg);
    if (arg == "--mir-checks" && o.command == "verify")
      o.command = "expectation";
    else if (arg == "--pr" && o.command == "verify") {
      do {
        unsigned Number;
        auto Text = next();
        require(!StringRef(Text).starts_with("0") &&
                    !StringRef(Text).getAsInteger(10, Number) && Number,
                "expected a positive LLVM PR number");
        if (!llvm::is_contained(Numbers, Number))
          Numbers.push_back(Number);
        require(Numbers.size() <= 256, "too many PRs");
      } while (i + 1 < argc && !StringRef(argv[i + 1]).starts_with("-"));
      o.PR = Numbers.front();
      o.command = "pr";
    } else if (arg == "--output" || arg == "--evidence")
      o.out = fs::absolute(next());
    else if (arg == "--strict" || arg == "--strict-ci")
      o.strict = true;
    else if (arg == "--diff-only")
      o.diffOnly = true;
    else if (arg == "--file-diff") {
      require(o.command == "pass" && !o.FileDiff, "--file-diff requires pass");
      o.FileDiff = true;
    } else if (arg == "--delta") {
      require(o.command == "diff" && !o.FileDiff, "--delta requires diff");
      o.FileDiff = true;
      o.Delta = fs::absolute(next());
    } else if (arg == "--interface") {
      require(o.command == "diff" && o.Interface.empty(),
              "--interface requires diff");
      o.Interface = fs::absolute(next());
      require(fs::is_regular_file(o.Interface), "missing interface file");
    } else if (arg == "--pass")
      o.pass = next();
    else if (arg == "--run")
      o.run = next();
    else if (arg == "--pr-tools") {
      require(o.PRTools.empty(), "duplicate --pr-tools");
      o.PRTools = fs::absolute(next());
      require(fs::is_regular_file(o.PRTools), "missing trusted tool manifest");
    } else if (arg == "--base-llc" || arg == "--head-llc") {
      auto &Binary = arg == "--base-llc" ? o.BaseLLC : o.HeadLLC;
      require(Binary.empty(), "duplicate compiler");
      Binary = fs::absolute(next());
      require(fs::is_regular_file(Binary), "missing trusted compiler");
    } else if (arg == "--llc") {
      require(o.command != "review", "review requires two compilers");
      auto given = next();
      std::error_code ec;
      require(fs::equivalent(given, o.bin / "mir-llc", ec) && !ec,
              "native --llc must be the local mir-llc");
    } else if (arg == "--capture")
      require(next() == "native", "unsupported capture");
    else if (arg == "--total")
      o.Total = true;
    else if (arg == "--equiv")
      Equiv = true;
    else if (arg == "--forward")
      o.forward = true;
    else if (arg == "--semantic-profile") {
      o.Profile = next();
      require(!o.replay &&
                  (o.Profile == "auto" || o.Profile == "gmir-v1" ||
                   o.Profile == "gmir-to-machine" || o.Profile == "machine"),
              "unsupported semantic profile");
    } else if (arg == "--kernel-only")
      continue;
    else if (arg.starts_with("-"))
      require(false, "unsupported argument " + arg);
    else
      files.push_back(arg.str());
  }
  require(o.command != "verify", "expected --mir-checks or --pr");
  require(!Equiv || ((o.PR || o.command == "expectation") && !o.forward &&
                     !o.diffOnly),
          "--equiv requires verify proof mode without --forward");
  bool Review = o.command == "review";
  require(o.BaseLLC.empty() == o.HeadLLC.empty() &&
              (o.replay || o.PR || Review == !o.BaseLLC.empty()),
          "review requires --base-llc and --head-llc");
  require(
      o.PRTools.empty() || ((o.PR || o.replay) && o.BaseLLC.empty()),
      "--pr-tools requires --pr or replay without --base-llc or --head-llc");
  require(o.BaseLLC.empty() || !o.forward, "review requires both directions");
  if (o.command == "expectation" || o.PR)
    o.forward = !Equiv && o.BaseLLC.empty();
  if (Review || o.command == "pass") {
    require(!files.empty() && files.size() <= 256, "expected 1 to 256 inputs");
    if (files.size() == 1 && !files.front().empty() &&
        llvm::all_of(files.front(), [](char C) { return isDigit(C); })) {
      require(files.front().front() != '0' &&
                  !StringRef(files.front()).getAsInteger(10, o.PR) && o.PR,
              "expected a positive PR number");
      files.clear();
    }
  }
  if ((o.PR && o.command != "pass") || Review)
    require(o.run.empty() && o.pass.empty() && !o.Total,
            "compiler comparisons use test RUN lines");
  if (o.command == "expectation")
    require(o.run.empty() && o.pass.empty(),
            "MIR expectations use the source RUN");
  require(!o.Total || !o.diffOnly, "--total requires proof mode");
  require(o.Interface.empty() ||
              (!o.Total && !o.diffOnly && !o.FileDiff && o.Profile == "auto"),
          "--interface permits no --total, --diff-only, --delta or "
          "--semantic-profile");
  o.sources = files;
  require(Review || (o.command == "pass" && !files.empty()) ||
              files.size() ==
                  (o.replay || o.PR                                   ? 0
                   : (o.command == "diff" || o.command == "validate") ? 2
                                                                      : 1),
          "one local pass input or two MIR files");
  if (o.replay)
    require(o.strict && !o.Total && !o.out.empty() && fs::is_directory(o.out),
            "strict evidence required");
  else {
    if (!o.PR)
      o.source = fs::absolute(files[0]);
    if (files.size() == 2)
      o.other = fs::absolute(files[1]);
    if (o.out.empty())
      o.out = o.tmp / "evidence";
    require(fs::create_directory(o.out), "new output directory required");
  }
  o.Evidence = o.out;
  Evidence Files;
  int Status = Session{o, Files}.run(std::move(Numbers));
  cleanupWorkers();
  return Status;
}
} // namespace

} // namespace mir
int main(int argc, char **argv) { return mir::mainImpl(argc, argv); }
