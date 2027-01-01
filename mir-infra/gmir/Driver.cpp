#include "Driver.h"
#include "Diagnostic.h"
#include "ProofRun.h"
#include "RewriteRun.h"
#include "Workers.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include <algorithm>
#include <csignal>
#include <cstdlib>
#include <cstring>
#include <utility>
namespace mir {
namespace {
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
              "of the library check,\n"
              "                       check proofs again across runs,\n"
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
  setScratchDirectory(o.tmp.native());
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
  // Only for tests. It can only stop the binding of this function, so it gives
  // no answer.
  if (const char *Name = std::getenv("GMIR_TEST_BIND_ERROR")) {
    require(o.command != "replay",
            "GMIR_TEST_BIND_ERROR is only for tests of new runs");
    errs() << "gmir: test switch GMIR_TEST_BIND_ERROR: an error in the binding "
              "of the function "
           << Name << '\n';
    o.TestBindError = Name;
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
  int Status = runBatch(o, std::move(Numbers));
  cleanupWorkers();
  return Status;
}
} // namespace

} // namespace mir
int main(int argc, char **argv) {
  // A process can inherit that SIGCHLD is ignored. Then the system reaps each
  // child itself, and its status and its number are lost.
  ::signal(SIGCHLD, SIG_DFL);
  // The program gmir gives its process number. No other process may use it.
  if (const char *Parent = std::getenv("GMIR_PARENT")) {
    int PID;
    if (!llvm::StringRef(Parent).getAsInteger(10, PID))
      mir::endWithParent(PID);
    ::unsetenv("GMIR_PARENT");
  }
  return mir::mainImpl(argc, argv);
}
