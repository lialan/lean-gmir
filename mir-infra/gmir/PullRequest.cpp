//===- PullRequest.cpp - LLVM CodeGen inputs from patched main ------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Diagnostic.h"
#include "Driver.h"
#include "InputKind.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Path.h"
#include <cstdlib>

namespace mir {
static std::string revision(StringRef ID) {
  require(ID.size() == 40 && llvm::all_of(ID, isHexDigit),
          "expected a Git object ID");
  return ID.str();
}

namespace {
struct Checkout {
  fs::path Repo, Temp;

  std::string git(Strings Args, fs::path Input = {}) const {
    auto Output = Temp / "git.stdout";
    auto Command = Args.front();
    Args.insert(Args.begin(), {"git", "--git-dir=" + Repo.string(), "-c",
                               "gc.auto=0", "-c", "apply.ignoreWhitespace=no"});
    require(!execute(Args, Output, Input, 900), "git " + Command + " failed");
    return readFile(Output.native());
  }

  V github(StringRef API, bool Paginate = false) const {
    auto Output = Temp / "gh.stdout";
    Strings Args{"gh", "api", "repos/llvm/llvm-project/" + API.str()};
    if (Paginate)
      Args.insert(Args.end(), {"--paginate", "--slurp"});
    require(!execute(Args, Output), "GitHub API request failed");
    auto Result = json::parse(readFile(Output.native()));
    require(bool(Result), "invalid GitHub response");
    return std::move(*Result);
  }

  O fetch(unsigned Number, StringRef PinnedMain) const {
    auto Pull = "pulls/" + std::to_string(Number);
    auto Main = PinnedMain.empty()
                    ? revision(str(obj(github("commits/main")), "sha"))
                    : PinnedMain.str();
    auto Meta = github(Pull);
    auto Head = revision(str(object(obj(Meta), "head"), "sha"));
    auto Base = revision(str(object(obj(Meta), "base"), "sha"));
    auto Compare = github("compare/" + Base + "..." + Head + "?per_page=1");
    auto Ancestor =
        revision(str(object(obj(Compare), "merge_base_commit"), "sha"));
    auto Files = github(Pull + "/files?per_page=100", /*Paginate=*/true);
    require(str(object(obj(github(Pull)), "head"), "sha") == Head,
            "PR head changed during retrieval");
    std::set<std::string> Paths;
    unsigned Count = 0;
    for (const auto &Page : arr(Files))
      for (const auto &File : arr(Page)) {
        ++Count;
        Paths.insert(str(obj(File), "filename"));
        if (str(obj(File), "status") == "renamed")
          Paths.insert(str(obj(File), "previous_filename"));
      }
    require(Count == num(obj(Meta), "changed_files"),
            "incomplete PR file list");
    if (!fs::exists(Repo / "HEAD"))
      require(!execute({"git", "init", "--quiet", "--bare", Repo.string()}, {}),
              "cannot initialize LLVM object cache");
    Strings Args{"fetch",     "--quiet",
                 "--no-tags", "--no-write-fetch-head",
                 "--depth=1", "https://github.com/llvm/llvm-project.git"};
    for (const auto &ID : std::set<std::string>{Main, Head, Ancestor})
      Args.push_back(ID + ":refs/native/" + ID);
    git(Args);
    return O{{"main", Main},
             {"head", Head},
             {"mergeBase", Ancestor},
             {"paths", A(Paths)}};
  }

  std::string patch(const O &Pins, fs::path Patch) const {
    auto Main = revision(str(Pins, "main"));
    auto Head = revision(str(Pins, "head"));
    auto Ancestor = revision(str(Pins, "mergeBase"));
    auto Names =
        git({"diff", "--no-renames", "--name-only", "-z", Ancestor, Head});
    std::set<std::string> Paths;
    StringRef Rest = Names;
    while (!Rest.empty()) {
      auto [Name, Tail] = Rest.split('\0');
      require(!Name.empty() && Name.size() < Rest.size(), "malformed Git path");
      Paths.insert(Name.str());
      Rest = Tail;
    }
    require(!Paths.empty() && A(Paths) == array(Pins, "paths"),
            "empty or incomplete PR diff");
    save(Patch,
         git({"diff", "--no-color", "-U3", "--no-ext-diff", "--no-textconv",
              "--no-renames", "--binary", "--full-index", "--src-prefix=a/",
              "--dst-prefix=b/", Ancestor, Head}));
    // The caller's working tree and index are never part of the comparison.
    auto *Index = std::getenv("GIT_INDEX_FILE");
    std::string Original = Index ? Index : "";
    require(!setenv("GIT_INDEX_FILE", (Temp / "index").c_str(), 1),
            "private Git index");
    git({"read-tree", Main});
    {
      Diagnostic Check("patch", "PATCH_CONFLICT", Patch.native());
      Check.Fields["main"] = Main;
      Check.Fields["head"] = Head;
      git({"apply", "--cached", "--whitespace=nowarn", "--check"}, Patch);
    }
    git({"apply", "--cached", "--whitespace=nowarn"}, Patch);
    auto Tree = git({"write-tree"});
    if (Index)
      setenv("GIT_INDEX_FILE", Original.c_str(), 1);
    else
      unsetenv("GIT_INDEX_FILE");
    return revision(StringRef(Tree).trim());
  }
};
} // namespace

// The Git object and target determine the build directory. Never accept a
// compiler path, command line or build script from a replay manifest.
static Strings isolated(const fs::path &Binary) {
  return {"bwrap",         "--unshare-all", "--die-with-parent",
          "--new-session", "--clearenv",    "--ro-bind",
          "/usr/lib",      "/usr/lib",      "--ro-bind",
          "/usr/lib64",    "/usr/lib64",    "--symlink",
          "usr/lib",       "/lib",          "--symlink",
          "usr/lib64",     "/lib64",        "--proc",
          "/proc",         "--dev",         "/dev",
          "--tmpfs",       "/tmp",          "--ro-bind",
          Binary.string(), "/llc",          "--",
          "/llc"};
}

namespace {
// Only an explicit caller-supplied manifest may name local executables.
// Bind replay to the revision, backend and binary content, never a saved path.
struct TrustedTools {
  O Manifest;
  const O *Recorded = nullptr;
  std::map<std::string, fs::path> Used;

  fs::path lookup(const Options &Opt, StringRef ID, StringRef Target,
                  O &Compilers) {
    auto Key = (ID + "/" + Target).str();
    if (auto It = Used.find(Key); It != Used.end())
      return It->second;
    const auto &Entry = object(object(Manifest, ID), Target);
    fs::path Binary = str(Entry, "path");
    require(Binary.is_absolute() && fs::is_regular_file(Binary) &&
                fs::file_size(Binary) &&
                sys::fs::can_execute(Binary.string()) &&
                (!Entry.get("rules") || Entry.getObject("rules")),
            "invalid trusted tool entry");
    auto Digest = sha(readFile(Binary.native()));
    require(str(Entry, "sha256") == Digest, "trusted tool hash mismatch");
    require(!Recorded || Recorded->getString(Key) == Digest,
            "PR compiler digest mismatch");
    auto Version = Opt.tmp / "version";
    require(!execute({Binary.string(), "--version"}, Version, {}, 15),
            "cannot query trusted compiler version");
    auto Text = readFile(Version.native());
    StringRef Output(Text);
    auto Token = Output.split("LLVM version ").second.take_until(llvm::isSpace);
    require(Output.count("LLVM version ") == 1 &&
                Token.ends_with("-gmir-" + ID.str()),
            "trusted compiler revision mismatch");
    Compilers[Key] = Digest;
    Used.emplace(Key, Binary);
    return Binary;
  }
};
} // namespace

static fs::path compiler(const Options &Opt, const fs::path &Repo, StringRef ID,
                         StringRef Target, O &Compilers) {
  auto Dir = Repo.parent_path() / "native-tools" / ID.str() / Target.str();
  auto Binary = Dir / "llc";
  auto Key = (ID + "/" + Target).str();
  if (Compilers.get(Key))
    return Binary;
  if (!fs::exists(Binary)) {
    require(!Opt.replay, "missing pinned PR compiler");
    auto Log = Opt.tmp / "build.log";
    int Status = execute({"sh", (Opt.root / "mir-infra/build-pr.sh").string(),
                          Repo.string(), ID.str(), Target.str(), Dir.string()},
                         Log, {}, 14400);
    if (Status)
      errs() << readFile(Log.native());
    require(!Status, "isolated LLVM build failed");
  }
  require(fs::is_regular_file(Binary) && !fs::is_symlink(Binary),
          "invalid PR compiler");
  auto Args = isolated(Binary);
  Args.push_back("--version");
  auto Version = Opt.tmp / "version";
  require(
      !execute(Args, Version) &&
          StringRef(readFile(Version.native())).contains("-gmir-" + ID.str()),
      "PR compiler revision mismatch");
  Compilers[Key] = sha(readFile(Binary.native()));
  return Binary;
}

static unsigned compareCompilers(const Options &Opt, const fs::path &Repo,
                                 const O &Pins, StringRef Tree, O Test,
                                 StringRef Data, bool MIR, TrustedTools &Tools,
                                 O &Compilers, A &Inputs, A &Skipped,
                                 std::vector<Options> &Jobs) {
  auto Run = str(Test, "run");
  auto Skip = [&](StringRef Reason) {
    Test["reason"] = Reason.str();
    Skipped.push_back(std::move(Test));
    return 1u;
  };
  bool Review = !Opt.BaseLLC.empty();
  // Model only a single literal global substitution on stdin. Never run
  // the preprocessor, interpret regular expressions or evaluate shell text.
  std::string Expanded;
  StringRef Command = Run;
  if (Command.starts_with("sed ")) {
    auto [Prefix, Pipeline] = Command.split('|');
    Prefix = Prefix.trim();
    if (!Prefix.consume_front("sed 's/") || !Prefix.consume_back("/g' %s"))
      return Skip("unsupported literal substitution");
    auto [From, To] = Prefix.split('/');
    auto Literal = [](StringRef S) {
      return !S.empty() && S.size() <= 32 &&
             llvm::all_of(S, [](char C) { return isAlnum(C) || C == '_'; });
    };
    if (!Literal(From) || !Literal(To) ||
        Pipeline.split('|').first.contains("%s"))
      return Skip("unsupported literal substitution");
    Command = Pipeline.trim();
    while (!Data.empty()) {
      auto [Head, Rest] = Data.split(From);
      Expanded.append(Head);
      if (Head.size() != Data.size())
        Expanded.append(To);
      Data = Rest;
    }
    Data = Expanded;
    Test["inputSHA256"] = sha(Data);
  } else if (Command.split('|').first.count("%s") != 1)
    return Skip("expected a single llc input");
  Strings Flags;
  auto Error = parseCompilerArguments(Command, {}, MIR, Flags);
  if (!Error.empty())
    return Skip(Error);
  bool Enabled = false;
  std::string Target, Explicit;
  Strings Common, Stops;
  for (StringRef Flag : Flags) {
    auto [Key, Value] = Flag.split('=');
    if (Key == "-global-isel")
      Enabled = Value.empty() || Value == "1" || Value == "true";
    if (Key == "-mtriple")
      Target = compilerBackend(Value.split('-').first).str();
    if (Key == "-run-pass" || Key == "-passes") {
      Stops.push_back(Flag.str());
    } else if (Key == "-stop-before" || Key == "-stop-after") {
      if (MIR || !Explicit.empty())
        return Skip("ambiguous LLVM stops");
      Explicit = Flag.str();
    } else {
      Common.push_back(Flag.str());
    }
  }
  if (!Review && Target.empty())
    return Skip("expected a supported explicit compiler target");
  if (MIR) {
    if (Stops.size() != 1)
      return Skip("expected a portable MIR pass pipeline");
    Common.insert(Common.end(), {"-x", "mir"});
  } else {
    // A caller-supplied compiler can infer the triple from the input.
    // The independent check uses the target in its actual output.
    bool Translator = Review && Explicit == "-stop-after=ir-translator" &&
                      llvm::none_of(Flags, [](StringRef Flag) {
                        return Flag.starts_with("-mtriple=");
                      });
    if (!Enabled || (Target.empty() && !Translator))
      return Skip("expected GlobalISel and a supported explicit target triple");
    bool AMD = Target == "AMDGPU";
    Stops = {"-stop-before=legalizer", "-stop-after=legalizer",
             AMD ? "-stop-before=amdgpu-reg-bank-select"
                 : "-stop-before=reg-bank-select"};
    if (AMD)
      Stops.insert(Stops.end(), {"-stop-after=amdgpu-reg-bank-select",
                                 "-stop-after=amdgpu-reg-bank-legalize"});
    if (!Explicit.empty()) {
      if (!llvm::is_contained(Stops, Explicit) &&
          Explicit != "-stop-after=ir-translator")
        return Skip("unsupported explicit LLVM stop");
      Stops = {Explicit};
    } else if (Review) {
      Stops = {Stops.front(), Stops[2]};
    }
  }

  auto GetCompiler = [&](StringRef ID) {
    if (!Opt.PRTools.empty())
      return Tools.lookup(Opt, ID, Target, Compilers);
    return compiler(Opt, Repo, ID, Target, Compilers);
  };
  auto Main = Review ? Opt.BaseLLC : GetCompiler(str(Pins, "main"));
  auto Patched = Review ? Opt.HeadLLC : GetCompiler(Tree);
  auto Dir = Opt.tmp / ("ir-" + std::to_string(Inputs.size() + Skipped.size()));
  require(fs::create_directory(Dir), "IR comparison workspace");
  auto Input = Dir / (MIR ? "input.mir" : "input.ll");
  save(Input, Data);
  Test["target"] = Target;
  Test["scope"] = Review || MIR
                      ? "all emitted MachineFunctions in both compiler outputs"
                      : "all emitted MachineFunctions in changed IR file";
  auto Compile = [&](const fs::path &Binary, StringRef Stop, fs::path Output) {
    auto Args = Review || !Opt.PRTools.empty() ? Strings{Binary.string()}
                                               : isolated(Binary);
    Args.insert(Args.end(), Common.begin(), Common.end());
    // LLVM can accept a stop even when the pass was never scheduled.
    // Bank selection and bank legalization have identical stage properties.
    bool Trace = Stop.starts_with("-stop-after=");
    auto Pass = Stop.split('=').second;
    if (Trace)
      Args.push_back(("-print-after=" + Pass).str());
    Args.insert(Args.end(), {Stop.str(), "-o", "-", "-"});
    std::string Error;
    int Status = runCommand(Args, Output, Input, 180, Dir / "stderr", Error);
    if (isExpired(Status, Error))
      Error = stepLimit(sys::path::filename(Args.front()), 180);
    O Result{{"stop", Stop.str()},
             {"exit", Status},
             {"sha256", sha(readFile(Output.native()))}};
    auto Log = readFile((Dir / "stderr").native());
    if (!Status && Trace) {
      A Completed;
      auto Marker = (" (" + Pass + ") ***:").str();
      StringRef Lines = Log;
      while (!Lines.empty()) {
        auto [Header, Tail] = Lines.split('\n');
        Lines = Tail;
        if (!Header.starts_with("# *** IR Dump After ") ||
            !Header.ends_with(Marker))
          continue;
        auto Name = Tail.split('\n').first;
        require(Name.consume_front("# Machine code for function ") &&
                    Name.contains(':'),
                "invalid compiler pass trace");
        Completed.push_back(Name.split(':').first.str());
      }
      Result["completed"] = std::move(Completed);
    }
    if (Status) {
      auto Message = StringRef(Log).split('\n').first;
      Result["error"] = Message.empty() ? Error : Message.str();
      errs() << Stop << ": " << Message << "\n";
    }
    return Result;
  };

  unsigned Missing = 0;
  for (const auto &Stop : Stops) {
    auto Stem = MIR ? "pipeline" : Stop;
    auto Old = Dir / (Stem + ".main.mir");
    auto New = Dir / (Stem + ".patched.mir");
    auto Before = Compile(Main, Stop, Old);
    const auto After = Compile(Patched, Stop, New);
    auto Compare = [&](StringRef Comparison, const O &Source,
                       const fs::path &LeftFile, const O &Result,
                       const fs::path &RightFile) {
      O Row = Test;
      Row["comparison"] = Comparison;
      Row["old"] = O(Source);
      Row["new"] = O(Result);
      bool Validate = Review && !Opt.diffOnly &&
                      Stop == "-stop-after=ir-translator" &&
                      Result.getInteger("exit") == 0;
      if (Source.getInteger("exit") != 0 || Result.getInteger("exit") != 0) {
        if (Review)
          Row["status"] = "COMPILATION_FAILURE";
        Row["reason"] = "missing compiler endpoint";
      } else {
        for (auto *Side : {&Source, &Result})
          if (auto *Names = Side->getArray("completed");
              Names && Names->empty())
            Row["reason"] = "pass did not execute";
      }
      bool MissingPair = Row.get("reason");
      if (MissingPair) {
        Skipped.push_back(O(Row));
        ++Missing;
        if (!Validate)
          return;
      }
      auto Job = Opt;
      Job.source = LeftFile;
      Job.other = RightFile;
      Job.command = MissingPair ? "validate" : "diff";
      if (Validate)
        Job.TranslationSource = Input;
      Job.forward = !Review && Opt.forward;
      Job.run = Run;
      Job.Stop = Stop;
      Job.SourceStop = str(Source, "stop");
      if (const auto *Names = Source.getArray("completed"))
        Job.Completed[0] = *Names;
      if (const auto *Names = Result.getArray("completed"))
        Job.Completed[1] = *Names;
      Job.Comparison = Comparison.str();
      Jobs.push_back(std::move(Job));
      Inputs.push_back(std::move(Row));
      require(Jobs.size() <= 256, "too many PR inputs");
    };
    if (Review) {
      Compare("patched.after_refines_base.after", Before, Old, After, New);
      continue;
    }
    Compare("patched_refines_main", Before, Old, After, New);
    // When main has no output, check the actual patched lowering against
    // the test input. Keep the missing compiler endpoint in the report.
    if (MIR && Opt.PRTools.empty() && Before.getInteger("exit") == 0)
      continue;
    if (MIR) {
      // Compare each successful dump with the actual test input. A failed
      // sibling is already counted once in the cross-compiler comparison.
      O Original{{"stop", "@input"}, {"sha256", sha(Data)}, {"exit", 0}};
      Test["scope"] = "all MachineFunctions in MIR input and compiler output";
      if (Before.getInteger("exit") == 0)
        Compare("main_refines_input", Original, Input, Before, Old);
      if (After.getInteger("exit") == 0)
        Compare("patched_refines_input", Original, Input, After, New);
      continue;
    }
    // Keep a failed main compilation visible even when the patched pass
    // admits an independent check against its own input.
    if (After.getInteger("exit") == 0 &&
        (Stop == "-stop-after=amdgpu-reg-bank-legalize" ||
         (Stop == "-stop-after=legalizer" && Before.getInteger("exit") != 0))) {
      auto Reference = Dir / (Stop + ".before.mir");
      auto Entry = Compile(
          Patched, "-stop-before=" + StringRef(Stop).split('=').second.str(),
          Reference);
      Compare("patched.after_refines_patched.before", Entry, Reference, After,
              New);
    }
  }
  return Missing;
}

// Compiler paths always come from the caller. The package supplies only
// content identities, never an executable or a command to run on replay.
static O reviewCompilers(const Options &Opt) {
  auto Base = sha(readFile(Opt.BaseLLC.native()));
  auto Head =
      Opt.BaseLLC == Opt.HeadLLC ? Base : sha(readFile(Opt.HeadLLC.native()));
  return O{{"base", Base}, {"head", Head}};
}

// Reconstruct the entire ordered job list before checking any child claim.
V prepareComparison(const Options &Opt, const O *Saved,
                    std::vector<Options> &Jobs, StringRef Main) {
  const char *Cache = std::getenv("GMIR_CACHE");
  Checkout Source{(Cache ? fs::absolute(Cache) : Opt.root / ".build") /
                      "native-llvm.git",
                  Opt.tmp};
  unsigned Number = Saved ? num(*Saved, "pr") : Opt.PR;
  bool Review = !Opt.BaseLLC.empty();
  bool Pass = Saved ? str(*Saved, "format") == "NativePassRequest/v1"
                    : Opt.command == "pass";
  require(Number || Review, "expected a positive LLVM PR number");
  TrustedTools Tools;
  if (Saved)
    require(Saved->getBoolean("trustedLocal").value_or(false) ==
                !Opt.PRTools.empty(),
            "supply --pr-tools only for a trusted PR replay");
  if (!Opt.PRTools.empty()) {
    auto Manifest = json::parse(readFile(Opt.PRTools.native()));
    require(bool(Manifest), "invalid trusted tool manifest");
    Tools.Manifest = obj(*Manifest);
    if (Saved)
      Tools.Recorded = &object(*Saved, "compilers");
  }
  O Pins, Compilers;
  auto Patch = Opt.tmp / "patch.diff";
  std::string Tree;
  if (Number) {
    Pins = Saved ? object(*Saved, "pins") : Source.fetch(Number, Main);
    require(Main.empty() || Main == str(Pins, "main"),
            "PR main revision mismatch");
    Tree = Source.patch(Pins, Patch);
    require(Pins.size() == 4, "unexpected PR metadata");
  }
  if (Review) {
    Compilers = reviewCompilers(Opt);
    require(!Saved || object(*Saved, "compilers") == Compilers,
            "review compiler digest mismatch");
  }
  auto Base = Opt;
  Base.PR = Number;
  if (Saved) {
    Base.diffOnly = flag(*Saved, "diffOnly");
    Base.forward = Pass || str(*Saved, "format") == "NativePRRequest/v1";
    require(Review || Base.forward || !Base.diffOnly,
            "equivalence requires proof mode");
    Base.Profile = str(*Saved, "semanticProfile");
    Base.LeanSeconds = num(*Saved, "leanSeconds");
    require(Base.LeanSeconds, "invalid PR proof budget");
  }
  if (Pass) {
    Base.command = "pass";
    if (Saved) {
      Base.pass = str(*Saved, "pass");
      Base.run = str(*Saved, "run");
      Base.Total = flag(*Saved, "total");
      Base.FileDiff = flag(*Saved, "fileDiff");
    }
    require(!Base.Total || !Base.diffOnly, "--total requires proof mode");
  }
  // Older requests only compared MIR expectations. Preserve their exact
  // ordered inputs when checking previously generated evidence.
  bool CompareMIR = !Pass && !Review && Opt.PRTools.empty() &&
                    (!Saved || Saved->getBoolean("compareMIR").value_or(false));
  A Inputs, Skipped, Tests;
  unsigned Missing = 0;
  auto AddTest = [&](O Test, StringRef Data) {
    bool MIR = readInputKind(Data).ReadAsMIR;
    unsigned RunCount = 1;
    auto Runs = Pass && !Base.run.empty()
                    ? Strings{Base.run}
                    : commands(Data, &RunCount, CompareMIR && !MIR);
    if (Pass && !MIR && !RunCount)
      Runs.push_back("llc -global-isel %s");
    if (Runs.empty() || Runs.size() < RunCount) {
      O Gap = Test;
      Gap["reason"] = Runs.empty() ? "unsupported or missing llc pipeline"
                                   : "unhandled RUN directives";
      Skipped.push_back(std::move(Gap));
      ++Missing;
    }
    for (const auto &Run : Runs) {
      Test["run"] = Run;
      if (Pass) {
        auto Job = Base;
        Job.run = Run;
        auto Error = preparePassRun(Job, MIR, Data);
        if (!Error.empty()) {
          O Gap = Test;
          Gap["reason"] = std::move(Error);
          Skipped.push_back(std::move(Gap));
          ++Missing;
          continue;
        }
        Job.source = Opt.tmp / ("test-" + std::to_string(Jobs.size()) +
                                (MIR ? ".mir" : ".ll"));
        save(Job.source, Data);
        O Input = Test;
        Input["scope"] = "local compiler before and after the requested pass";
        Inputs.push_back(std::move(Input));
        Jobs.push_back(std::move(Job));
        require(Jobs.size() <= 256, "too many PR inputs");
        continue;
      }
      if (Review || !MIR || CompareMIR || !Opt.PRTools.empty()) {
        Missing +=
            compareCompilers(Base, Source.Repo, Pins, Tree, Test, Data, MIR,
                             Tools, Compilers, Inputs, Skipped, Jobs);
        // The compiler comparison supplements the FileCheck obligation.
        if (Review || !MIR)
          continue;
      }
      Strings Args, Prefixes;
      auto Error = parseExpectation(Run, Args, Prefixes);
      if (!Error.empty()) {
        O Gap = Test;
        Gap["reason"] = Error.str();
        Skipped.push_back(std::move(Gap));
        ++Missing;
        continue;
      }
      auto Job = Base;
      Job.source = Opt.tmp / ("test-" + std::to_string(Jobs.size()) + ".mir");
      save(Job.source, Data);
      Job.command = "expectation";
      Job.run = Run;
      Test["scope"] = "all functions in changed MIR file";
      Inputs.push_back(O(Test));
      Jobs.push_back(std::move(Job));
      require(Jobs.size() <= 256, "too many PR inputs");
    }
  };
  if (!Number) {
    unsigned Count = Saved ? array(*Saved, "tests").size() : Opt.sources.size();
    require(Count && Count <= 256, "invalid review test count");
    for (unsigned I = 0; I < Count; ++I) {
      auto Name =
          Saved ? str(obj(array(*Saved, "tests")[I]), "path") : Opt.sources[I];
      // The stored name follows the content, so a replay knows it only after
      // it reads the file that the evidence names.
      auto Stem = "test-" + std::to_string(I);
      std::string File;
      if (Saved) {
        File = str(obj(array(*Saved, "tests")[I]), "file");
        require(File == Stem + ".mir" || File == Stem + ".ll",
                "invalid review test name");
      }
      auto Data = readFile(Saved ? (Opt.out / File).native() : Name);
      File = Stem + (readInputKind(Data).ReadAsMIR ? ".mir" : ".ll");
      O Test{{"path", Name}, {"file", File}, {"sha256", sha(Data)}};
      if (Saved)
        require(Test == obj(array(*Saved, "tests")[I]),
                "review test digest mismatch");
      else
        save(Opt.out / File, Data);
      Tests.push_back(O(Test));
      AddTest(std::move(Test), Data);
    }
  } else {
    // Like local file inputs, pass reads the submitted test verbatim. The
    // patch check above still applies to the complete PR against pinned main.
    auto TestTree = Pass ? str(Pins, "head") : Tree;
    auto TestBase = str(Pins, Pass ? "mergeBase" : "main");
    for (const auto &Entry : array(Pins, "paths")) {
      auto Path = Entry.getAsString().value_or("");
      if (!Path.starts_with("llvm/test/CodeGen/") ||
          (!Path.ends_with(".mir") && !Path.ends_with(".ll"))) {
        Skipped.push_back(
            O{{"path", Path.str()}, {"reason", "outside CodeGen tests"}});
        continue;
      }
      auto Item = Source.git(
          {"ls-tree", "-z", TestTree, "--", ":(literal)" + Path.str()});
      if (Item.empty()) {
        Skipped.push_back(O{{"path", Path.str()}, {"reason", "deleted test"}});
        ++Missing;
        continue;
      }
      require(StringRef(Item).starts_with("100644 blob ") ||
                  StringRef(Item).starts_with("100755 blob "),
              "expected a regular test file");
      auto Data = Source.git({"cat-file", "blob", TestTree + ":" + Path.str()});
      auto Diff = Source.git({"diff", "--no-ext-diff", "--no-textconv",
                              "--no-renames", "-U0", TestBase, TestTree, "--",
                              ":(literal)" + Path.str()});
      A Hunks;
      StringRef Lines = Diff;
      while (!Lines.empty()) {
        auto [Line, Rest] = Lines.split('\n');
        if (Line.starts_with("@@ "))
          Hunks.push_back(Line.split(" @@").first.str());
        Lines = Rest;
      }
      O Test{{"path", Path.str()},
             {"sha256", sha(Data)},
             {"hunks", std::move(Hunks)}};
      AddTest(std::move(Test), Data);
    }
  }
  O Result{{"format", Review ? "NativeReviewRequest/v1" : "NativePRRequest/v1"},
           {"pr", Number},
           {"diffOnly", Base.diffOnly},
           {"semanticProfile", Base.Profile},
           {"leanSeconds", Base.LeanSeconds},
           {"compilers", std::move(Compilers)},
           {"inputs", std::move(Inputs)},
           {"skipped", std::move(Skipped)},
           {"unsupportedTests", Missing}};
  if (Pass) {
    Result["format"] = "NativePassRequest/v1";
    Result["testRevision"] = str(Pins, "head");
    Result["pass"] = Base.pass;
    Result["run"] = Base.run;
    Result["total"] = Base.Total;
    Result["fileDiff"] = Base.FileDiff;
  } else if (!Review && !Base.forward) {
    Result["format"] = "NativePRRequest/v2";
    Result["equivalence"] = true;
  }
  if (!Pass && !Review &&
      (!Saved || Saved->getBoolean("scopedVerdicts").value_or(false)))
    Result["scopedVerdicts"] = true;
  if (CompareMIR)
    Result["compareMIR"] = true;
  if (!Opt.PRTools.empty()) {
    Result["trustedLocal"] = true;
    for (const auto &[Key, Path] : Tools.Used)
      require(str(object(Result, "compilers"), Key) ==
                  sha(readFile(Path.native())),
              "trusted compiler changed during compilation");
  }
  if (Number) {
    Result["pins"] = std::move(Pins);
    Result["patchedTree"] = Tree;
    Result["patchSHA256"] = sha(readFile(Patch.native()));
  } else {
    Result["tests"] = std::move(Tests);
  }
  if (Review) {
    require(reviewCompilers(Opt) == object(Result, "compilers"),
            "review compiler changed during compilation");
    unsigned Failures =
        llvm::count_if(array(Result, "skipped"), [](const V &Row) {
          return obj(Row).getString("status") == "COMPILATION_FAILURE";
        });
    Result["compilationFailures"] = Failures;
    Result["unsupportedTests"] = Missing - Failures;
  }
  return Result;
}
} // namespace mir
