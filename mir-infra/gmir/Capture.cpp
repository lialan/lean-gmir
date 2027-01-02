#include "Diagnostic.h"
#include "Driver.h"
#include "InputKind.h"
#include "LLVMPin.h"
#include "TextMIR.h"
#include "Workers.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Program.h"
#include <fstream>
#include <tuple>
namespace mir {
void save(fs::path p, StringRef text) {
  require(!fs::exists(p), "refuse overwrite");
  std::ofstream out(p, std::ios::binary);
  out.write(text.data(), text.size());
  out.close();
  require(out.good(), "write error");
}
int runCommand(const Strings &Args, fs::path Output, fs::path Input,
               unsigned Timeout, fs::path Log, std::string &Error,
               const Strings *Environment) {
  // LLVM can redirect without O_TRUNC on Unix. A shorter compiler trace
  // must not inherit completed functions from the previous invocation.
  for (const auto *Path : {&Output, &Log}) {
    if (Path->empty())
      continue;
    std::ofstream Clean(*Path, std::ios::binary | std::ios::trunc);
    require(Clean.good(), "cannot truncate subprocess output");
  }
  auto Program = sys::findProgramByName(Args.front());
  require(bool(Program), "executable not found: " + Args.front());
  SmallVector<StringRef> Argv;
  for (auto &Arg : Args)
    Argv.push_back(Arg);
  std::optional<StringRef> IO[3] = {Input.native(), Output.native(),
                                    std::nullopt};
  if (!Log.empty())
    IO[2] = Log.native();
  std::optional<ArrayRef<StringRef>> Env;
  SmallVector<StringRef> Variables;
  if (Environment) {
    Variables.assign(Environment->begin(), Environment->end());
    Env = Variables;
  }
  return runGroup(
      [&](std::string &Text) {
        return sys::ExecuteAndWait(*Program, Argv, Env, IO, Timeout, 0, &Text);
      },
      Error);
}
int execute(Strings Args, fs::path Output, fs::path Input, unsigned Timeout) {
  std::string Error;
  int Status = runCommand(Args, Output, Input, Timeout, {}, Error);
  // The script is the step, and not its shell.
  StringRef Tool = Args.front() == "sh" ? Args[1] : Args.front();
  require(Status >= 0, describeCrash(Tool, Status, Error, Timeout));
  return Status;
}

// LLVM reports the end of a time limit with this text.
bool isExpired(int Status, StringRef Error) {
  return Status == -2 && Error == "Child timed out";
}
std::string stepLimit(StringRef Step, unsigned Seconds) {
  return ("time limit of " + Twine(Seconds) + " seconds for " + Step +
          ": no option changes it")
      .str();
}

// Name the tool that stopped. The text about a core file depends on the
// settings of the machine, and replay compares recorded reasons.
std::string describeCrash(StringRef Tool, int Status, StringRef Error,
                          unsigned Seconds) {
  auto Name = sys::path::filename(Tool);
  if (isExpired(Status, Error))
    return stepLimit(Name, Seconds);
  Error = Error.split(" (core dumped)").first;
  // LLVM returns -1 if the program did not start, and -2 after a signal or
  // a timeout.
  if (Status == -1)
    return ("subprocess failed: " + Name + ": " + Error).str();
  return ("subprocess failed: " + Name + " stopped (" + Error + ")").str();
}

// Find the commands that lit runs, as _parseKeywords in
// llvm/utils/lit/lit/TestRunner.py does. lit does not look for a comment: the
// first keyword in a line starts a directive, and the text before it has no
// meaning. So each line that lit runs is here, also one that is no llc command.
// Keep incomplete commands visible during discovery so that the driver can
// diagnose a malformed RUN independently of its siblings.
static Strings runLines(StringRef Text, bool Strict) {
  constexpr StringLiteral Space = " \t\r\v\f";
  constexpr StringLiteral Keywords[] = {
      "RUN:",           "XFAIL:", "REQUIRES:", "UNSUPPORTED:",
      "ALLOW_RETRIES:", "END.",   "DEFINE:",   "REDEFINE:"};
  Strings Result;
  // The last command ends in a backslash, and no directive is after it.
  bool Open = false;
  while (!Text.empty()) {
    StringRef Line, Keyword;
    std::tie(Line, Text) = Text.split('\n');
    size_t Begin = StringRef::npos;
    for (StringRef Candidate : Keywords)
      if (size_t At = Line.find(Candidate); At < Begin) {
        Begin = At;
        Keyword = Candidate;
      }
    if (Keyword.empty())
      continue;
    Line = Line.drop_front(Begin + Keyword.size()).rtrim(Space);
    if (Keyword == "END." && Line.empty())
      break;
    // lit keeps these definitions and the commands in one list.
    if (Keyword.ends_with("DEFINE:"))
      Open = false;
    if (Keyword != "RUN:")
      continue;
    if (Open) {
      Result.back().pop_back();
      Result.back() += Line;
    } else {
      Result.push_back(Line.str());
    }
    Open = StringRef(Result.back()).ends_with("\\");
  }
  for (auto &Command : Result) {
    Command = StringRef(Command).trim(Space).str();
    require(!Strict || !StringRef(Command).ends_with("\\"),
            "missing or incomplete llc RUN: use --run");
  }
  return Result;
}

Strings commands(StringRef Text, unsigned *RunCount, bool AllowSed) {
  auto Lines = runLines(Text, !RunCount);
  if (RunCount)
    *RunCount = Lines.size();
  llvm::erase_if(Lines, [AllowSed](StringRef Run) {
    if (AllowSed && Run.starts_with("sed "))
      return false;
    return !Run.starts_with("llc ") && !Run.starts_with("llc\t");
  });
  require(RunCount || !Lines.empty(),
          "missing or incomplete llc RUN: use --run");
  return Lines;
}

// Unlike response file tokenization, a missing quote or escape is an error.
// Split only the requested side of the pipe. Never expand shell expressions.
static StringRef tokenizeRun(StringRef Text, bool Compiler, Strings &Args) {
  char Quote = 0;
  std::string Word;
  bool Started = false;
  auto Flush = [&] {
    if (Started)
      Args.push_back(std::move(Word));
    Word.clear();
    Started = false;
  };
  while (!Text.empty()) {
    char C = Text.front();
    Text = Text.drop_front();
    if (!Quote && StringRef(" \t\r\n").contains(C)) {
      Flush();
      continue;
    }
    if (!Quote && Compiler && C == '<' && Text.ltrim(" \t").starts_with("%s")) {
      Flush();
      Args.emplace_back("<");
      continue;
    }
    Started = true;
    if (Quote && C == Quote) {
      Quote = 0;
    } else if (!Quote && (C == '\'' || C == '"')) {
      Quote = C;
    } else if (C == '\\' && Quote != '\'') {
      if (Text.empty())
        return "No escaped character";
      if (Quote && Text.front() != '"' && Text.front() != '\\')
        Word += C;
      Word += Text.front();
      Text = Text.drop_front();
    } else {
      Word += C;
    }
  }
  if (Quote)
    return "No closing quotation";
  Flush();
  return {};
}

static bool candidateRun(StringRef Line, StringRef Mode) {
  StringRef Left = Line.split('|').first;
  Strings Args;
  if (!tokenizeRun(Left, true, Args).empty()) {
    // Preserve a candidate with unmatched quotes for a later diagnostic.
    std::string Unquoted = Left.str();
    llvm::erase_if(Unquoted, [](char C) { return C == '\'' || C == '"'; });
    SmallVector<StringRef> Words;
    SplitString(Unquoted, Words, " \t\r\n");
    Args.assign(Words.begin(), Words.end());
  }
  return llvm::any_of(Args, [&](StringRef Arg) {
    if (!Arg.consume_front("-"))
      return false;
    Arg.consume_front("-");
    if (Mode == "ir")
      return Arg == "global-isel" || Arg == "global-isel=1" ||
             Arg == "global-isel=true";
    auto Key = Arg.split('=').first;
    return Key == "run-pass" || (Mode == "expectation" && Key == "passes");
  });
}

O parseRunText(StringRef Mode, StringRef Text) {
  if (Mode == "llc" || Mode == "filecheck") {
    auto [Left, Right] = Text.split('|');
    bool Compiler = Mode == "llc";
    Strings Args;
    if (auto Error = tokenizeRun(Compiler ? Left : Right, Compiler, Args);
        !Error.empty())
      return O{{"error", Error}};
    bool Negative =
        Compiler && Args.size() >= 2 && Args.front() == "not" &&
        (Args[1] == "llc" ||
         (Args[1] == "--crash" && Args.size() >= 3 && Args[2] == "llc"));
    return O{{"tokens", A(Args)}, {"negative", Negative}};
  }
  if (Mode == "kind") {
    static constexpr const char *Names[] = {"mir", "ir", "empty", "neither"};
    auto Kind = readInputKind(Text);
    return O{{"kind", Names[Kind.Value]}, {"readAsMIR", Kind.ReadAsMIR}};
  }
  if (Mode != "all" && Mode != "ir" && Mode != "replay" &&
      Mode != "expectation")
    return O{{"error", "invalid discovery mode"}};
  auto Lines = runLines(Text, false);
  if (Mode != "all")
    llvm::erase_if(Lines,
                   [&](StringRef Line) { return !candidateRun(Line, Mode); });
  return O{{"lines", A(Lines)}};
}

// No shell expansion, file-producing switches, response files, plugins or
// arguments supplied by an evidence package outside this restricted grammar.
static bool word(StringRef s) {
  return !s.empty() && s.size() <= 512 && llvm::all_of(s, [](char c) {
    return isAlnum(c) || StringRef("+-_=.,").contains(c);
  });
}

// lit quotes comma-separated pipelines. Strip only a matched pair around
// the complete value and keep the original RUN for evidence and replay.
static StringRef passArgument(ArrayRef<StringRef> Parts, unsigned &Index,
                              StringRef &Value) {
  auto [Key, Arg] = Parts[Index].split('=');
  if (Key != "-run-pass" && Key != "--run-pass" && Key != "-passes" &&
      Key != "--passes")
    return {};
  Value = Arg;
  if (!Parts[Index].contains('=')) {
    if (++Index >= Parts.size())
      return "missing machine pass";
    Value = Parts[Index];
  }
  if (Value.starts_with("'") || Value.starts_with("\"")) {
    auto Quote = Value.take_front();
    Value = Value.drop_front();
    if (!Value.consume_back(Quote))
      return "unterminated machine pass";
  }
  if (!word(Value))
    return "invalid machine pass";
  return {};
}

// Batch comparisons must keep an unsupported RUN visible without discarding
// its siblings. A capture request additionally requires an exact pass match.
std::string parseCompilerArguments(StringRef Command, StringRef Pass, bool File,
                                   Strings &Args) {
  SmallVector<StringRef> parts;
  SplitString(Command.split('|').first.trim(), parts, " \t");
  if (parts.empty() || parts.front() != "llc" || parts.size() >= 64)
    return "expected llc RUN or --run";
  std::optional<unsigned> Pipeline;
  SmallVector<unsigned> Selectors;
  bool Redirected = false;
  for (unsigned i = 1; i < parts.size(); ++i) {
    StringRef s = parts[i];
    if (s == "%s" || s == "<%s")
      continue;
    if (s == "<") {
      if (++i == parts.size() || parts[i] != "%s")
        return "expected stdin from %s";
      continue;
    }
    // lit redirects diagnostics to a temporary file for FileCheck. Capture
    // already collects stderr privately. Never open a path from a RUN line.
    if (s.consume_front("2>")) {
      bool Merged = s == "&1";
      if (s.empty()) {
        if (++i >= parts.size())
          return "missing diagnostic destination";
        s = parts[i];
      }
      if (Redirected || (!Merged && s != "%t" && s != "%t.err"))
        return "unsupported diagnostic redirection";
      Redirected = true;
      continue;
    }
    StringRef Value;
    if (auto Error = passArgument(parts, i, Value); !Error.empty())
      return Error.str();
    if (!Value.empty()) {
      if (!File || Pipeline || (!Pass.empty() && Value != Pass))
        return "pass mismatch";
      auto Key = s.split('=').first;
      if (Key.starts_with("--"))
        Key = Key.drop_front();
      Pipeline = Args.size();
      Args.push_back((Key + "=" + Value).str());
      continue;
    }
    if (s == "-o") {
      if (++i >= parts.size() || (parts[i] != "-" && parts[i] != "/dev/null"))
        return "unsupported output destination";
      continue;
    }
    if (s.consume_front("--"))
      s = parts[i].drop_front();
    if (s == "-mtriple" || s == "-mcpu" || s == "-mattr" ||
        s == "-stop-before" || s == "-stop-after") {
      if (++i >= parts.size() || !word(parts[i]) || parts[i].contains('=') ||
          parts[i].starts_with("-"))
        return "missing or invalid target option value";
      Args.push_back((s + "=" + parts[i]).str());
      continue;
    }
    if (s == "-verify-each" || s == "-simplify-mir" ||
        s == "-debugify-and-strip-all-safe" ||
        s == "-debugify-and-strip-all-safe=0" ||
        s == "-debugify-and-strip-all-safe=1" ||
        s == "-debugify-level=locations" || s == "-regbankselect-fast" ||
        s == "-regbankselect-greedy" || s == "-amdgpu-mfma-vgpr-form=0" ||
        s == "-amdgpu-mfma-vgpr-form=1" || s == "-amdgpu-enable-delay-alu=0" ||
        s == "-amdgpu-enable-delay-alu=1") {
      Args.push_back(s.str());
      continue;
    }
    if (s.consume_front("-pass-remarks-missed=")) {
      if (s.consume_front("'") && !s.consume_back("'"))
        return "unterminated remark filter";
      if (s != "gisel" && s != "gisel*" && s != "gisel.*")
        return "unsupported remark filter";
      Args.push_back("-pass-remarks-missed=" + s.str());
      continue;
    }
    auto Key = s.split('=').first;
    if (Key.ends_with("-only-enable-rule") || Key.ends_with("-disable-rule")) {
      // Never translate revision-local IDs for an external compiler.
      if (Pass.empty())
        return "unsupported combiner rule or pass";
      Selectors.push_back(Args.size());
      if (!s.contains('=') && i + 1 < parts.size())
        Args.push_back((Key + "=" + parts[++i]).str());
      else
        Args.push_back(s.str());
      continue;
    }
    if (!word(s))
      return "illegal token";
    static const std::set<std::string> Allowed = {
        "-mtriple",
        "-trap-unreachable",
        "-amdgpu-global-isel-new-legality",
        "-amdgpu-ir-lower-kernel-arguments",
        "-mcpu",
        "-mattr",
        "-enable-new-pm",
        "-global-isel",
        "-global-isel-abort",
        "-lower-interleaved-accesses",
        "-verify-machineinstrs",
        "-O0",
        "-O1",
        "-O2",
        "-O3",
        "-stop-after",
        "-stop-before",
        "-aarch64-stress-ccmp",
        "-aarch64-enable-sink-fold",
        "-hoist-const-stores",
        "-sink-insts-to-avoid-spills"};
    if (!Allowed.count(Key.str()))
      return ("unsupported RUN option " + Key).str();
    Args.push_back(s.str());
  }
  if (File && !Pipeline && !Pass.empty()) {
    Pipeline = Args.size();
    Args.push_back("-run-pass=" + Pass.str());
  }
  // A selector can precede its pipeline. Preserve the original option order.
  if (Selectors.empty())
    return {};
  StringRef Target;
  for (StringRef Arg : Args) {
    if (!Arg.consume_front("-mtriple="))
      continue;
    if (!Target.empty() || Arg.empty())
      return "expected one target triple";
    Target = Arg;
  }
  StringRef Stage = Pipeline ? StringRef(Args[*Pipeline]) : StringRef();
  for (unsigned I : Selectors) {
    if (auto Error = selectCombinerRules(Stage, Target, Args[I], Args[I]);
        !Error.empty())
      return Error.str();
  }
  return {};
}
static Strings compilerArguments(StringRef Command, StringRef Pass, bool File) {
  Strings Args;
  auto Error = parseCompilerArguments(Command, Pass, File, Args);
  require(Error.empty(), Error);
  return Args;
}
std::vector<OfflineInput> offlineInputs(StringRef Manifest,
                                        const fs::path &Dir) {
  auto Parsed = json::parse(Manifest);
  require(bool(Parsed), "invalid capture manifest");
  const auto &M = obj(*Parsed);
  require(str(M, "schema") == "Capture/v1" && num(M, "revision") == 1 &&
              str(M, "modelPin") == LLVMPin &&
              str(object(M, "trust"), "capture") == "local-files",
          "untrusted offline schema or pin");
  require(!fs::exists(Dir / "patch.diff") && !object(M, "trust").get("paths"),
          "patched capture requires separate format and opcode review");
  const auto &Pairing = object(M, "pairing");
  const auto *Logs = Pairing.getObject("logFiles");
  require(!Pairing.get("logFiles") || Logs, "invalid offline log list");
  const auto &Snapshots = object(M, "snapshots");
  require(Snapshots.size() == 4, "invalid offline snapshot list");
  std::vector<Strings> Commands;
  if (const auto *Recorded = M.get("argv"); Recorded && *Recorded != nullptr)
    for (const auto &Command : arr(*Recorded)) {
      Strings Words;
      for (const auto &Word : arr(Command)) {
        auto Text = Word.getAsString();
        require(Text.has_value(), "invalid recorded compiler command");
        Words.push_back(Text->str());
      }
      Commands.push_back(std::move(Words));
    }
  std::vector<OfflineInput> Inputs;
  unsigned LogCount = 0;
  for (std::string Build : {"base", "patched"}) {
    OfflineInput Input;
    Input.Build = Build;
    Input.Commands = Commands;
    unsigned Present = 0;
    for (unsigned I = 0; I < 2; ++I) {
      auto Name = Build + (I ? ".after" : ".before");
      const auto &Entry = object(Snapshots, Name);
      if (!Entry.get("file")) {
        require(str(Entry, "missing") == "not captured",
                "offline compilation failed");
        continue;
      }
      require(str(Entry, "file") == Name + ".mir" && !Entry.get("missing"),
              "nonstandard offline path");
      Input.Hashes[I] = str(Entry, "sha256");
      ++Present;
    }
    if (!Present)
      continue;
    require(Present == 2, "incomplete offline capture");
    if (Logs && Logs->get(Build)) {
      const auto &Entry = object(*Logs, Build);
      require(str(Entry, "file") == Build + ".log", "unsupported log path");
      Input.LogHash = str(Entry, "sha256");
      require(Input.LogHash.size() == 64, "invalid log hash");
      Input.Pass = str(Pairing, "pass");
      Input.Occurrence = num(Pairing, "occurrence");
      auto Manager = str(M, "passManager");
      Input.NewPM = Manager == "new";
      require(word(Input.Pass) && (Input.NewPM || Manager == "legacy"),
              "unsupported offline pass");
      ++LogCount;
    }
    Inputs.push_back(std::move(Input));
  }
  require(!Inputs.empty() && (!Logs || Logs->size() == LogCount),
          "missing offline pair or unmatched log");
  return Inputs;
}

// Compare LLVM's own MachineFunction printer output for the imported
// snapshots. Only the enclosing dump headers differ between the two runs.
static void checkOfflineLog(const OfflineInput &Input,
                            const std::string (&Dumps)[2], const Run &Result) {
  auto Frames = [](StringRef Text, StringRef Marker) {
    SmallVector<StringRef> Parts;
    require(Text.consume_front(Marker), "missing offline dump header");
    Text.split(Parts, ("\n" + Marker).str());
    return Parts;
  };
  constexpr StringLiteral Marker = "# *** IR Dump ";
  auto Saved =
      Frames(Input.Log, Input.NewPM && StringRef(Input.Log).starts_with(";")
                            ? "; *** IR Dump "
                            : Marker);
  auto Before = Frames(Dumps[0], Marker);
  auto After = Frames(Dumps[1], Marker);
  require(Saved.size() % 2 == 0 && Before.size() == Result.pairs.size() &&
              After.size() == Before.size(),
          "incomplete offline dump");
  std::map<std::string, unsigned> Occurrences;
  std::map<std::string, std::pair<StringRef, StringRef>> Selected;
  for (size_t I = 0; I < Saved.size(); I += 2) {
    auto [First, Old] = Saved[I].split('\n');
    auto [Last, New] = Saved[I + 1].split('\n');
    require(First.consume_front("Before ") && Last.consume_front("After ") &&
                First == Last,
            "offline pass mismatch");
    auto Header = Old.split('\n').first;
    require(Header.consume_front("# Machine code for function "),
            "invalid dump header");
    auto Name = Header.split(':').first.str();
    auto End = "# End machine code for function " + Name + ".";
    require(isSafeCaptureName(Name), "unsafe offline function name");
    require(Input.NewPM ? First == Input.Pass + " on " + Name + " ***"
                        : First.ends_with(" (" + Input.Pass + ") ***:"),
            "offline pass mismatch");
    for (auto Body : {Old, New})
      require(Body.starts_with("# Machine code for function " + Name + ":") &&
                  Body.rtrim().ends_with(End) &&
                  Body.count("# End machine code for function") == 1 &&
                  Body.count("# Machine code for function") == 1,
              "incomplete offline function");
    if (Occurrences[Name]++ == Input.Occurrence)
      Selected[Name] = {Old.rtrim("\n"), New.rtrim("\n")};
  }
  require(Selected.size() == Before.size() &&
              Occurrences.size() == Before.size(),
          "offline occurrence mismatch");
  for (unsigned I = 0; I < Before.size(); ++I) {
    auto Name = str(Result.pairs[I].identity, "fn");
    auto It = Selected.find(Name);
    require(It != Selected.end() &&
                Before[I].split('\n').second.rtrim("\n") == It->second.first &&
                After[I].split('\n').second.rtrim("\n") == It->second.second,
            "snapshot differs from its dump frame");
  }
}
static StringRef inferPipeline(StringRef Command, std::string &Pass) {
  SmallVector<StringRef> Parts;
  SplitString(Command.split('|').first.trim(), Parts, " \t");
  for (unsigned I = 1; I < Parts.size(); ++I) {
    StringRef Value;
    if (auto Error = passArgument(Parts, I, Value); !Error.empty())
      return Error;
    if (!Value.empty()) {
      Pass = Value.str();
      return {};
    }
  }
  return "missing MIR pass pipeline";
}

// Diagnose unsupported PR pipelines before running any of their siblings.
std::string preparePassRun(Options &Job, bool MIR, StringRef Data) {
  if (StringRef(Job.run).split('|').first.count("%s") != 1)
    return "expected a single llc input";
  if (MIR) {
    if (!Job.pass.empty() || Job.FileDiff)
      return "--pass and --file-diff require LLVM IR";
    if (auto Error = inferPipeline(Job.run, Job.pass); !Error.empty())
      return Error.str();
  } else if (!word(Job.pass)) {
    return "specify --pass for LLVM IR";
  }
  Strings Flags;
  auto Error = parseCompilerArguments(Job.run, Job.pass, MIR, Flags);
  if (!Error.empty())
    return Error;
  bool GlobalISel = false, HasTarget = false;
  for (StringRef Flag : Flags) {
    auto [Key, Value] = Flag.split('=');
    if (Key == "-global-isel")
      GlobalISel = Value.empty() || Value == "true" || Value == "1";
    if (Key == "-mtriple")
      HasTarget = !Value.empty();
    if ((Key == "-stop-before" || Key == "-stop-after") &&
        (MIR || Value != Job.pass))
      return "RUN boundary conflicts with requested pass";
  }
  if (!MIR && !GlobalISel)
    return "expected a GlobalISel RUN";
  if (!MIR && !HasTarget && !hasIRTarget(Data))
    return "expected an explicit target triple";
  return {};
}

V request(const Options &o) {
  bool diff = o.command != "pass";
  bool file = diff || readInputKind(readFile(o.source.native())).ReadAsMIR;
  auto Command = diff && o.command != "expectation" ? "llc %s" : o.run;
  std::string pass = diff ? "@import" : o.pass;
  if (file && pass.empty()) {
    auto Error = inferPipeline(Command, pass);
    require(Error.empty(), Error);
  }
  require(diff || word(pass), "--pass required");
  require(!o.FileDiff || diff || !file, "--file-diff requires LLVM IR");
  O Request{{"format", "CaptureRequest/v1"},
            {"mode", o.command},
            {"file", file},
            {"run", Command},
            {"pass", pass},
            {"diffOnly", o.diffOnly},
            {"forward",
             (o.command != "diff" && o.command != "expectation") || o.forward}};
  if (!o.Offline.Build.empty()) {
    Request["format"] = "OfflineRequest/v1";
    Request["build"] = o.Offline.Build;
  }
  if (o.Total) {
    Request["format"] =
        o.Offline.Build.empty() ? "CaptureRequest/v2" : "OfflineRequest/v2";
    Request["total"] = true;
  }
  // A lower limit can cause a timeout, so the evidence records it. A higher
  // limit causes none, and a replay can get it again as an option.
  if (!o.diffOnly && o.LeanSeconds < Options::DefaultLeanSeconds) {
    Request["format"] =
        o.Offline.Build.empty() ? "CaptureRequest/v3" : "OfflineRequest/v3";
    Request["leanSeconds"] = o.LeanSeconds;
  }
  if (o.Profile != "auto") {
    Request["format"] =
        o.Offline.Build.empty() ? "CaptureRequest/v4" : "OfflineRequest/v4";
    Request["semanticProfile"] = o.Profile;
  }
  if (o.FileDiff) {
    Request["format"] = "CaptureRequest/v5";
    Request["fileDiff"] = true;
  }
  if (o.command == "expectation")
    Request["format"] = o.forward ? "CaptureRequest/v6" : "CaptureRequest/v7";
  if (!o.Interface.empty()) {
    Request["format"] = "CaptureRequest/v8";
    Request["interface"] = readFile(o.Interface.native());
  }
  return Request;
}

// Freeze both endpoints before LLVM import. For an IR input, regenerate
// both stops on replay with the same basename and restricted RUN grammar.
static std::set<std::string> prepareFileDiff(const Options &Opt, StringRef Pass,
                                             const Strings &Flags,
                                             bool FromIR) {
  std::set<std::string> Completed;
  auto Dir = Opt.tmp / "stops";
  require(fs::create_directory(Dir), "file diff workspace");
  auto Before = Dir / "before.mir", After = Dir / "after.mir";
  auto Delta = Dir / "delta.json";
  auto Rebuilt = Dir / "rebuilt.mir";
  if (FromIR) {
    for (StringRef Flag : Flags)
      require(Flag.split('=').first != "-stop-before" &&
                  Flag.split('=').first != "-stop-after",
              "--file-diff selects both pass stops");
    auto Source = Opt.replay ? Opt.out / "input.ll" : Opt.source;
    auto IR = readFile(Source.native());
    save(Dir / "input.ll", IR);
    if (!Opt.replay)
      save(Opt.out / "input.ll", IR);
    auto Cwd = fs::current_path();
    fs::current_path(Dir);
    for (StringRef Side : {"before", "after"}) {
      Strings Args = {(Opt.bin / "mir-llc").string()};
      Args.insert(Args.end(), Flags.begin(), Flags.end());
      Args.insert(Args.end(), {("-stop-" + Side + "=" + Pass).str(), "input.ll",
                               "-o", (Side + ".mir").str()});
      // LLVM can emit two identical files when the target never schedules
      // the requested pass. Check the actual callbacks at both stops.
      auto Trace = (Side + ".run").str();
      require(!setenv("MIR_CAPTURE", Trace.c_str(), 1) &&
                  !setenv("MIR_PASSES", "@trace", 1),
              "capture environment");
      int Status = execute(Args, {});
      unsetenv("MIR_CAPTURE");
      unsetenv("MIR_PASSES");
      require(!Status, "LLVM stop-" + Side + " failed");
      auto Events = decode(Trace);
      require(str(Events.header, "inputHash") == sha(IR),
              "stop source binding");
      for (const auto &Event : Events.timeline) {
        const auto &E = obj(Event);
        if (str(E, "phase") != "exit" ||
            (str(E, "id") != Pass && str(E, "canon") != Pass))
          continue;
        require(Side == "after" && Completed.insert(str(E, "fn")).second,
                "ambiguous pass at LLVM stops");
      }
    }
    fs::current_path(Cwd);
    require(!Completed.empty(), "missing pass at LLVM stops");
    // File deltas are canonical and require no alignment search.
    require(!execute({(Opt.bin / "mir-check").string(), "diff-mir",
                      Before.string(), After.string()},
                     Delta),
            "MIR file diff failed");
  } else {
    save(Before,
         readFile((Opt.replay ? Opt.out / "input.mir" : Opt.source).native()));
    save(After,
         readFile((Opt.replay ? Opt.out / "right.mir" : Opt.other).native()));
    Delta = Opt.replay ? Opt.out / "delta.json" : Opt.Delta;
  }

  auto Saved = Opt.out / "delta.json";
  if (!Opt.replay)
    save(Saved, readFile(Delta.native()));
  else if (FromIR)
    require(readFile(Delta.native()) == readFile(Saved.native()),
            "MIR file diff replay mismatch");
  require(!execute({(Opt.bin / "mir-check").string(), "apply-mir",
                    Before.string(), Saved.string()},
                   Rebuilt),
          "invalid MIR file diff");
  require(readFile(Rebuilt.native()) == readFile(After.native()),
          "reconstructed MIR differs from new file");
  return Completed;
}

Run capture(const Options &o, const O &req, O &Failure) {
  auto mode = str(req, "mode"), pass = str(req, "pass");
  bool Expectation = mode == "expectation";
  bool Diff = mode == "diff" || mode == "offline" || Expectation;
  bool File = flag(req, "file");
  bool Total = req.get("total") && flag(req, "total");
  bool Offline = mode == "offline";
  std::string Schema = Offline ? "OfflineRequest" : "CaptureRequest";
  bool Limited = req.get("leanSeconds");
  bool Explicit = req.get("semanticProfile");
  if (Explicit) {
    auto Profile = str(req, "semanticProfile");
    require(Profile == "gmir-v1" || Profile == "gmir-to-machine" ||
                Profile == "machine",
            "invalid semantic profile");
  }
  bool FileDiff = req.get("fileDiff") && flag(req, "fileDiff");
  bool Interface = req.get("interface");
  Schema += Interface     ? "/v8"
            : Expectation ? (flag(req, "forward") ? "/v6" : "/v7")
            : FileDiff    ? "/v5"
            : Explicit    ? "/v4"
            : Limited     ? "/v3"
            : Total       ? "/v2"
                          : "/v1";
  if (Limited) {
    unsigned Seconds = num(req, "leanSeconds");
    require(!flag(req, "diffOnly") && Seconds > 0 &&
                Seconds < Options::DefaultLeanSeconds,
            "invalid Lean budget");
  }
  bool ValidRequest =
      str(req, "format") == Schema &&
      req.size() ==
          7u + Offline + Total + Limited + Explicit + FileDiff + Interface &&
      (!Interface || (mode == "diff" && !FileDiff && !Explicit && !Total &&
                      !flag(req, "diffOnly"))) &&
      (!FileDiff || (!Offline && !Expectation && (Diff || !File))) &&
      (!Offline || str(req, "build") == o.Offline.Build);
  require(ValidRequest && !(Total && flag(req, "diffOnly")) &&
              (mode == "diff" || flag(req, "forward") ||
               (Expectation && !flag(req, "diffOnly"))) &&
              (Diff ? (File && pass == "@import" &&
                       (Expectation || str(req, "run") == "llc %s"))
                    : mode == "pass" && word(pass)),
          "invalid request");
  // The evidence states the kind and has the input under the name for it. Take
  // the kind from the content again, as the first run did.
  if (mode == "pass" && o.replay) {
    auto Text = readFile((o.out / (File ? "input.mir" : "input.ll")).native());
    require(readInputKind(Text).ReadAsMIR == File,
            "the saved input file is not of the kind that the evidence states");
  }
  const auto &Input = o.Offline;
  require((mode == "offline") == !Input.Build.empty(), "mixed capture modes");
  bool CheckLog = !Input.Log.empty();
  std::string Dumps[2];
  auto Unsupported = [&](StringRef Code, StringRef Reason) {
    require(o.PR && o.BaseLLC.empty() && (Expectation || mode == "diff"),
            Reason);
    Failure = O{{"code", Code.str()}, {"reason", Reason.str()}};
    return Run{};
  };
  Strings FileCheckArgs, Flags;
  if (Expectation) {
    auto Error = prepareExpectation(o, str(req, "run"), Flags, FileCheckArgs);
    if (!Error.empty())
      return Unsupported("MIR_EXPECTATION", Error);
  } else {
    Flags = compilerArguments(str(req, "run"), Diff ? "none" : pass, File);
  }
  // A PR test can stop just before the requested pass. Capture both callbacks
  // in one invocation, or let file diff set its own two stops.
  if (o.PR && mode == "pass" && !File) {
    auto Size = Flags.size();
    llvm::erase_if(Flags, [](StringRef Flag) {
      return Flag.starts_with("-stop-before=") ||
             Flag.starts_with("-stop-after=");
    });
    if (Size != Flags.size() && !FileDiff)
      Flags.push_back("-stop-after=" + pass);
  }
  std::set<std::string> Completed;
  if (FileDiff) {
    Completed = prepareFileDiff(o, pass, Flags, !Diff);
    Diff = File = true;
    pass = "@import";
    Flags = compilerArguments("llc %s", "none", true);
  }
  if (CheckLog)
    Flags.push_back("-print-before=machineverifier");
  // The interface has no target. Only the AMDGPU parser knows the opcodes of
  // AMDGPU. A comment or a name can also have this text, but the choice cannot
  // change an answer, because bindInterface removes the facts of the target.
  if (Interface) {
    bool GPU = false;
    for (const auto &Path : {o.replay ? o.out / "input.mir" : o.source,
                             o.replay ? o.out / "right.mir" : o.other})
      GPU |= StringRef(readFile(Path.native())).contains("G_AMDGPU_");
    Flags.push_back(GPU ? "-mtriple=amdgcn-amd-amdhsa" : "-mtriple=aarch64");
  }
  auto Import = [&](unsigned I) {
    const auto *FileName = I ? "right.mir" : File ? "input.mir" : "input.ll";
    const auto *RunName = I ? "right.run" : "input.run";
    fs::path Path = o.replay ? o.out / FileName : (I ? o.other : o.source);
    if (Expectation)
      Path = o.tmp / (I ? "expected.mir" : "source.mir");
    if (mode == "offline" && !o.replay) {
      Path = o.source / (Input.Build + (I ? ".after.mir" : ".before.mir"));
      require(!fs::is_symlink(Path), "offline snapshot is a link");
    }
    if (FileDiff)
      Path = o.tmp / "stops" / (I ? "rebuilt.mir" : "before.mir");
    Diagnostic Context("capture", "LLVM_CAPTURE", Path.native());
    Context.Fields["side"] = Diff ? (I ? "new" : "old") : "input";
    Context.Fields["pass"] = pass;
    Context.Fields["run"] = str(req, "run");
    auto Data = readFile(Path.native());
    if (FileDiff && o.replay)
      require(Data == readFile((o.out / FileName).native()),
              "MIR file endpoint replay mismatch");
    if (mode == "offline")
      require(sha(Data) == Input.Hashes[I], "offline snapshot digest");
    // The parser derives ModuleID and an omitted source_filename from argv.
    // Use identical basenames for both imports, without rewriting explicit
    // metadata or conflating the two files in the evidence directory.
    auto Dir = I ? o.tmp / "right" : o.tmp;
    if (I)
      require(fs::create_directory(Dir), "right import directory");
    const auto *Argument = I ? "input.mir" : FileName;
    save(Dir / Argument, Data);
    Strings args = {(o.bin / "mir-llc").string()};
    // A raw MIR fixture can omit the IR module and target entirely. Use
    // only target options from the freshly reconstructed PR pipeline.
    // Leave the actual compiler dump's embedded target intact.
    if (!I && o.SourceStop == "@input")
      for (StringRef Flag : compilerArguments(o.run, {}, true))
        if (Flag.starts_with("-mtriple=") || Flag.starts_with("-mcpu=") ||
            Flag.starts_with("-mattr="))
          args.push_back(Flag.str());
    args.insert(args.end(), Flags.begin(), Flags.end());
    args.insert(args.end(), {Argument, "-o", "-"});
    auto cwd = fs::current_path();
    fs::current_path(Dir);
    require(!setenv("MIR_CAPTURE", RunName, 1) &&
                !setenv("MIR_PASSES", pass.c_str(), 1),
            "capture environment");
    auto Log = Dir / "llc.stderr";
    std::string Error;
    auto Printed = Dir / "printed.mir";
    int Status = runCommand(args, Expectation && I ? Printed : fs::path(), {},
                            180, Log, Error);
    if (isExpired(Status, Error))
      Error = stepLimit(sys::path::filename(args.front()), 180);
    unsetenv("MIR_CAPTURE");
    unsetenv("MIR_PASSES");
    fs::current_path(cwd);
    auto Messages = fs::exists(Log) ? readFile(Log.native()) : std::string();
    if (CheckLog && !Status)
      Dumps[I] = std::move(Messages);
    else
      errs() << Messages;
    if (Status) {
      if (!Messages.empty() && Messages.back() != '\n')
        errs() << '\n';
      // Expose a direct invocation with the caller's input, outside scratch.
      args[args.size() - 3] = Path.string();
      Context.Fields["argv"] = A(args);
      Context.Fields["exit"] = Status;
      Context.locateLLVM(Data, Argument, Messages);
      auto Reason = Context.Fields.getString("message").value_or(
          Error.empty() ? StringRef("llc failed") : StringRef(Error));
      auto Code = str(Context.Fields, "code");
      if (Status == 1 &&
          (Code == "LLVM_YAML_INPUT" || Code == "LLVM_MIR_INPUT" ||
           Code == "LLVM_IR_INPUT")) {
        Context.emit(Reason);
        Unsupported(Code, Reason);
        return;
      }
      require(false, Reason);
    }
    if (Expectation && I) {
      auto Tool = o.root / ".build/llvm/out/bin/FileCheck";
      FileCheckArgs.insert(FileCheckArgs.begin(), Tool.string());
      FileCheckArgs.push_back("--match-full-lines");
      FileCheckArgs.push_back((o.out / "input.mir").string());
      if (execute(FileCheckArgs, {}, Printed)) {
        Unsupported("FILECHECK_MISMATCH",
                    "LLVM FileCheck rejected the MIR expectation");
        return;
      }
    }
    Context.Fields["code"] = "CAPTURE_MISMATCH";
    auto Frozen = decode((Dir / RunName).native());
    require(Frozen.missing.empty(), "missing pass or occurrence");
    require(str(Frozen.header, "inputHash") == sha(Data) &&
                str(Frozen.header, "passes") == pass,
            "source binding");
    if (o.replay) {
      auto Stored = decode((o.out / RunName).native());
      Frozen.header.erase("cwd");
      Stored.header.erase("cwd");
      // The digest of mir-llc. A different build is not damaged evidence.
      require(field(Stored.header, "compiler") ==
                  field(Frozen.header, "compiler"),
              "the evidence was made with another build of mir-llc: make the "
              "evidence again");
      require(Frozen.header == Stored.header && Frozen.skips == Stored.skips &&
                  Frozen.timeline == Stored.timeline &&
                  Frozen.imports == Stored.imports &&
                  Frozen.Modules.size() == Stored.Modules.size() &&
                  Frozen.pairs.size() == Stored.pairs.size(),
              "capture replay mismatch");
      auto CheckEndpoints = [](const auto &Fresh, const auto &Saved) {
        for (unsigned I = 0; I < Fresh.size(); ++I)
          require(Fresh[I].identity == Saved[I].identity &&
                      Fresh[I].old == Saved[I].old &&
                      Fresh[I].now == Saved[I].now,
                  "endpoint replay mismatch");
      };
      CheckEndpoints(Frozen.pairs, Stored.pairs);
      CheckEndpoints(Frozen.Modules, Stored.Modules);
    } else if (!I) {
      fs::copy_file(Dir / Argument, o.out / FileName);
      fs::copy_file(Dir / RunName, o.out / RunName);
    }
  };
  // FileCheck reads the first endpoint. Logged imports share the dump pair.
  if (Diff && !Expectation && !CheckLog && !Interface) {
    importPair(o, Import, Failure);
  } else {
    Import(0);
    if (Diff && Failure.empty())
      Import(1);
  }
  if (!Failure.empty())
    return {};
  if (Diff && !o.replay) {
    fs::copy_file(o.tmp / "right/input.mir", o.out / "right.mir");
    fs::copy_file(o.tmp / "right/right.run", o.out / "right.run");
  }
  auto left = (o.out / "input.run").string();
  auto result =
      Diff ? supplied(left, (o.out / "right.run").string()) : decode(left);
  require(!result.pairs.empty() || !result.Modules.empty(),
          "no requested invocation");
  if (Expectation) {
    // A partial expectation cannot drop a return. For straight-line MIR
    // fragments require the same terminal physical write on both sides.
    // Binding also checks all preceding writes and the complete body.
    auto CheckExit = [](const O &Facts, StringRef &Write) -> StringRef {
      const auto &Instructions = array(Facts, "mi");
      if (array(Facts, "blocks").size() != 1 || Instructions.empty())
        return "expected a nonempty single block";
      const auto &Last = obj(Instructions.back());
      if (flag(Last, "return"))
        return {};
      const auto &Ops = array(Last, "operands");
      if (Last.getString("mnemonic") != "COPY" || Ops.size() != 2 ||
          !obj(Ops[0]).getString("phys") || !flag(obj(Ops[0]), "def") ||
          !obj(Ops[1]).getInteger("vreg"))
        return "expected an explicit return or terminal physical copy";
      Write = *obj(Ops[0]).getString("phys");
      return {};
    };
    for (const auto &Pair : result.pairs) {
      const auto &Old = object(obj(Pair.old), "facts");
      const auto &New = object(obj(Pair.now), "facts");
      auto Reject = [&](StringRef Reason) {
        auto Result = Unsupported("MIR_EXPECTATION", Reason);
        Failure["function"] = str(Pair.identity, "fn");
        return Result;
      };
      if (array(Old, "blocks").size() == 1) {
        StringRef Before, After;
        if (auto Error = CheckExit(Old, Before); !Error.empty())
          return Reject(Error);
        if (auto Error = CheckExit(New, After); !Error.empty())
          return Reject(Error);
        if (Before != After)
          return Reject(
              "expected matching explicit returns or terminal writes");
        continue;
      }
      // A complete block list must preserve CFG edges and live-ins.
      // Reject partial checks ending before an explicit exit or branch.
      if (field(Old, "blocks") != field(New, "blocks"))
        return Reject("expected matching block lists and live-ins");
      using Writes = std::vector<std::pair<unsigned, StringRef>>;
      auto CheckBlocks = [](const O &Facts, Writes &Defs) -> StringRef {
        std::map<unsigned, const O *> Last;
        std::map<unsigned, std::multiset<unsigned>> Targets;
        for (const auto &Item : array(Facts, "mi")) {
          const auto &MI = obj(Item);
          unsigned BB = num(MI, "bb");
          Last[BB] = &MI;
          for (const auto &Operand : array(MI, "operands")) {
            const auto &Op = obj(Operand);
            if (flag(MI, "branch") && Op.getInteger("block"))
              Targets[BB].insert(num(Op, "block"));
            if (auto Reg = Op.getString("phys"); Reg && flag(Op, "def"))
              Defs.emplace_back(BB, *Reg);
          }
        }
        for (const auto &Block : array(Facts, "blocks")) {
          unsigned BB = num(obj(Block), "bb");
          const auto *MI = Last[BB];
          const auto &Successors = array(obj(Block), "succ");
          if (!MI || (Successors.empty()
                          ? !flag(*MI, "return")
                          : !flag(*MI, "branch") || !flag(*MI, "barrier")))
            return "expected explicit block terminator";
          // A successors directive can survive a missing conditional jump.
          auto &Edges = Targets[BB];
          for (const auto &Dest : Successors)
            if (Edges.erase(integer(Dest)) != 1)
              return "expected one explicit branch per successor";
          if (!Edges.empty())
            return "unexpected branch target";
        }
        return {};
      };
      Writes Before, After;
      if (auto Error = CheckBlocks(Old, Before); !Error.empty())
        return Reject(Error);
      if (auto Error = CheckBlocks(New, After); !Error.empty())
        return Reject(Error);
      if (Before != After)
        return Reject("expected matching physical writes in each block");
    }
  }
  if (!Completed.empty()) {
    for (const auto &P : result.pairs)
      require(Completed.erase(str(P.identity, "fn")),
              "missing function at LLVM stops");
    require(Completed.empty(), "unpaired function at LLVM stops");
  }
  if (CheckLog)
    checkOfflineLog(Input, Dumps, result);
  return result;
}
} // namespace mir
