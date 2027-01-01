#include "Diagnostic.h"
#include "IRFacts.h"
#include "LibraryStore.h"
#include "Licence.h"
#include "Projection.h"
#include "Report.h"
#include "Workers.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include <algorithm>
#include <csignal>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <map>
#include <sys/wait.h>
#include <tuple>
#include <unistd.h>
#include <utility>
namespace mir {

// Format the checked assignment for gmir eval. A bare hex value carries
// no known bits, whereas the claim gives guarded inputs exact facts.
static O counterexample(const O &Binding, const A &Witness, unsigned Slot) {
  const auto &Dag = object(Binding, "dag");
  const auto &Widths = array(Dag, "inputs");
  const auto &Values = arr(Witness[0]);
  const auto *Layout = Binding.getObject("layout");
  unsigned Factor = Layout ? Layout->getInteger("scalable").value_or(0) : 0;
  bool Guarded = array(Dag, "guard")[0] != "true";
  auto Bits = [](const V &Value, unsigned W) {
    auto Digits =
        Value.getAsString() ? Value.getAsString()->str() : bytes(Value);
    APInt N;
    require(!StringRef(Digits).getAsInteger(10, N), "invalid witness bits");
    return N.zextOrTrunc(W);
  };
  unsigned Index = 0;
  auto Input = [&]() -> V {
    const auto &Value = Values[Index];
    unsigned W = integer(Widths[Index++]);
    if (Value.getAsArray())
      return Value;
    auto N = Bits(Value, W);
    if (Guarded)
      return A{hexBits(N), hexBits(~N), hexBits(N)};
    return hexBits(N);
  };
  O Inputs;
  for (auto [I, Name] : llvm::enumerate(array(Binding, "inputs"))) {
    auto Key = Name.getAsString()->str();
    if (!Layout || arr(array(*Layout, "inputs")[I])[1] == 1) {
      Inputs[Key] = Input();
      continue;
    }
    A Lanes;
    if (Factor) {
      Lanes = A(std::vector<V>(Factor, Input()));
    } else {
      unsigned Count = integer(arr(array(*Layout, "inputs")[I])[1]);
      for (unsigned J = 0; J < Count; ++J)
        Lanes.push_back(Input());
    }
    Inputs[Key] = std::move(Lanes);
  }

  A Outputs;
  for (auto [Root, Pair] :
       llvm::zip_equal(array(Dag, "outputs"), arr(Witness[1]))) {
    const auto &Ref = arr(arr(Root)[0]);
    unsigned W;
    if (Ref[0] == "n") {
      const auto &Node = arr(array(Dag, "nodes")[integer(Ref[1])]);
      W = integer(arr(Node[1])[integer(Ref[2])]);
    } else {
      W = integer(Ref[Ref[0] == "lit" ? 1 : 2]);
    }
    A Observed;
    for (const auto &Value : arr(Pair))
      Observed.push_back(Value == V(nullptr) ? "poison"
                                             : hexBits(Bits(Value, W)));
    for (unsigned J = 0; J < (Factor ? Factor : 1); ++J)
      Outputs.push_back(A(Observed));
  }
  O Observed{
      {"guard", true}, {"refines", false}, {"outputs", std::move(Outputs)}};
  if (Factor)
    Observed["vscale"] = 1;
  return O{{"witness", std::move(Inputs)},
           {"observed", std::move(Observed)},
           {"output", Slot * (Factor ? Factor : 1)}};
}

// The reasons of the verdict TIMEOUT. Each one names the limit that ended.
constexpr StringLiteral LeanLimit =
    "time limit of a Lean process: increase it with --lean-seconds";
constexpr StringLiteral BindLimit =
    "time limit of 180 seconds for the two functions of a rewrite: no option "
    "changes it";
constexpr StringLiteral CheckLimit =
    "time limit of 180 seconds for the check of a rewrite: no option changes "
    "it";

// A replay without --strict reports its error as one JSON line.
static bool JSONReplay = false;
// The reason of a claim without a proof and without a special limit.
constexpr StringLiteral Undischarged =
    "kernel did not discharge the complete claim";
constexpr int IncompleteReplay = 9;
constexpr int ContradictoryPremises = 10;
constexpr StringLiteral IncompletePrefix = "replay did not finish: ";
void stopReplay(StringRef Cause) {
  auto Reason = (IncompletePrefix + Cause).str();
  constexpr StringLiteral Code = "REPLAY_INCOMPLETE";
  if (JSONReplay)
    errs() << V(O{{"diagnostic", Code}, {"reason", Reason}}) << '\n';
  else
    Diagnostic("replay", Code, "evidence").emit(Reason);
  std::exit(IncompleteReplay);
}

// A malformed rewrite must not discard other rows in the batch. Isolate
// LLVM diagnostics and validate the decoded statement before proof search.
O checkRewrite(const Options &Opt, const fs::path &Source, O *Checked) {
  auto Output = Opt.tmp / "check.json";
  auto Log = Opt.tmp / "check.log";
  std::string Error;
  fs::remove(Log);
  int Code =
      runCommand({(Opt.bin / "gmir-native").string(), "check", Source.string()},
                 Output, {}, 180, Log, Error);
  if (isExpired(Code, Error))
    return O{{"status", "TIMEOUT"}, {"reason", CheckLimit}};
  if (Code) {
    auto Data = readFile(Output.native());
    if ((Code == 2 || Code == 3) && !Data.empty()) {
      auto Reply = parse(Data, true);
      if (obj(Reply).getString("status") ==
          (Code == 2 ? "INVALID_INPUT" : "UNSUPPORTED"))
        return obj(Reply);
    }
    auto Messages = readFile(Log.native());
    auto Detail = StringRef(Messages).rsplit("mir-diagnostic: ").second;
    if (Code == 2 && !Detail.empty()) {
      auto Record = parse(Detail, true);
      if (obj(Record).getString("code") == "INVALID_INPUT")
        return O{{"status", "INVALID_INPUT"},
                 {"reason", str(obj(Record), "reason")}};
    }
    return O{{"status", "TOOL_ERROR"}, {"reason", Error + Messages}};
  }
  if (Checked)
    *Checked = obj(parse(readFile(Output.native()), true, 264));
  return {};
}

// Bind one direction of a rewrite on the function path in a separate process,
// for the same reason. The result has a binding, a reason of the function path,
// "declined": the two functions cannot state the file, or "error": the driver
// has a defect or did not start.
constexpr int DriverDefect = 4;
constexpr StringLiteral PathTool = "gmir-native";
static std::string pathFailure(int Code, StringRef Error) {
  if (Code == -1)
    return ("subprocess failed: " + PathTool + " did not start").str();
  if (Code < 0)
    return describeCrash(PathTool, Code, Error, 180);
  return ("subprocess failed: " + PathTool + " exit status " + Twine(Code))
      .str();
}
// The texts of pathFailure. A process can stop in one run and not in the next.
static bool isPathFailure(StringRef Reason) {
  for (int Signal = 1; Signal < NSIG; ++Signal)
    if (const char *Name = strsignal(Signal))
      if (Reason == pathFailure(-2, Name))
        return true;
  int Code;
  return !Reason.rsplit(' ').second.getAsInteger(10, Code) && Code > 0 &&
         Reason == pathFailure(Code, "");
}
static O bindFunctionPath(const Options &Opt, StringRef Text, bool Reverse) {
  auto Source = Opt.tmp / "functions.mir";
  auto Output = Opt.tmp / "functions.json";
  auto Log = Opt.tmp / "functions.log";
  for (const auto &Path : {Source, Log})
    fs::remove(Path);
  save(Source, Text);
  std::string Error;
  int Code = runCommand({(Opt.bin / "gmir-native").string(), "check-functions",
                         Source.string(), Reverse ? "reverse" : "forward"},
                        Output, {}, 180, Log, Error);
  if (isExpired(Code, Error))
    return O{{"reason", BindLimit}};
  if (Code == 2 || Code == 3) {
    // The rewrite reader or LLVM rejected the pair.
    auto Messages = readFile(Log.native());
    auto Detail = StringRef(Messages).rsplit("mir-diagnostic: ").second;
    std::string Reason = "no valid pair of functions";
    if (!Detail.empty())
      Reason += ": " + str(obj(parse(Detail, true)), "reason");
    else
      Reason += ": " + StringRef(Messages).rtrim().rsplit('\n').second.str();
    return O{{"declined", Reason}};
  }
  // A program that did not start says nothing about the rewrite.
  if (Code == -1)
    return O{{"error", pathFailure(Code, Error)}};
  if (Code && Code != DriverDefect)
    return O{{"reason", pathFailure(Code, Error)}};
  auto Reply = obj(parse(readFile(Output.native()), true, 264));
  require(!Code || Reply.getString("error"), "missing cause of a defect");
  return Reply;
}

namespace {
V model(const Options &o) {
  O files;
  auto add = [&](const fs::path &file) {
    files[file.lexically_relative(o.root).string()] =
        sha(readFile(file.native()));
  };
  for (const auto *Path :
       {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "GMIR.lean",
        "AMDGCN.lean", "region-core/lean/RegionCore.lean",
        "mir-infra/lean_bridge.py", "tests/Trust.lean"})
    add(o.root / Path);
  for (auto dir : {"GMIR", "region-core/lean/RegionCore"})
    for (auto &e : fs::recursive_directory_iterator(o.root / dir))
      if (e.path().extension() == ".lean")
        add(e.path());
  return O{{"format", "KernelModel/v1"}, {"sources", std::move(files)}};
}
V load(fs::path p) {
  auto s = readFile(p.native());
  return parse(StringRef(s).rtrim("\n"));
}
using Inventory = std::set<fs::path>;
Inventory expected;
Inventory inventory(const fs::path &root) {
  Inventory files;
  require(!fs::is_symlink(root), "evidence directory is a link");
  for (auto &e : fs::recursive_directory_iterator(root)) {
    require(!e.is_symlink() && (e.is_directory() || e.is_regular_file()),
            "non-regular evidence");
    require(files.size() < 100000, "evidence size");
    files.insert(e.path());
  }
  return files;
}
// A worker writes its own evidence. The parent still checks the complete
// inventory, including artifacts that were only read during strict replay.
[[noreturn]] void sendAnswer(const Options &Opt, O Row, O Locals = {}) {
  A Files;
  for (const auto &Path : expected)
    Files.push_back(Path.filename().string());
  save(Opt.tmp / "answer", bytes(O{{"row", std::move(Row)},
                                   {"files", std::move(Files)},
                                   {"locals", std::move(Locals)}}));
  ::_exit(0);
}

O readAnswer(const Options &Opt, const WorkerResult &Worker) {
  auto Reply = parse(readFile((Worker.Dir / "answer").native()), true, 264);
  for (const auto &File : array(obj(Reply), "files"))
    expected.insert(Opt.out / File.getAsString()->str());
  fs::remove_all(Worker.Dir);
  return std::move(*Reply.getAsObject());
}

void artifact(const Options &o, const std::string &name, StringRef content) {
  expected.insert(o.out / name);
  if (o.replay)
    require(readFile((o.out / name).native()) == content, "mismatched " + name);
  else
    save(o.out / name, content);
}
// Tell if a different revision of the tool made the evidence. The digests of
// its own files are then different, but model.json still agrees with the
// report. A changed model.json does not agree.
static bool isOtherRevision(const Options &Opt, StringRef Model) {
  auto Saved = readFile((Opt.out / "model.json").native());
  if (Saved == Model)
    return false;
  auto Report = load(Opt.out / "report.json");
  return obj(Report).getString("model") == sha(StringRef(Saved).rtrim("\n"));
}
// Compare the fixed target values in the binding of saved evidence with the
// values of this version.
static void checkInterfaceTarget(const O &Saved) {
  const auto *Old = Saved.getObject("interfaceTarget");
  require(Old, "the evidence does not have the fixed target values of the "
               "interface: make the evidence again");
  require(*Old == interfaceTarget(),
          "the evidence has other fixed target values for the interface: make "
          "the evidence again");
}
// Write the fixed target values of an interface into the binding. The captured
// facts have the target of the parser, and a claim does not name these values.
void stateInterfaceTarget(const Options &Opt, const std::string &Name,
                          O &Binding) {
  if (Opt.replay) {
    auto Saved = load(Opt.out / Name);
    checkInterfaceTarget(obj(Saved));
  }
  Binding["interfaceTarget"] = interfaceTarget();
}
// The version of the field "accessRows". A tool before this version made a
// binding without it.
static void stateAccessFormat(const Options &Opt, const std::string &Name,
                              O &Binding) {
  const auto *Sides = Binding.getArray("effects");
  if (!Sides || llvm::none_of(*Sides, [](const V &Side) {
        const auto *Program = Side.getAsObject();
        return Program && Program->get("accessRows");
      }))
    return;
  constexpr StringLiteral Format = "AccessRows/v1";
  if (Opt.replay) {
    auto Saved = load(Opt.out / Name);
    require(obj(Saved).getString("accessFormat") == Format,
            "the evidence is from another version of gmir, with a different "
            "form of the memory accesses: make the evidence again");
  }
  Binding["accessFormat"] = Format;
}
// Lean checked a counterexample, but its text has an unexpected form. The claim
// stays open, and the other claims of the run keep their verdicts.
constexpr StringLiteral NoWitness = "the counterexample cannot be shown: ";
// The reason of an unresolved claim. A checked counterexample stays one with
// more time, so its reason is first. Then a time limit is the cause if it ended
// one attempt or more, because a larger limit can change the answer.
std::string searchReason(const A &Failures, StringRef Otherwise) {
  std::string Limit;
  for (const auto &Failure : Failures) {
    auto Response = obj(Failure).getString("response").value_or("");
    auto Detail = Response.split(NoWitness).second.split('\n').first;
    if (!Detail.empty())
      return (NoWitness + Detail).str();
    if (obj(Failure).getBoolean("timeout").value_or(false) &&
        Limit != LeanLimit)
      Limit = (Response == BindLimit ? BindLimit : LeanLimit).str();
  }
  return Limit.empty() ? Otherwise.str() : Limit;
}
// Earlier versions gave UNKNOWN if the solver was missing. Such evidence has no
// answer for the claim, so replay does not accept or reject it.
static void requireSearch(StringRef Reason) {
  if (Reason.contains("solver cadical not found at "))
    stopReplay("the run that made this evidence did not find the solver "
               "cadical: make the evidence again");
}
// A reason that depends on the run of a search and not on the claim.
static bool isSearchReason(StringRef Reason) {
  return Reason.consume_front(NoWitness) && !Reason.empty() &&
         !Reason.contains('\n');
}
// A reason of the verdict TIMEOUT for a claim.
static bool isTimeReason(StringRef Reason) {
  return Reason == LeanLimit || Reason == BindLimit;
}
// The verdict of a claim without a proof and without a counterexample.
static StringRef openStatus(StringRef Reason) {
  return isTimeReason(Reason) ? "TIMEOUT" : "UNKNOWN";
}
static bool isOpen(StringRef Status) {
  return Status == "UNKNOWN" || Status == "TIMEOUT";
}
// A list that a checked claim printed after this key.
static std::optional<A> printedList(StringRef Response, StringRef Key) {
  auto Value = json::parse(Response.split(Key).second.split('\n').first);
  if (!Value) {
    llvm::consumeError(Value.takeError());
    return std::nullopt;
  }
  if (auto *List = Value->getAsArray())
    return std::move(*List);
  return std::nullopt;
}
// The query of a claim uses the module GMIR.Separate. A line of this
// form before the claim selects what the call does, see `Mode` there.
constexpr StringLiteral SetMode = "run_cmd GMIR.Separate.";
static std::pair<StringRef, StringRef> splitImports(StringRef Claim) {
  auto Rest = Claim;
  while (Rest.starts_with("import "))
    Rest = Rest.split('\n').second;
  return {Claim.drop_back(Rest.size()), Rest};
}
static bool hasQuery(StringRef Claim) {
  return splitImports(Claim).second.contains("GMIR.Separate");
}
static std::string insertMode(StringRef Claim, const Twine &Mode) {
  auto [Imports, Body] = splitImports(Claim);
  return (Imports + SetMode + Mode + Body).str();
}
// A model is the size of its query and the bits of its free variables.
static bool isModel(StringRef Text) {
  auto [Size, Bits] = Text.split(' ');
  return !Size.empty() && llvm::all_of(Size, isDigit) &&
         Bits.consume_front("0x") && !Bits.empty() &&
         llvm::all_of(Bits, [](char C) { return isHexDigit(C); });
}
// The last model that a search printed. The time limit can cut the last line.
static std::string lastModel(StringRef Response) {
  std::string Model;
  while (Response.contains('\n')) {
    auto [Line, Rest] = Response.split('\n');
    if (Line.consume_front("MODEL ") && isModel(Line))
      Model = Line.str();
    Response = Rest;
  }
  return Model;
}
// Put the model of the saved claim into the claim that replay generates. The
// caller compares the two texts, and the kernel checks the claim again. Replay
// makes no search, so a query without a model gives an empty claim.
static std::string restoreModel(std::string Claim, StringRef Saved) {
  if (!hasQuery(Claim))
    return Claim;
  auto Line = splitImports(Saved).second.split('\n').first;
  if (Line.consume_front(SetMode) && Line.consume_front("record ") &&
      isModel(Line))
    return insertMode(Claim, "record " + Line + "\n");
  return {};
}
// The last alternative of a proof evaluates both sides with a large limit. That
// can take much time, and most often it fails. If the same evaluation fails
// before a small limit, the large limit does not change the answer. Otherwise
// these lines in the first attempt leave the goal open and print a mark, so
// that the search for a counterexample comes before the complete proof. They
// change a tactic and no statement. They come after the first line below the
// imports, also in saved evidence.
constexpr StringLiteral LongStep = "(within 400 rfl)";
constexpr StringLiteral LongStepMark = "LONG_STEP";
constexpr StringLiteral DeferLongStep = R"(open Lean Elab Tactic in
local elab_rules : tactic | `(tactic| within 400 rfl) => do
  try evalTactic (← `(tactic| within 2 rfl))
  catch e =>
    unless (← e.toMessageData.toString) == "the limit of this step" do throw e
    IO.println "LONG_STEP"
)";
// The bridge does not accept a larger claim.
constexpr size_t ClaimLimit = 262144;
static bool hasLongStep(StringRef Claim) {
  return Claim.contains(LongStep) && !hasQuery(Claim) &&
         splitImports(Claim).second.starts_with("open ") &&
         Claim.size() + DeferLongStep.size() <= ClaimLimit;
}
static std::string deferLongStep(StringRef Claim) {
  auto [Open, Body] = splitImports(Claim).second.split('\n');
  auto Start = Claim.drop_back(Body.size());
  return (Start + DeferLongStep + Body).str();
}
// Replay generates the attempt that Lean accepted. The caller compares the two
// texts.
static std::string restoreProof(std::string Claim, StringRef Saved) {
  if (hasLongStep(Claim) &&
      splitImports(Saved).second.split('\n').second.starts_with(DeferLongStep))
    return deferLongStep(Claim);
  return Claim;
}
// The attempts for one claim, in this order. LongProof runs only if Proof
// failed and the long step can change its answer.
enum class Attempt { Proof, Refutation, Cycle, LongProof, AssumedProof };
// The values of the field "witnessSearch".
constexpr StringLiteral LeastWitness = "least";
constexpr StringLiteral OpenSearch = "not proved least: ";
constexpr StringLiteral SearchLimits[] = {"time limit", "query limit",
                                          "conflict limit", "solver failure"};
static std::string searchState(StringRef Response, bool Timeout) {
  auto State = Response.rsplit("SEARCH ").second.split('\n').first;
  if (State == "least")
    return LeastWitness.str();
  return (OpenSearch + SearchLimits[State == "queries"     ? 1
                                    : State == "conflicts" ? 2
                                    : Timeout              ? 0
                                                           : 3])
      .str();
}
// Name the limit of the search in a row with a witness. Replay makes no search,
// so it takes the recorded value and can only check its form.
static void addSearch(O &Row, StringRef Claim, StringRef Search,
                      const O *Saved) {
  if (!Saved) {
    if (!Search.empty())
      Row["witnessSearch"] = Search.str();
    return;
  }
  if (!hasQuery(Claim) && !Saved->get("witnessSearch"))
    return;
  auto Text = str(*Saved, "witnessSearch");
  StringRef Limit = Text;
  require(Limit == LeastWitness || (Limit.consume_front(OpenSearch) &&
                                    llvm::is_contained(SearchLimits, Limit)),
          "invalid search state of a witness");
  Row["witnessSearch"] = Text;
}
static O openWitness(const Twine &Why) {
  return O{{"refutation", true},
           {"timeout", false},
           {"response", (NoWitness + Why).str()}};
}
// Why the text of a checked counterexample of two functions has an unexpected
// form, or an empty string.
static std::string printedProblem(StringRef Response, bool Ends, bool Cycles,
                                  bool Lane, bool Choices) {
  auto Witness = printedList(Response, "WITNESS ");
  if (!Witness || Witness->size() != 2)
    return "no witness";
  auto IsPair = [](const V &Value) {
    const auto *Pair = Value.getAsArray();
    return Pair && Pair->size() == 2;
  };
  auto HasEnd = [](const V &Value) {
    const auto *End = Value.getAsArray();
    return End && !End->empty();
  };
  if (Ends) {
    auto Sides = printedList(Response, "ENDS ");
    if (!Sides || Sides->size() != 2)
      return "no program ends";
    if (Cycles) {
      auto Trace = printedList(Response, "CYCLE ");
      if (!Trace || Trace->size() != 2)
        return "no cycle";
      for (unsigned Side : {0u, 1u}) {
        if ((*Sides)[Side] != "diverges")
          continue;
        const auto *End = (*Trace)[Side].getAsArray();
        if (!IsPair((*Trace)[Side]) ||
            (*End)[1].getAsInteger().value_or(0) <= 0)
          return "invalid period";
      }
    }
  } else if (Lane) {
    uint64_t Index;
    if (Response.split("LANE ").second.split('\n').first.getAsInteger(10,
                                                                      Index))
      return "no lane";
  } else if (Choices && (!IsPair((*Witness)[1]) ||
                         !llvm::all_of(*(*Witness)[1].getAsArray(), HasEnd))) {
    return "no program ends";
  }
  return {};
}
struct Session {
  Options opt;
  // True if this session needed the library check and has its success.
  // Function workers start only then, so no worker makes the check or uses the
  // store, and the three fields below do not change in a worker.
  bool audited = false;
  // The real library checks of this command, and the key of each success that
  // it took from the store.
  unsigned LibraryRuns = 0;
  O StoredChecks;
  void (*ReplayError)(StringRef) = nullptr;
  V identity = nullptr;
  std::string Function, Manifest;
  ModuleCache Modules;
  // The facts of the current pair.
  IRFacts Facts;
  void bindModel() {
    if (identity == V(nullptr))
      identity = model(opt);
    auto Model = bytes(identity) + "\n";
    require(!opt.replay || !isOtherRevision(opt, Model),
            "the evidence is from another revision of lean-gmir: make the "
            "evidence again");
    artifact(opt, "model.json", Model);
  }
  Strings bridge = {"python3", "-I", "-S",
                    (opt.root / "mir-infra/lean_bridge.py").string()};
  enum class KernelResult { Checked, Rejected, Timeout };
  // The bridge gives this status if it cannot start `lake`.
  static constexpr int NotStarted = 125;
  static constexpr StringLiteral NoStart = "Lean did not start: ";
  static std::string startError(int Status, StringRef Response) {
    auto Program = Response.split("lean-gmir: cannot start ").second;
    if (Status == NotStarted && !Program.empty())
      return (NoStart + Program.split('\n').first).str();
    return (NoStart + "exit status " + Twine(Status) +
            " of lake env lean --version, and standard error has the cause")
        .str();
  }
  // The cause if Lean did not start. `lake` without a toolchain has the exit
  // status of a refused claim. But Lean names the file in each message about a
  // claim, so ask for the version if there is no such message.
  std::string missingLean(int Status, StringRef Response) {
    if (Status == NotStarted)
      return startError(Status, Response);
    if ((Status != 1 && Status != 2) || Response.contains(".lean:"))
      return {};
    auto Args = bridge;
    Args.push_back("version");
    auto Output = opt.tmp / "version";
    std::string Error;
    Status = runCommand(Args, Output, {}, 150, {}, Error);
    return Status ? startError(Status, readFile(Output.native()))
                  : std::string();
  }
  // Lean and `requireSolver` give this text if the solver did not start.
  static constexpr StringLiteral NoSolver = "solver cadical did not start: ";
  // Why the last Lean process ended before it could decide the claim.
  std::string Unfinished;
  static constexpr StringLiteral LostLibrary =
      "Lean cannot load the library, or another process builds it: ";
  std::string unfinished(int Status, StringRef Response) {
    if (auto Cause = missingLean(Status, Response); !Cause.empty())
      return Cause;
    auto Solver = Response.split(NoSolver).second.split('\n').first;
    if (Status && !Solver.empty())
      return (NoSolver + Solver).str();
    // Lean exits with 1 if it refuses a claim, and the bridge exits with 2 if
    // it does not accept the text. Each other status shows a process that
    // stopped.
    if (Status > 2)
      return "Lean stopped with exit status " + std::to_string(Status);
    // Lake removes the file of a module before it compiles the module again.
    // Lean then reports the import, which is the first line of each claim.
    auto Message =
        Response.split('\n').first.split(".lean:1:0: error: ").second;
    if (Status && (Message.starts_with("object file '") ||
                   Message.starts_with("failed to read file '")))
      return (LostLibrary + Message).str();
    return {};
  }
  // Start Lean one time. `Unfinished` tells if Lean had no answer.
  KernelResult askLean(const std::string &Source, std::string &Result,
                       bool Total, unsigned Seconds) {
    auto args = bridge;
    args.push_back("kernel");
    args.push_back(std::to_string(Seconds));
    auto path = opt.tmp / "task.lean";
    fs::remove(path);
    save(path, Source);
    auto log = opt.tmp / "response";
    // The bridge ends Lean at the limit. The second limit ends the bridge.
    std::string Error;
    int Status = runCommand(args, log, path, Seconds + 30, {}, Error);
    bool Expired = isExpired(Status, Error);
    require(Status >= 0 || Expired,
            describeCrash(args.front(), Status, Error, Seconds + 30));
    Result = readFile(log.native());
    Unfinished = Status == 124 || Expired
                     ? "time limit of " + std::to_string(Seconds) +
                           " seconds of a Lean process: increase it with "
                           "--lean-seconds"
                     : unfinished(Status, Result);
    if (Status == 124 || Expired)
      return KernelResult::Timeout;
    if (Status || !StringRef(Result).ends_with(Total ? "TOTAL_KERNEL_CHECKED\n"
                                                     : "KERNEL_CHECKED\n"))
      return KernelResult::Rejected;
    return KernelResult::Checked;
  }
  // The diagnostic if a program did not start, or if Lean could not load its
  // library. This is an error of the installation and no answer for a claim.
  StringRef installationError() const {
    StringRef Cause = Unfinished;
    return Cause.starts_with(NoStart)       ? "LEAN_START"
           : Cause.starts_with(NoSolver)    ? "SOLVER_START"
           : Cause.starts_with(LostLibrary) ? "LEAN_LIBRARY"
                                            : "";
  }
  void requireInstallation() const {
    auto Code = installationError();
    if (Code.empty())
      return;
    Diagnostic("proof", Code.str(), opt.source.native()).emit(Unfinished);
    std::exit(2);
  }
  // Look for the solver one time, before the first new claim. A proof does not
  // need it, but a batch must not lose its answers at a later claim. If Lean
  // does not start, the claim reports it.
  void requireSolver() {
    if (std::exchange(SolverChecked, true))
      return;
    auto Args = bridge;
    Args.push_back("solver");
    auto Output = opt.tmp / "solver";
    std::string Error;
    if (runCommand(Args, Output, {}, 150, {}, Error) != NotStarted)
      return;
    auto Text = readFile(Output.native());
    Unfinished = (NoSolver + StringRef(Text)
                                 .split("lean-gmir: cannot start ")
                                 .second.split('\n')
                                 .first)
                     .str();
    requireInstallation();
  }
  bool SolverChecked = false;
  // The claims that Lean accepted for the current rewrite, with its responses.
  // The key has each input of the run: the model, the kind of check, the limit
  // and the complete text. Only the replay that this process makes of its own
  // certificate reads them, see replayOwn. They are in no file, so a process
  // has only its own answers and those of its parent before the fork. Empty for
  // the other commands and with --no-cache.
  using ClaimKey = std::tuple<std::string, bool, unsigned, std::string>;
  std::optional<std::map<ClaimKey, std::string>> Accepted;
  bool IsOwnReplay = false;
  ClaimKey claimKey(const std::string &Source, bool Total,
                    unsigned Seconds) const {
    return {sha(bytes(identity)), Total, Seconds, Source};
  }
  // Check a new claim.
  KernelResult kernel(const std::string &Source, std::string &Result,
                      bool Total, unsigned Seconds) {
    requireSolver();
    auto Check = askLean(Source, Result, Total, Seconds);
    requireInstallation();
    if (Accepted && Check == KernelResult::Checked)
      Accepted->try_emplace(claimKey(Source, Total, Seconds), Result);
    return Check;
  }
  // Tell if the complete proof can succeed after its first attempt failed. An
  // attempt that did not end has no mark, so its answer is not known.
  bool needsLongStep(StringRef Response, bool Timeout) const {
    return Timeout || !Unfinished.empty() || Response.contains(LongStepMark);
  }
  // Replace the short attempt in place when its complete proof fails.
  // Return true if this timeout rules out an assumed proof.
  bool addFailure(A &Failures, std::optional<unsigned> &Deferred, Attempt Step,
                  bool Short, KernelResult Result,
                  const std::string &Response) const {
    bool Timeout = Result == KernelResult::Timeout;
    bool Defer = Short && needsLongStep(Response, Timeout);
    if (Defer)
      Deferred = Failures.size();
    bool Negative = Step == Attempt::Refutation || Step == Attempt::Cycle;
    O Failure{
        {"refutation", Negative}, {"timeout", Timeout}, {"response", Response}};
    if (Step == Attempt::LongProof)
      Failures[*Deferred] = std::move(Failure);
    else
      Failures.push_back(std::move(Failure));
    return Timeout && !Defer;
  }
  // Check a recorded claim. Only an answer of Lean can reject the evidence. The
  // claim was made again from the source and compared with the certificate. If
  // Lean accepted this text a moment ago, a second run has the same answer.
  KernelResult replayClaim(const std::string &Claim, std::string &Result,
                           bool Total, unsigned Seconds) {
    if (IsOwnReplay && Accepted) {
      auto It = Accepted->find(claimKey(Claim, Total, Seconds));
      if (It != Accepted->end()) {
        Result = It->second;
        Unfinished.clear();
        return KernelResult::Checked;
      }
    }
    auto Check = askLean(Claim, Result, Total, Seconds);
    if (!Unfinished.empty())
      stopReplay(Unfinished);
    return Check;
  }
  // Check a claim. If it has a query, one process searches for the model, and
  // a second one checks the claim with the last model that the first one
  // printed. So a counterexample stays if the time limit ends the search.
  // `Claim` then contains the model, and `Search` has the state of the search.
  KernelResult solve(std::string &Claim, std::string &Result,
                     std::string &Search, bool Total, unsigned Seconds) {
    Search.clear();
    if (!hasQuery(Claim))
      return kernel(Claim, Result, Total, Seconds);
    auto Limit = opt.WitnessQueries
                     ? "(some " + std::to_string(*opt.WitnessQueries) + ")"
                     : std::string("none");
    auto Check = kernel(insertMode(Claim, "propose " + Limit + "\n"), Result,
                        Total, Seconds);
    auto Model = lastModel(Result);
    if (Model.empty())
      return Check;
    Search = searchState(Result, Check == KernelResult::Timeout);
    Claim = insertMode(Claim, "record " + Model + "\n");
    return kernel(Claim, Result, Total, Seconds);
  }
  // Solve for one lane, its input and its choice. The claim then checks the
  // lane against every source choice. A failed query leaves the witness empty.
  // Record a timeout in `Failures`.
  A laneWitness(const A &Pairs, A &Failures, std::string &Search) {
    std::string Response, Query = laneQuery(Pairs);
    bool Timeout = solve(Query, Response, Search, false, opt.LeanSeconds) ==
                   KernelResult::Timeout;
    auto Witness = json::parse(
        StringRef(Response).split("LANE ").second.split('\n').first);
    if (Witness && Witness->getAsArray())
      return std::move(*Witness->getAsArray());
    llvm::consumeError(Witness.takeError());
    if (Timeout)
      Failures.push_back(
          O{{"refutation", true}, {"timeout", true}, {"response", Response}});
    return {};
  }
  void audit(bool Replay) {
    if (audited)
      return;
    auto Limit = [&](int Status, StringRef Step, unsigned Seconds,
                     const fs::path &Output) {
      auto Cause = missingLean(Status, readFile(Output.native()));
      if (!Cause.empty() && Replay)
        stopReplay(Cause);
      require(Cause.empty(), Cause);
      if (Status == 124 && Replay)
        stopReplay(stepLimit(Step, Seconds));
      require(Status != 124, stepLimit(Step, Seconds));
    };
    bool Parallel = functionJobs() > 1;
    LibraryStore Store(opt);
    auto Find = [&](LibraryStore::Kind Kind) {
      auto Key = Store.find(Kind);
      if (!Key.empty())
        StoredChecks[LibraryStore::name(Kind)] = Key;
      return !Key.empty();
    };
    // Make a real check. Without a key, the bridge makes it, and nothing can be
    // stored. The bridge ends a check at the limit, and the second limit ends
    // the bridge. Return true if the programs of the key made the check.
    auto Check = [&](LibraryStore::Kind Kind, StringRef Step,
                     unsigned Seconds) {
      auto Name = LibraryStore::name(Kind);
      auto Output = opt.tmp / ("check-" + Name).str();
      auto Status = Store.run(Kind, Output, Seconds);
      bool Keyed = Status.has_value();
      if (!Keyed) {
        auto Args = bridge;
        Args.push_back(Name.str());
        Status = execute(Args, Output, {}, Seconds + 50);
      }
      Limit(*Status, ("the " + Step).str(), Seconds, Output);
      require(*Status == 0, Step + " failed");
      return Keyed;
    };
    auto Trust = [&] {
      return Check(LibraryStore::Trust, "model trust check", 120);
    };
    // Each process takes the two locks in this order.
    bool NeedsLibrary = !Find(LibraryStore::Library);
    bool NeedsTrust = !Find(LibraryStore::Trust);
    // Both checks read the same library. Report a library failure first
    // and wait for both checks before letting a proof use the result. The child
    // has no lock and stores nothing. It only tells how it made the check.
    auto Dir = opt.tmp / "trust-worker";
    pid_t Child =
        NeedsLibrary && NeedsTrust && Parallel ? startWorker(Dir) : -1;
    if (!Child) {
      opt.tmp = Dir;
      if (Trust())
        save(Dir / "keyed", "");
      ::_exit(0);
    }
    if (NeedsLibrary) {
      bool Keyed = Check(LibraryStore::Library, "library check", 1800);
      ++LibraryRuns;
      // This success does not depend on the trust check.
      if (Keyed)
        Store.keep(LibraryStore::Library);
    }
    bool TrustKeyed = false;
    if (Child > 0) {
      finishWorker("trust worker stopped");
      TrustKeyed = fs::exists(Dir / "keyed");
      fs::remove_all(Dir);
    } else if (NeedsTrust) {
      TrustKeyed = Trust();
    }
    if (TrustKeyed)
      Store.keep(LibraryStore::Trust);
    audited = true;
  }
  // Add the checks of this command to its output.
  void addChecks(O &Output) const {
    Output["libraryChecks"] = LibraryRuns;
    if (!StoredChecks.empty())
      Output["storedChecks"] = O(StoredChecks);
  }
  // Add the checks to a report of the evidence. A replay makes its own checks,
  // so it keeps the entry of the run that made the evidence. The entry is not a
  // reason to accept something, but it must have a form that a run can write.
  void recordChecks(O &Report, const Options &Opt) const {
    if (!Opt.replay)
      return addChecks(Report);
    Report["libraryChecks"] = unsigned(audited);
    auto Saved = parse(readFile((Opt.out / "report.json").native()), true, 264);
    if (!obj(Saved).get("storedChecks"))
      return;
    const auto &Stored = object(obj(Saved), "storedChecks");
    require(audited && !Stored.empty() &&
                llvm::all_of(Stored,
                             [](const auto &Item) {
                               StringRef Name = Item.first;
                               auto Key = Item.second.getAsString();
                               return (Name == "library" || Name == "trust") &&
                                      Key && Key->size() == 64 &&
                                      llvm::all_of(*Key, isHexDigit);
                             }),
            "invalid stored library check");
    Report["libraryChecks"] = unsigned(!Stored.get("library"));
    Report["storedChecks"] = O(Stored);
  }
  V SavedReport = nullptr;
  const O &savedEntry(const O &Binding, bool Reverse, bool Local) {
    if (SavedReport == V(nullptr))
      SavedReport = load(opt.out / "report.json");
    const auto &Runs = array(obj(SavedReport), "runs");
    require(Runs.size() == 1, "expected one replay run");
    const auto &Functions = object(obj(Runs[0]), "functions");
    const auto *Entry = &object(Functions, Function);
    if (Reverse) {
      Entry = &object(*Entry, "reverse");
    } else if (Local && Binding.get("region")) {
      unsigned Index = num(Binding, "region");
      const auto &Regions = array(*Entry, "regions");
      // Projection can omit regions without a DAG, leaving gaps in the IDs.
      auto It =
          llvm::lower_bound(Regions, Index, [](const V &Region, unsigned ID) {
            return num(obj(Region), "id") < ID;
          });
      require(It != Regions.end() && num(obj(*It), "id") == Index,
              "missing replay region");
      Entry = &obj(*It);
    } else if (Local) {
      Entry = &object(*Entry, "valueSlice");
    }
    return *Entry;
  }
  static std::string rangedNames(const O &Binding) {
    std::string Names;
    for (const auto &Name : array(Binding, "ranged"))
      Names += (" " + *Name.getAsString()).str();
    return Names;
  }
  // The search for a counterexample gave this error.
  static bool searchError(const A &Failures, StringRef Error) {
    return llvm::any_of(Failures, [&](const V &Failure) {
      return obj(Failure).getBoolean("refutation").value_or(false) &&
             obj(Failure)
                 .getString("response")
                 .value_or("")
                 .contains(("error: " + Error).str());
    });
  }
  // The sign of a zero result with nsz is in the reason only if the search
  // ended without an entry or at its own limit. A replay has no search, so it
  // accepts each of these reasons.
  static std::string signReason(const O &Binding, bool Limit) {
    std::string Reason =
        Limit ? "no proof, and the search stopped at a limit and found no "
                "counterexample that is independent of the sign of a zero "
                "result with nsz:"
              : "no proof, and the search found no counterexample that is "
                "independent of the sign of a zero result with nsz:";
    for (const auto &Name : freeResultSigns(Binding))
      Reason += (" " + *Name.getAsString()).str();
    return Reason;
  }
  // The object that the counterexample states: its first address and the
  // address after its end.
  static O witnessObject(const O &Binding, StringRef Response) {
    auto Bounds =
        json::parse(Response.split("OBJECT ").second.split('\n').first);
    require(bool(Bounds) && arr(*Bounds).size() == 2, "object of the witness");
    unsigned Root = num(object(Binding, "object"), "root");
    const auto &Entries = array(Binding, "entry");
    auto Entry = llvm::find_if(
        Entries, [&](const V &E) { return integer(arr(E)[1]) == Root; });
    require(Entry != Entries.end(), "object without a pointer");
    return O{{"pointer", arr(*Entry)[0]},
             {"start", arr(*Bounds)[0]},
             {"end", arr(*Bounds)[1]}};
  }
  static bool isOpenReason(StringRef Reason, StringRef Otherwise,
                           const O &Binding) {
    return Reason == Otherwise ||
           (Otherwise == Undischarged && !freeResultSigns(Binding).empty() &&
            (Reason == signReason(Binding, false) ||
             Reason == signReason(Binding, true)));
  }
  static std::string undischarged(const O &Binding) {
    if (Binding.get("ranged"))
      return "no proof that includes a range proof for the operands, and no "
             "counterexample with operands in the range:" +
             rangedNames(Binding);
    if (const auto *Free = Binding.getArray("freeOrder")) {
      std::string Reason = "no proof for one order of the steps, and no "
                           "counterexample because the order is free:";
      for (const auto &Name : *Free)
        Reason += (" " + *Name.getAsString()).str();
      return Reason;
    }
    if (const auto *Atomics = Binding.getObject("atomics"))
      if (const auto *Open = Atomics->getArray("open")) {
        std::string Reason = "no proof, and no counterexample because the "
                             "value that an atomic operation writes is not "
                             "known:";
        for (const auto &Name : *Open)
          Reason += (" " + *Name.getAsString()).str();
        return Reason;
      }
    if (Binding.get("openRanges"))
      return "no proof, and no counterexample because equal ranges have two "
             "rules: G_MEMCPY_INLINE";
    if (const auto *Sites = Binding.getArray("approximate"))
      return "no proof, and no counterexample because the result of an "
             "approximate operation is not known: " +
             Sites->front().getAsString()->str();
    if (isLicensed(Binding))
      if (auto Reason = licenceReason(Binding); !Reason.empty())
        return Reason;
    if (hasPickedParts(Binding))
      return "no proof, and no counterexample because the search has no rule "
             "for an arbitrary value together with a memory access: "
             "G_IMPLICIT_DEF";
    if (hasOpenParts(Binding))
      return "no proof, and no counterexample because the search has no rule "
             "for a split access with undefined high bits: G_ANYEXT, or a load "
             "that is smaller than its result";
    const auto *Object = Binding.getObject("object");
    bool Flagged = Object && !arr(array(*Object, "inbounds")[1]).empty();
    std::string NoProof = "no proof";
    if (Flagged)
      NoProof += " that the old side always accesses the bytes up to the "
                 "address of a new G_PTR_ADD with inbounds";
    // The query has no answer for a larger object.
    if (uint64_t Needs = Object ? integer(array(*Object, "needs")[0]) : 0;
        Needs >= ObjectLimit)
      return (NoProof +
              ", and no counterexample because the search accepts only objects "
              "with less than " +
              Twine(ObjectLimit) +
              " bytes, and the flags with inbounds and the old accesses need " +
              Twine(Needs) + " bytes")
          .str();
    if (readsBlocks(Binding) && readsMoreBytes(Binding))
      return "no proof, and no counterexample in which the new side can read "
             "the aligned block of a load: AMDGPU can read more bytes than the "
             "old side reads";
    if (Flagged)
      return NoProof + ", and no counterexample in which each flag of the new "
                       "side holds";
    if (!hiddenSpaces(Binding).empty())
      return "no proof, and no counterexample because the final private memory "
             "of a kernel or a shader is not an observation";
    if (!Binding.get("opaque"))
      return Undischarged.str();
    std::string Reason = "no proof, and no counterexample because the value of "
                         "an operation is not known:";
    for (const auto &Name : array(Binding, "opaque"))
      Reason += (" " + *Name.getAsString()).str();
    return Reason;
  }
  // A region has its own inputs and results. A fact of the function does not
  // apply to them.
  static bool isRegion(const O &Binding, bool Local) {
    return Local && Binding.get("region");
  }
  std::string openReason(const O &Binding, bool Reverse, bool Local) const {
    if (!Facts.Machine.empty())
      return "no proof and no counterexample, because the two sides do not "
             "have the same machine: " +
             llvm::join(Facts.Machine, ", ");
    if (isRegion(Binding, Local))
      return undischarged(Binding);
    if (auto Uses = Binding.getString("undefinedUses"))
      return undefinedReason(*Uses);
    if (opt.Total && Binding.get("ranged"))
      return "no proof of the total conclusion, which has no range proof for "
             "the operands, and no counterexample with operands in the range:" +
             rangedNames(Binding);
    if (auto Gap = Facts.proofGap(Reverse); !Gap.empty())
      return Gap;
    if (auto Gap = Facts.refutationGap(Binding, opt.Total, Reverse);
        !Gap.empty())
      return "no proof, and no counterexample because the tool does not use a "
             "fact of the LLVM IR: " +
             Gap;
    if (const auto *Stated = Facts.statedFacts(Binding, opt.Total, Reverse))
      return "no proof, and no counterexample in which the old side keeps a "
             "fact of the LLVM IR: " +
             llvm::join(Stated->Names, ", ");
    // Without a place for the premise about null, the fact is open. For
    // example, the claim reads a register of 128 bits.
    if (Facts.hasPointers() &&
        !(Binding.get("notNull") && statesResultFacts(Binding)))
      return "no proof, and no counterexample because the tool does not use a "
             "fact of the LLVM IR: " +
             Facts.pointerNames();
    if (Facts.hasPointers())
      return "no proof, and no counterexample with only pointers that are not "
             "null: " +
             Facts.pointerNames();
    return undischarged(Binding);
  }
  // The proof can use a rewrite that a flag of the old side permits. Then the
  // answer names each such flag, and it is not PROVED.
  static bool recordLicence(O &Row, const O &Binding) {
    auto Flags = licenceFlags(Binding);
    if (Flags.empty())
      return false;
    Row["licence"] = O{{"flags", std::move(Flags)}};
    return true;
  }
  // An unsuccessful search has no theorem to recheck. Keep its diagnostic
  // only for the same unresolved obligation. All other fields, including
  // the binding, are regenerated and compared with the complete report.
  std::string unresolvedReason(const O &Binding, bool Reverse, bool Local) {
    const auto *Entry = &savedEntry(Binding, Reverse, Local);
    StringRef Key = Entry->get("forwardStatus") ? "forwardStatus" : "status";
    auto Status = Entry->getString(Key).value_or("");
    require(isOpen(Status) && !Entry->get("claim"), "missing recorded claim");
    auto Reason = str(*Entry, "reason");
    requireSearch(Reason);
    require(Status == openStatus(Reason) && Reason != BindLimit &&
                (Status == "TIMEOUT" || isSearchReason(Reason) ||
                 isOpenReason(Reason, openReason(Binding, Reverse, Local),
                              Binding)),
            "invalid unresolved proof diagnostic");
    return Reason;
  }
  // If the readings of an undefined value differ, a proof and a counterexample
  // have different program pairs (bindGMIR).
  std::string prove(const O &Binding, O &Row, unsigned I, bool Reverse = false,
                    bool Local = false) {
    auto Conclusions = Binding.getString("conclusions");
    if (!Conclusions || Local)
      return proveOne(Binding, Row, I, Reverse, Local, std::nullopt, Binding,
                      {});
    bool Open =
        opt.replay && !fs::exists(opt.out / ((Reverse ? "reverse-" : "claim-") +
                                             std::to_string(I) + ".lean"));
    Row["undefinedUses"] = O{{"value", field(Binding, "undefinedUses")},
                             {"equalFunctions", *Conclusions == "equal"}};
    const auto *Refutation = Binding.getObject("refutation");
    if (Open || !Refutation)
      return proveOne(Binding, Row, I, Reverse, Local,
                      *Conclusions == "refutation", Binding, {});
    A Failures;
    auto Status = proveOne(Binding, Row, I, Reverse, Local, false, Binding, {},
                           &Failures);
    if (!Status.empty())
      return Status;
    return proveOne(*Refutation, Row, I, Reverse, Local, true, Binding,
                    std::move(Failures));
  }
  // \p Only selects the proof (false) or the counterexample (true). \p Whole
  // has the reason of an open claim. With \p Rest, an open claim has no answer
  // yet, and the function returns the attempts in it.
  std::string proveOne(const O &binding, O &row, unsigned i, bool reverse,
                       bool local, std::optional<bool> Only, const O &Whole,
                       A Failures, A *Rest = nullptr) {
    auto name = std::string(local     ? "local-"
                            : reverse ? "reverse-"
                                      : "claim-") +
                std::to_string(i);
    if (local && binding.get("region"))
      name += "-" + std::to_string(num(binding, "region"));
    name += ".lean";
    Diagnostic Proof("proof", "LEAN_BRIDGE",
                     (opt.replay ? opt.out : opt.source).native());
    Proof.Fields["function"] = Function;
    Proof.Fields["pair"] = i;
    Proof.Fields["claim"] = name;
    bool recorded = opt.replay && fs::exists(opt.out / name);
    auto expected =
        recorded ? readFile((opt.out / name).native()) : std::string();
    bool Specialized = binding.getString("frexp") == "source-specialization";
    if (reverse && binding.get("sourceNumberChoices")) {
      require(!recorded, "cannot replay a specialized target minnum");
      row["reason"] = "unconstrained target minnum results";
      return "UNKNOWN";
    }
    if (const auto *Free = binding.getArray("freeOrder"); Free && reverse) {
      require(!recorded, "cannot replay a selected order of the new side");
      row["reason"] =
          "unconstrained order of " + Free->front().getAsString()->str();
      return "UNKNOWN";
    }
    // The reverse direction has G_MEMCPY_INLINE on the new side. No single rule
    // for equal ranges is safe there.
    if (binding.get("openRanges") && reverse) {
      require(!recorded, "cannot replay a selected rule of the new side");
      row["reason"] = "unconstrained equal ranges of G_MEMCPY_INLINE";
      return "UNKNOWN";
    }
    if (const auto *Sites = binding.getArray("approximate"); Sites && reverse) {
      require(!recorded, "cannot replay an approximate operation of the old "
                         "side");
      row["reason"] = "unconstrained result of " +
                      Sites->front().getAsString()->str() + " on the old side";
      return "UNKNOWN";
    }
    if (Specialized && reverse) {
      require(!recorded, "cannot replay a specialized target frexp");
      row["reason"] = "unconstrained target frexp results";
      return "UNKNOWN";
    }
    auto *Dag = binding.getObject("dag");
    bool Store = Dag && Dag->getString("model") == "storeInterleave";
    bool Registers = Dag && Dag->getString("model") == "registerBytes";
    bool Branch = binding.getString("kind") == "Branch";
    bool CFG = binding.getArray("blocks");
    bool Total = opt.Total && !local;
    // The composition budget does not apply to independent value claims.
    unsigned Seconds =
        local ? std::max(Options::DefaultLeanSeconds, opt.LeanSeconds)
              : opt.LeanSeconds;
    bool TimedOut = false;
    bool Opaque = opaquePrograms(binding);
    if (Total) {
      row["conclusion"] = "total_on_admissible_inputs";
      A Inputs;
      for (auto [Width, Index] : entryRegisters(binding))
        Inputs.push_back(A{Width, Index});
      row["admissible"] = O{{"definedOn", std::move(Inputs)}};
    }
    if (opt.replay && !recorded) {
      Proof.Fields["code"] = "LEAN_REPLAY_REJECTED";
      auto Reason = unresolvedReason(Whole, reverse, local);
      row["reason"] = Reason;
      return openStatus(Reason).str();
    }
    // Each refutation passes these conditions.
    auto CanRefute = [&] {
      if (!isRegion(binding, local) &&
          !Facts.refutationGap(binding, Total, reverse).empty())
        return false;
      // A counterexample to one permitted source choice cannot exclude
      // the other non-finite results.
      if (Branch || Specialized ||
          (Dag && Dag->getString("model") == "neonTransfer"))
        return false;
      // The value of an operation without a given meaning is not known. So a
      // difference that depends on it is not a counterexample.
      if (Opaque)
        return false;
      // The same is true for one selected order of a reduction.
      if (binding.get("freeOrder") || binding.get("openRanges"))
        return false;
      // The model has more results than the device.
      if (binding.get("approximate"))
        return false;
      const auto *Atomics = binding.getObject("atomics");
      return !Atomics || !Atomics->get("open");
    };
    // Try the claim for each entry state first. If it has no proof and no
    // counterexample with defined live-ins, assume the entry contract.
    std::optional<O> Restricted;
    if (!Total && !local)
      Restricted = assumeEntryPolicy(binding);
    std::optional<unsigned> Deferred;
    for (auto Step : {Attempt::Proof, Attempt::Refutation, Attempt::Cycle,
                      Attempt::LongProof, Attempt::AssumedProof}) {
      bool Cycles = Step == Attempt::Cycle, Long = Step == Attempt::LongProof;
      bool Assumed = Step == Attempt::AssumedProof;
      bool Negative = Step == Attempt::Refutation || Cycles;
      if ((Cycles && (!CFG || Restricted)) || (Long && !Deferred) ||
          (Assumed && (!Restricted || TimedOut)))
        continue;
      if (Only && *Only != Negative)
        continue;
      // A proof or a counterexample is about one machine.
      if (!Facts.Machine.empty())
        break;
      if (Negative
              ? !CanRefute()
              : !isRegion(binding, local) && !Facts.proofGap(reverse).empty())
        continue;
      // The certificate for the end of the old side has no fact about a range.
      if (Total && !Negative && binding.get("ranged"))
        continue;
      const auto *Stated = Negative && !isRegion(binding, local)
                               ? Facts.statedFacts(binding, Total, reverse)
                               : nullptr;
      // The statement about ranges has no place for a fact of a result.
      if (Stated && binding.get("ranged"))
        continue;
      // A fact about the inputs, which programRefutation can state too.
      bool Pointers =
          Negative && binding.get("notNull") && statesResultFacts(binding);
      bool ConcreteWitness =
          Negative && (isFPChoiceProgram(binding) || binding.get("conditions"));
      const A *Inputs = nullptr, *Choices = nullptr;
      if (recorded && ConcreteWitness) {
        const auto &Witness =
            array(savedEntry(binding, reverse, local), "witness");
        require(Witness.size() == 2, "invalid concrete witness");
        Inputs = &arr(Witness[0]);
        Choices = savedEntry(binding, reverse, local).getArray("choices");
      }
      V TargetChoices = nullptr;
      A Assigned;
      // The rule of an interface also states the conditions of a division.
      bool TrapSearch =
          binding.getObject("reverseDag") && !binding.getObject("interface");
      auto Claim = binding.get("selected") && !Registers
                       ? selectedSource(binding, Negative, Inputs)
                   : binding.getArray("effects")
                       ? effectSource(binding, Negative, Inputs, Choices)
                   : Negative && !binding.get("ranged") &&
                           (Total || CFG || binding.getObject("slice") ||
                            TrapSearch || Stated || Pointers)
                       ? programRefutation(binding, Cycles, Total, Stated)
                   : CFG || Branch
                       ? controlSource(binding)
                       : leanSource(Assumed ? *Restricted : binding, Negative);
      if (Total && !Claim.empty())
        Claim += totalClaim(binding, Negative, Cycles);
      if (Opaque && !Claim.empty())
        Claim += opaqueClaim(binding);
      if (recorded)
        Claim = Negative ? restoreModel(std::move(Claim), expected)
                         : restoreProof(std::move(Claim), expected);
      if (Claim.empty() || (recorded && Claim != expected))
        continue;
      // Only a counterexample can state a premise about the inputs, and without
      // it an access through a null pointer has no result. If the statement has
      // no place for the premise, the claim is no counterexample.
      bool NotNull = StringRef(Claim)
                         .split("\ntheorem programVerified : ")
                         .second.split(" :=")
                         .first.contains("GMIR.EntryContract.HoldsNotNull ");
      require(Negative || !NotNull, "a proof with a premise about pointers");
      if (Negative && !isRegion(binding, local) && Facts.hasPointers() &&
          !NotNull)
        continue;
      bool Short = Step == Attempt::Proof && !recorded && hasLongStep(Claim) &&
                   CanRefute();
      if (Short)
        Claim = deferLongStep(Claim);
      // The kernel must check a counterexample against the same observations.
      if (Negative && !hiddenSpaces(binding).empty() &&
          !StringRef(Claim).contains(", hidden := ["))
        continue;
      std::string response, Search;
      auto Result = recorded ? replayClaim(Claim, response, Total, Seconds)
                             : solve(Claim, response, Search, Total, Seconds);
      if (Result != KernelResult::Checked) {
        TimedOut |=
            addFailure(Failures, Deferred, Step, Short, Result, response);
        continue;
      }
      if (ConcreteWitness && !recorded) {
        // Save a concrete theorem so strict replay checks the assignment
        // without repeating the search or depending on its order.
        Assigned = printedList(response, "WITNESS ").value_or(A{});
        Inputs = Assigned.size() == 2 ? Assigned[0].getAsArray() : nullptr;
        std::string Problem = Inputs ? "" : "no input values";
        if (Inputs && isFPChoiceProgram(binding)) {
          TargetChoices = printedList(response, "CHOICES ").value_or(A{});
          Choices = TargetChoices.getAsArray();
          Problem = floatingAssignmentProblem(binding, *Inputs, *Choices);
        } else if (Inputs &&
                   (Inputs->size() != array(binding, "entry").size() ||
                    !llvm::all_of(*Inputs, [](const V &Value) {
                      return Value.getAsUINT64().has_value();
                    }))) {
          Problem = "invalid register values";
        }
        if (!Problem.empty()) {
          Failures.push_back(openWitness(Problem));
          continue;
        }
        Claim = binding.get("conditions")
                    ? selectedSource(binding, true, Inputs)
                    : effectSource(binding, true, Inputs, Choices);
        auto Second = kernel(Claim, response, Total, Seconds);
        if (Second != KernelResult::Checked) {
          TimedOut |= Second == KernelResult::Timeout;
          Failures.push_back(O{{"refutation", true},
                               {"timeout", Second == KernelResult::Timeout},
                               {"response", response}});
          continue;
        }
        if (!StringRef(response).contains("WITNESS " + bytes(A(Assigned)) +
                                          "\n")) {
          Failures.push_back(openWitness("the second check differs"));
          continue;
        }
      }
      bool PrintsEnds = Total || CFG || Stated || Pointers ||
                        binding.getObject("slice") || TrapSearch ||
                        findsUndefinedEnd(binding);
      if (Negative && !Store && !Registers) {
        auto Problem =
            printedProblem(response, PrintsEnds, Cycles, binding.get("insert"),
                           binding.getString("profile") == "amdgpu-fp-cfg/v1" ||
                               isFPChoiceProgram(binding));
        if (!Problem.empty()) {
          Failures.push_back(openWitness(Problem));
          continue;
        }
      }
      // A launch limits the numbers of the workitem, and the claim does not.
      if (Negative && binding.get("launch")) {
        auto Printed = printedList(response, "WITNESS ").value_or(A{});
        const auto *Values =
            Printed.size() == 2 ? Printed[0].getAsArray() : nullptr;
        if (!Values || !isLaunch(binding, *Values)) {
          Failures.push_back(
              openWitness("no launch gives these numbers of the workitem"));
          continue;
        }
      }
      if (Negative && Facts.ResultBits && !isRegion(binding, local)) {
        auto Printed = printedList(response, "WITNESS ").value_or(A{});
        auto Ends = printedList(response, "ENDS ").value_or(A{});
        bool SameEnd = Ends.size() != 2 || Ends[0] == Ends[1];
        const auto *Outputs =
            Printed.size() == 2 ? Printed[1].getAsArray() : nullptr;
        // The kernel checked the difference for each choice of the old side.
        bool EachChoice = StringRef(Claim).contains(
            ("ChoiceProgram.separateBelow " + Twine(*Facts.ResultBits) + " (")
                .str());
        if (!EachChoice && SameEnd &&
            (!Outputs || !Facts.hasLowDifference(*Outputs))) {
          Failures.push_back(openWitness("the results can be equal in the " +
                                         Twine(*Facts.ResultBits) +
                                         " bits of the IR result type"));
          continue;
        }
      }
      Proof.Fields["code"] = "LEAN_AUDIT";
      audit(recorded);
      Proof.Fields["code"] =
          opt.replay ? "LEAN_REPLAY_REJECTED" : "LEAN_RESULT";
      artifact(opt, name, Claim);
      row["claim"] = name;
      row["digest"] = sha(Claim);
      if (local) {
        row["scope"] = "ValueSlice";
        row["theorem"] =
            binding.getArray("effects") ? "programVerified" : "verified";
      } else {
        row["scope"] = "Function";
        row["theorem"] = Total                ? "totalVerified"
                         : Store || Registers ? "verified"
                         : Opaque             ? "opaqueVerified"
                                              : "programVerified";
        row["basis"] = Negative ? "function-refutation" : "function-theorem";
        // A claim without the contract holds for each entry state.
        if (!Total && StringRef(Claim).contains("GMIR.EntryContract.Holds"))
          row["entryPolicy"] = EntryPolicy;
        // The statement also has a premise about the pointers.
        if (NotNull)
          row["inputPremises"] = O{{"notNull", field(binding, "notNull")}};
        if (!Total)
          row["conclusion"] =
              Negative ? "counterexample" : "behavioral_refinement";
      }
      if (Negative && (Store || Registers)) {
        row["witness"] = Store ? V(storeWitness(*Dag)) : field(*Dag, "witness");
        row["ends"] = O{{"old", "returns"}, {"new", "returns"}};
      } else if (Negative) {
        auto value =
            StringRef(response).split("WITNESS ").second.split('\n').first;
        auto w = json::parse(value);
        require(bool(w) && arr(*w).size() == 2, "witness feedback");
        row["witness"] = std::move(*w);
        if (binding.get("object")) {
          auto *Premises = row.getObject("inputPremises");
          if (!Premises) {
            row["inputPremises"] = O{};
            Premises = row.getObject("inputPremises");
          }
          (*Premises)["objects"] = A{witnessObject(binding, response)};
        }
        addSearch(row, Claim, Search,
                  recorded ? &savedEntry(binding, reverse, local) : nullptr);
        // The choices of the new side let replay skip the query.
        if (Choices)
          row["choices"] = A(*Choices);
        if (PrintsEnds) {
          auto Ends = json::parse(
              StringRef(response).split("ENDS ").second.split('\n').first);
          require(bool(Ends) && arr(*Ends).size() == 2,
                  "missing program endings");
          row["ends"] = O{{"old", arr(*Ends)[0]}, {"new", arr(*Ends)[1]}};
          if (Cycles) {
            auto Trace = json::parse(
                StringRef(response).split("CYCLE ").second.split('\n').first);
            require(bool(Trace) && arr(*Trace).size() == 2, "missing cycle");
            O Cyclic;
            for (unsigned Side = 0; Side < 2; ++Side) {
              const auto &End = arr(arr(*Trace)[Side]);
              if (arr(*Ends)[Side] == "diverges") {
                require(End.size() == 2 && integer(End[1]), "invalid period");
                Cyclic[Side ? "new" : "old"] =
                    O{{"lead", End[0]}, {"period", End[1]}};
              }
            }
            row["cycles"] = std::move(Cyclic);
          }
        } else if (binding.get("insert")) {
          uint64_t Lane;
          require(!StringRef(response)
                       .split("LANE ")
                       .second.split('\n')
                       .first.getAsInteger(10, Lane),
                  "missing scalable insert witness");
          // The V extension requires at least two 64-bit blocks.
          row["vscale"] = 2;
          row["lane"] = Lane;
          row["ends"] = O{{"old", "returns"}, {"new", "returns"}};
        } else if (binding.getString("profile") == "amdgpu-fp-cfg/v1" ||
                   isFPChoiceProgram(binding)) {
          const auto &Ends = arr(array(row, "witness")[1]);
          row["ends"] = O{{"old", arr(Ends[0])[0]}, {"new", arr(Ends[1])[0]}};
        } else if (binding.getObject("memory") || binding.get("selected")) {
          row["ends"] = O{{"old", "returns"}, {"new", "returns"}};
        }
      }
      if (Negative)
        return "REFUTED";
      if (!recordLicence(row, binding))
        return "PROVED";
      row["conclusion"] = "licensed_refinement";
      return "LICENSED";
    }
    if (Rest) {
      *Rest = std::move(Failures);
      return {};
    }
    auto Open = openReason(Whole, reverse, local);
    if (Open == Undischarged && !freeResultSigns(Whole).empty()) {
      bool Limit = searchError(Failures, "conflicts") ||
                   searchError(Failures, "paths") ||
                   searchError(Failures, "circuit size");
      if (Limit || searchError(Failures, "no separating entry"))
        Open = signReason(Whole, Limit);
    }
    auto Reason = searchReason(Failures, Open);
    auto Status = openStatus(Reason).str();
    Proof.Fields["attempts"] = std::move(Failures);
    Proof.Fields["code"] = recorded              ? "LEAN_REPLAY_REJECTED"
                           : Status == "TIMEOUT" ? "LEAN_TIMEOUT"
                                                 : "LEAN_UNDISCHARGED";
    require(!recorded, "claim rejected");
    Proof.emit(Reason);
    row["reason"] = Reason;
    return Status;
  }
  O rewriteDirection(StringRef Text, bool Reverse, const V &Saved,
                     V &Certificate, bool Explain) {
    bool Replay = Saved != V(nullptr);
    Diagnostic Context("rewrite", Replay ? "REPLAY_REJECTED" : "INVALID_INPUT",
                       opt.source.native());
    if (Replay)
      Context.OnError = ReplayError;
    Options Request = opt;
    if (Replay)
      Request.command = "replay";
    auto Binding = bindRewrite(Request, Text, Reverse);
    // Replay does not run the word solver or search the theorem catalog.
    // Accept only a typed proof selector. The regenerated proof must inhabit
    // the exact rule decoded from the source.
    bool Frozen = object(Binding, "dag").get("freeze") != nullptr;
    bool Closed = object(Binding, "dag").get("fixedDivision") ||
                  object(Binding, "dag").get("model");
    if (Replay && !Frozen && !Closed) {
      const auto &Selection = object(obj(Saved), "binding");
      if (auto Index = Selection.getInteger("registry")) {
        require(*Index >= 0 && *Index < 1000000, "invalid registry index");
        Binding["registry"] = *Index;
      } else if (auto Kind = Selection.getString("wordSym")) {
        Binding["wordSym"] = Kind->str();
      }
    }
    const auto &Dag = object(Binding, "dag");
    if (Dag.get("guard") && Dag.get("inputs"))
      Stated.emplace(field(Dag, "guard"), array(Dag, "inputs"));
    if (!Replay)
      Context.Fields["code"] = "LEAN_BRIDGE";
    if (identity == V(nullptr))
      identity = model(opt);
    const auto &Model = identity;
    if (Replay)
      require(field(obj(Saved), "binding") == V(O(Binding)) &&
                  str(obj(Saved), "rewriteHash") == sha(Text) &&
                  field(obj(Saved), "model") == Model,
              "rewrite binding, source or model mismatch");
    O Row;
    bool FPSelect = Dag.getString("model") == "fpSelect";
    A LaneWitness, Failures;
    std::string Search;
    if (FPSelect) {
      if (!Replay && !opt.replay)
        LaneWitness = laneWitness(array(Dag, "outputs"), Failures, Search);
      else if (Replay &&
               object(obj(Saved), "result").getString("status") == "REFUTED")
        LaneWitness = A(array(object(obj(Saved), "result"), "witness"));
    }
    bool Store = Dag.getString("model") == "storeInterleave";
    bool Registers = Dag.getString("model") == "registerBytes";
    if (Registers || Dag.getString("model") == "neonTransfer") {
      bool Slice = Binding.getString("kind") == "ValueSlice";
      Row = O{{"scope", Slice ? "ValueSlice" : "Rewrite"},
              {"direction", Reverse ? "old_refines_new" : "new_refines_old"},
              {"entry", field(Binding, "entry")},
              {"observations", field(Binding, "observations")},
              {"returns", field(Binding, "returns")}};
    } else if (Store) {
      Row = O{{"scope", "Rewrite"},
              {"direction", Reverse ? "old_refines_new" : "new_refines_old"},
              {"memory", field(Binding, "memory")}};
    } else if (Dag.get("mir")) {
      // A policy can even prove why selection must reject a mask. It makes
      // no machine-program refinement claim.
      Row = O{{"scope", "Policy"},
              {"model", field(Dag, "model")},
              {"direction", "forward"}};
    } else {
      Row = O{{"scope", "Rewrite"},
              {"direction", Reverse ? "old_refines_new" : "new_refines_old"},
              {"assumptions",
               O{{"inputs", field(Binding, "inputs")},
                 {"guard", field(Dag, "guard")},
                 {"scope",
                  "Input facts are assumed. LLVM analysis is unchecked."}}}};
    }
    const auto *Layout = Binding.getObject("layout");
    unsigned Factor = Layout ? Layout->getInteger("scalable").value_or(0) : 0;
    if (Layout)
      Row["layout"] = O(*Layout);
    // Reconstruct the scope and assumptions even for an unresolved direction.
    // A missing certificate cannot trigger a fresh proof search during replay.
    auto Uses = Binding.getString("undefinedUses");
    auto OpenReason =
        Uses ? undefinedReason(*Uses)
             : std::string("neither proof nor counterexample checked");
    if (opt.replay && !Replay) {
      Row["status"] = "UNKNOWN";
      Row["reason"] = OpenReason;
      return Row;
    }
    // A certificate selects a theorem, never a program to execute. Regenerate
    // its exact source from LLVM and check it against the local Lean model.
    std::string Status = "UNKNOWN";
    std::optional<unsigned> Deferred;
    for (auto Step :
         {Attempt::Proof, Attempt::Refutation, Attempt::LongProof}) {
      bool Negative = Step == Attempt::Refutation;
      bool Long = Step == Attempt::LongProof;
      if (Long && !Deferred)
        continue;
      if (Uses)
        continue;
      if (FPSelect    ? Negative != !LaneWitness.empty()
          : Store     ? Negative != storeMismatch(Dag).has_value()
          : Registers ? Negative != bool(Dag.get("witness"))
                      : Negative && Closed)
        continue;
      if (Frozen && Negative != bool(Dag.get("conflict")))
        continue;
      if (!Negative && Binding.getBoolean("unmatchedNaN").value_or(false)) {
        Failures.push_back(
            O{{"refutation", false},
              {"response", "target NaN choices are not covered"}});
        continue;
      }
      A Projection;
      const A *InputsToReplay = nullptr;
      if (Negative && FPSelect) {
        InputsToReplay = &LaneWitness;
      } else if (Negative && Replay && !Frozen && !Store && !Registers) {
        const auto &Result = object(obj(Saved), "result");
        if (str(Result, "status") != "REFUTED")
          continue;
        const auto &Witness = array(Result, "witness");
        require(Witness.size() == 2, "invalid witness");
        InputsToReplay = &arr(Witness[0]);
        if (Factor) {
          // Project one lane. The full regenerated evidence must also match
          // every repeated lane, observation and output index below.
          const auto &Inputs = array(*Layout, "inputs");
          require(InputsToReplay->size() == Inputs.size(), "witness arity");
          for (auto [Input, Value] : llvm::zip_equal(Inputs, *InputsToReplay)) {
            if (arr(Input)[1].getAsString()) {
              require(arr(Value).size() == Factor, "witness lane count");
              Projection.push_back(arr(Value).front());
            } else {
              Projection.push_back(Value);
            }
          }
          InputsToReplay = &Projection;
        }
      }
      auto Claim = leanSource(Binding, Negative, InputsToReplay);
      if (Replay && !Negative)
        Claim = restoreProof(std::move(Claim), str(obj(Saved), "claim"));
      if (Replay && str(obj(Saved), "claim") != Claim)
        continue;
      // The other claims have no search for a counterexample.
      bool Short = Step == Attempt::Proof && !Replay && !FPSelect && !Store &&
                   !Registers && !Closed && !Frozen && hasLongStep(Claim);
      if (Short)
        Claim = deferLongStep(Claim);
      std::string Response;
      auto Check = Replay ? replayClaim(Claim, Response, false, opt.LeanSeconds)
                   : Negative && FPSelect
                       ? kernel(Claim, Response, false, opt.LeanSeconds)
                       : solve(Claim, Response, Search, false, opt.LeanSeconds);
      if (Check != KernelResult::Checked) {
        require(Check == KernelResult::Timeout || !Response.empty(),
                "Lean bridge failed without diagnostics");
        addFailure(Failures, Deferred, Step, Short, Check, Response);
        continue;
      }
      audit(Replay);
      require(Model == model(opt), "model changed during rewrite");
      Status = Negative ? "REFUTED" : "PROVED";
      Row["status"] = Status;
      O Counter;
      if (Negative && FPSelect) {
        Row["lane"] = LaneWitness[0];
        Row["witness"] = std::move(LaneWitness);
      } else if (Negative && Registers) {
        Row["witness"] = field(Dag, "witness");
      } else if (Negative && Store) {
        Row["witness"] = storeWitness(Dag);
      } else if (Negative && Frozen) {
        // A split refutes the tuple jointly. Neither output alone
        // contradicts the source's existential choice.
        const auto &Slots = array(Dag, "conflict");
        const auto &Source =
            arr(arr(array(Dag, "outputs")[integer(Slots[0])])[0]);
        A Values, Observations;
        for (unsigned I = 0; I < array(Dag, "inputs").size(); ++I)
          Values.push_back(Slots.size() == 1 ? V(unsigned(Source[0] == I))
                                             : V("poison"));
        if (Slots.size() == 1) {
          Observations.push_back(A{1, 0});
        } else {
          for (unsigned Bit : {0u, 1u})
            Observations.push_back(A{O{{"choice", Source[1]}}, Bit});
        }
        Row["indices"] = A(Slots);
        Row["witness"] = A{std::move(Values), std::move(Observations)};
      } else if (Negative) {
        auto Witness = json::parse(
            StringRef(Response).split("WITNESS ").second.split('\n').first);
        require(bool(Witness) && arr(*Witness).size() == 2,
                "invalid rewrite witness");
        if (!Replay) {
          Claim = leanSource(Binding, true, &arr(arr(*Witness)[0]));
          auto Second = kernel(Claim, Response, false, opt.LeanSeconds);
          if (Second == KernelResult::Timeout) {
            Failures.push_back(O{{"refutation", true},
                                 {"timeout", true},
                                 {"response", Response}});
            Status = "UNKNOWN";
            continue;
          }
          require(Second == KernelResult::Checked &&
                      StringRef(Response).contains("WITNESS " +
                                                   bytes(*Witness) + "\n"),
                  "concrete witness check failed");
        }
        unsigned Slot;
        require(!StringRef(Response)
                        .split("OUTPUT ")
                        .second.split('\n')
                        .first.getAsInteger(10, Slot) &&
                    Slot < array(Dag, "outputs").size(),
                "missing refuted output");
        Counter = counterexample(Binding, arr(*Witness), Slot);
        if (Factor) {
          // A constant environment witnesses failure at vscale = 1. Share
          // scalars and repeat only the scalable operands and observations.
          const auto &Inputs = array(*Layout, "inputs");
          const auto &Values = arr(arr(*Witness)[0]);
          require(Inputs.size() == Values.size(), "witness arity");
          A Expanded, Outputs;
          for (auto [Input, Value] : llvm::zip_equal(Inputs, Values)) {
            if (arr(Input)[1].getAsString())
              Expanded.push_back(A(std::vector<V>(Factor, Value)));
            else
              Expanded.push_back(Value);
          }
          for (const auto &Pair : arr(arr(*Witness)[1]))
            for (unsigned I = 0; I < Factor; ++I)
              Outputs.push_back(Pair);
          *Witness = A{std::move(Expanded), std::move(Outputs)};
          Row["vscale"] = 1;
          Slot *= Factor;
        }
        Row["output"] = Slot;
        Row["witness"] = std::move(*Witness);
      }
      if (Negative)
        addSearch(Row, Claim, Search,
                  Replay ? &object(obj(Saved), "result") : nullptr);
      V Evidence = O{{"format", "NativeRewrite/v1"},
                     {"rewrite", Text.str()},
                     {"rewriteHash", sha(Text)},
                     {"binding", O(Binding)},
                     {"claim", Claim},
                     {"model", Model},
                     {"result", O(Row)}};
      if (Replay) {
        require(Saved == Evidence, "rewrite certificate mismatch");
        Row["replay"] = "ACCEPTED";
      }
      if (!Counter.empty())
        Row["counterexample"] = std::move(Counter);
      Certificate = std::move(Evidence);
      break;
    }
    require(!Replay || Status != "UNKNOWN", "rewrite claim rejected");
    if (Explain) {
      A Trace(Failures);
      if (Status != "UNKNOWN")
        Trace.push_back(O{{"stage", "kernel"}, {"outcome", Status}});
      Row["explain"] = std::move(Trace);
    }
    if (Status == "UNKNOWN") {
      auto Reason = searchReason(Failures, OpenReason);
      Status = openStatus(Reason).str();
      Row["reason"] = Reason;
      Row["failures"] = std::move(Failures);
    }
    Row["status"] = Status;
    return Row;
  }

  static bool usesFunctionPath(const V &Evidence) {
    const auto *Row = Evidence.getAsObject();
    return Row && Row->getString("path") == "function";
  }
  static bool isVerdict(const O &Row) {
    auto Status = Row.getString("status");
    return Status == "PROVED" || Status == "LICENSED" || Status == "REFUTED";
  }

  // Why the text of a checked counterexample has no form that a report can
  // show, or an empty string. The steps after this check cannot fail on the
  // text.
  static std::string witnessProblem(const O &Form, const A &Witness,
                                    StringRef Response) {
    const auto &Binding = object(Form, "binding");
    const auto &Widths = array(Form, "widths");
    const auto &Results = array(Form, "results");
    if (Witness.size() != 2)
      return "no witness";
    auto IsResult = [](const V &Value, const V &W) {
      return Value == V(nullptr) || printedBits(Value, integer(W));
    };
    if (Binding.getArray("effects")) {
      const auto *Inputs = Witness[0].getAsArray();
      if (Inputs && !isFPChoiceProgram(Binding)) {
        if (Inputs->size() != 2 || !(*Inputs)[1].getAsArray())
          return "no choices";
        Inputs = (*Inputs)[0].getAsArray();
      }
      if (!Inputs || Inputs->size() < Widths.size())
        return "wrong number of inputs";
      for (auto [I, Input] : llvm::enumerate(*Inputs)) {
        const auto *Entry = Input.getAsArray();
        const auto *Reg =
            Entry && Entry->size() == 2 ? (*Entry)[1].getAsArray() : nullptr;
        if (!Reg || Reg->size() != 2 ||
            !printedBits((*Reg)[1],
                         I < Widths.size() ? integer(Widths[I]) : 256))
          return "invalid bits of input " + std::to_string(I);
      }
      const auto *Ends = Witness[1].getAsArray();
      if (!Ends || Ends->size() != 2)
        return "no program ends";
      // The old side permits each behavior if it does not return.
      for (unsigned Side : {0u, 1u}) {
        const auto *End = (*Ends)[Side].getAsArray();
        if (End && Side && End->size() == 1 && End->front() == "undefined")
          continue;
        const auto *Values = End && End->size() == 3 && (*End)[0] == "returns"
                                 ? (*End)[2].getAsArray()
                                 : nullptr;
        if (!Values || Values->size() != Results.size())
          return "unexpected end of a side";
        for (auto [Value, W] : llvm::zip_equal(*Values, Results))
          if (!IsResult(Value, W))
            return "invalid result bits";
      }
      return {};
    }
    const auto *Inputs = Witness[0].getAsArray();
    const auto &Ports = array(object(Binding, "dag"), "inputs");
    if (!Inputs || Inputs->size() != Ports.size() ||
        Inputs->size() < Widths.size())
      return "wrong number of inputs";
    for (auto [I, Input] : llvm::enumerate(*Inputs)) {
      unsigned W = integer(Ports[I]);
      const auto *Poison = Input.getAsArray();
      auto IsMask = [&](const V &Value) {
        auto Text = Value.getAsString();
        return Text && Text->size() == (W + 3) / 4 &&
               llvm::all_of(*Text, [](char C) { return isHexDigit(C); });
      };
      if (Poison ? Poison->size() != 3 || (*Poison)[0] != "poison" ||
                       !IsMask((*Poison)[1]) || !IsMask((*Poison)[2])
                 : !printedBits(Input, W))
        return "invalid bits of input " + std::to_string(I);
    }
    // A rule with a division has one more pair, see reportWitness.
    bool Division = Binding.getObject("reverseDag");
    const auto *Outputs = Witness[1].getAsArray();
    if (!Outputs || Outputs->size() != Results.size() + Division)
      return "wrong number of results";
    for (auto [I, Output] : llvm::enumerate(*Outputs)) {
      const auto *Pair = Output.getAsArray();
      V W = I < Results.size() ? Results[I] : V(1);
      if (!Pair || Pair->size() != 2 || !IsResult((*Pair)[0], W) ||
          !IsResult((*Pair)[1], W))
        return "invalid result bits";
    }
    unsigned Slot;
    if (Response.split("OUTPUT ").second.split('\n').first.getAsInteger(10,
                                                                        Slot) ||
        Slot >= Outputs->size())
      return "no refuted output";
    return {};
  }

  // The rewrite path and the function path use different witness forms. A
  // report has one form: the value of each input lane, and the pair of values
  // of each result lane. witnessProblem has checked the form.
  static void reportWitness(O &Row, const O &Form, const A &Witness,
                            StringRef Response) {
    const auto &Binding = object(Form, "binding");
    A Values, Observations;
    const char *Ends[] = {"returns", "returns"};
    if (Binding.getArray("effects")) {
      const auto *Inputs = &arr(Witness[0]);
      // A frozen value has its choices next to the inputs.
      if (!isFPChoiceProgram(Binding)) {
        Row["choices"] = A(arr((*Inputs)[1]));
        Inputs = &arr((*Inputs)[0]);
      }
      for (const auto &Input : *Inputs)
        Values.push_back(arr(arr(Input)[1])[1]);
      const auto &Old = arr(arr(Witness[1])[0]), &New = arr(arr(Witness[1])[1]);
      bool Returns = New[0] == "returns";
      for (auto [I, Left] : llvm::enumerate(arr(Old[2])))
        Observations.push_back(A{Left, Returns ? arr(New[2])[I] : V(nullptr)});
      if (!Returns)
        Row["ends"] = O{{"old", Ends[0]}, {"new", "undefined"}};
    } else {
      Values = A(arr(Witness[0]));
      Observations = A(arr(Witness[1]));
      unsigned Slot = 0;
      Response.split("OUTPUT ").second.split('\n').first.getAsInteger(10, Slot);
      // The last pair of a rule with a division states which side returns.
      if (Binding.getObject("reverseDag")) {
        for (unsigned Side : {0u, 1u})
          if (arr(Observations.back())[Side] == V(nullptr))
            Ends[Side] = "undefined";
        Observations.pop_back();
        Row["ends"] = O{{"old", Ends[0]}, {"new", Ends[1]}};
      }
      if (StringRef(Ends[0]) == Ends[1])
        Row["output"] = Slot;
    }
    Row["witness"] = A{std::move(Values), std::move(Observations)};
  }

  // Name the inputs and format the bits in the form of `gmir eval`.
  static O functionCounterexample(const O &Row, const O &Form) {
    const auto &Witness = array(Row, "witness");
    A Outputs;
    for (const auto &Width : array(Form, "results"))
      Outputs.push_back(A{A{"in", 0, Width}, A{"in", 0, Width}});
    O Shown{{"inputs", field(Form, "inputs")},
            {"dag", O{{"inputs", field(Form, "widths")},
                      {"guard", field(Form, "guard")},
                      {"outputs", std::move(Outputs)}}}};
    if (const auto *Layout = Form.get("layout"))
      Shown["layout"] = *Layout;
    const auto *Slot = Row.get("output");
    auto Result = counterexample(Shown, Witness, Slot ? integer(*Slot) : 0);
    if (!Slot)
      Result.erase("output");
    // A side that does not return has no results.
    if (const auto *Ends = Row.getObject("ends"))
      if (Ends->getString("old") != "returns" ||
          Ends->getString("new") != "returns")
        Result.getObject("observed")->erase("outputs");
    return Result;
  }

  // Decide one direction with two functions that have the inputs, the facts
  // and the results of the rewrite. The row has the form of rewriteDirection
  // and one more field, "path".
  O functionDirection(StringRef Text, bool Reverse, const V &Saved,
                      V &Certificate, bool Explain) {
    bool Replay = Saved != V(nullptr);
    auto Form = bindFunctionPath(opt, Text, Reverse);
    if (auto Reason = Form.getString("reason");
        Replay && Reason && (Reason == BindLimit || isPathFailure(*Reason)))
      stopReplay(*Reason);
    require(!Replay || Form.getObject("binding"),
            "rewrite certificate without a function binding");
    if (Replay)
      checkInterfaceTarget(object(obj(Saved), "binding"));
    if (!Stated && Form.get("guard") && Form.get("widths"))
      Stated.emplace(field(Form, "guard"), array(Form, "widths"));
    O Row{{"scope", "Rewrite"},
          {"path", "function"},
          {"direction", Reverse ? "old_refines_new" : "new_refines_old"},
          {"status", "UNKNOWN"},
          {"failures", A{}}};
    if (auto Defect = Form.getString("error"))
      return O{{"scope", "Rewrite"},
               {"path", "function"},
               {"direction", field(Row, "direction")},
               {"status", "TOOL_ERROR"},
               {"reason", Defect->str()}};
    // An open direction has a trace also if it has no claim.
    if (Explain)
      Row["explain"] = A{};
    if (Form.get("guard"))
      Row["assumptions"] =
          O{{"inputs", field(Form, "inputs")},
            {"guard", field(Form, "guard")},
            {"scope", "Input facts are assumed. LLVM analysis is unchecked."}};
    if (const auto *Layout = Form.get("layout"))
      Row["layout"] = *Layout;
    for (StringRef Key : {"declined", "reason"})
      if (auto Reason = Form.getString(Key)) {
        if (Key == "declined")
          Row[Key] = true;
        Row["reason"] = Reason->str();
        if (*Reason == BindLimit) {
          A Failures{O{{"refutation", false},
                       {"timeout", true},
                       {"response", BindLimit}}};
          if (Explain)
            Row["explain"] = A(Failures);
          Row["failures"] = std::move(Failures);
          Row["status"] = "TIMEOUT";
        }
        return Row;
      }
    auto &Binding = *Form.getObject("binding");
    auto Kind = str(Binding, "kind");
    if (Kind != "Rule" && Kind != "Choice") {
      require(!Replay, "rewrite certificate without a function claim");
      Row["reason"] = field(Binding, "reason");
      return Row;
    }
    Row["reason"] = Binding.get("freeOrder") || Binding.get("approximate")
                        ? undischarged(Binding)
                        : "neither proof nor counterexample checked";
    if (isLicensed(Binding)) {
      if (auto Reason = licenceReason(Binding); !Reason.empty())
        Row["reason"] = Reason;
      Row["licence"] = O{{"open", field(Row, "reason")}};
    }
    if (opt.replay && !Replay)
      return Row;
    // The selection of a library theorem is a search. Replay restores it, and
    // the kernel checks the complete rule with it.
    if (Kind == "Rule") {
      if (!Replay) {
        Binding = selectRewriteProof(opt, std::move(Binding));
      } else {
        const auto &Selection =
            object(object(obj(Saved), "binding"), "binding");
        if (auto Index = Selection.getInteger("registry")) {
          require(*Index >= 0 && *Index < 1000000, "invalid registry index");
          Binding["registry"] = *Index;
        } else if (auto Word = Selection.getString("wordSym")) {
          Binding["wordSym"] = Word->str();
        }
      }
    }
    if (identity == V(nullptr))
      identity = model(opt);
    if (Replay)
      require(field(obj(Saved), "binding") == V(O(Form)) &&
                  str(obj(Saved), "rewriteHash") == sha(Text) &&
                  field(obj(Saved), "model") == identity,
              "rewrite binding, source or model mismatch");
    bool Effects = Binding.getArray("effects");
    bool FP = isFPChoiceProgram(Binding);
    A Failures;
    std::optional<unsigned> Deferred;
    for (auto Step :
         {Attempt::Proof, Attempt::Refutation, Attempt::LongProof}) {
      bool Negative = Step == Attempt::Refutation;
      bool Long = Step == Attempt::LongProof;
      if (Long && !Deferred)
        continue;
      const O *Result = Replay ? &object(obj(Saved), "result") : nullptr;
      if (Replay && Negative != (str(*Result, "status") == "REFUTED"))
        continue;
      bool CanRefute = !selectsSource(Binding) && !opaquePrograms(Binding);
      if (Negative && !CanRefute)
        continue;
      // These claims contain the assignment. The first claim searches for it.
      bool Concrete = Negative && (FP || !Effects);
      A Inputs, Choices;
      auto Source = [&](bool Assigned) {
        const A *Values = Assigned ? &Inputs : nullptr;
        return Effects ? effectSource(Binding, Negative, Values,
                                      Assigned && FP ? &Choices : nullptr)
                       : leanSource(Binding, Negative, Values);
      };
      if (Replay && Concrete) {
        const auto &Witness = array(*Result, "witness");
        require(Witness.size() == 2, "invalid witness");
        Inputs = A(arr(Witness[0]));
        if (FP) {
          const auto &Widths = array(Form, "widths");
          require(Inputs.size() == Widths.size(), "witness arity");
          for (unsigned I = 0; I < Inputs.size(); ++I)
            Inputs[I] = A{Widths[I], A{(1u << 20) + I, V(Inputs[I])}};
          Choices = A(array(*Result, "choices"));
        }
      }
      auto Claim = Source(Replay && Concrete);
      if (Claim.empty())
        continue;
      bool Short =
          Step == Attempt::Proof && !Replay && CanRefute && hasLongStep(Claim);
      if (Short)
        Claim = deferLongStep(Claim);
      if (Replay)
        Claim = Negative
                    ? restoreModel(std::move(Claim), str(obj(Saved), "claim"))
                    : restoreProof(std::move(Claim), str(obj(Saved), "claim"));
      require(!Replay || str(obj(Saved), "claim") == Claim,
              "rewrite claim mismatch");
      std::string Response, Search;
      auto Check = Replay
                       ? replayClaim(Claim, Response, false, opt.LeanSeconds)
                       : solve(Claim, Response, Search, false, opt.LeanSeconds);
      if (Check != KernelResult::Checked) {
        require(Check == KernelResult::Timeout || !Response.empty(),
                "Lean bridge failed without diagnostics");
        addFailure(Failures, Deferred, Step, Short, Check, Response);
        continue;
      }
      A Witness;
      if (Negative) {
        Witness = printedList(Response, "WITNESS ").value_or(A{});
        auto Problem = witnessProblem(Form, Witness, Response);
        if (Problem.empty() && FP && !Replay) {
          Choices = printedList(Response, "CHOICES ").value_or(A{});
          Problem =
              floatingAssignmentProblem(Binding, arr(Witness[0]), Choices);
        }
        if (Problem.empty() && Concrete && !Replay) {
          Inputs = A(arr(Witness[0]));
          Claim = Source(true);
          auto Second = kernel(Claim, Response, false, opt.LeanSeconds);
          if (Second != KernelResult::Checked) {
            Failures.push_back(O{{"refutation", true},
                                 {"timeout", Second == KernelResult::Timeout},
                                 {"response", Response}});
            continue;
          }
          Problem = StringRef(Response).contains("WITNESS " +
                                                 bytes(A(Witness)) + "\n")
                        ? witnessProblem(Form, Witness, Response)
                        : "the second check differs";
        }
        if (!Problem.empty()) {
          require(!Replay, "rewrite claim rejected: " + Problem);
          Failures.push_back(openWitness(Problem));
          continue;
        }
      }
      audit(Replay);
      require(identity == model(opt), "model changed during rewrite");
      for (StringRef Key : {"reason", "failures", "explain", "licence"})
        Row.erase(Key);
      Row["status"] = Negative                      ? "REFUTED"
                      : recordLicence(Row, Binding) ? "LICENSED"
                                                    : "PROVED";
      if (Negative) {
        if (FP)
          Row["choices"] = std::move(Choices);
        reportWitness(Row, Form, Witness, Response);
        addSearch(Row, Claim, Search, Result);
      }
      V Evidence = O{{"format", "NativeRewrite/v1"},
                     {"path", "function"},
                     {"rewrite", Text.str()},
                     {"rewriteHash", sha(Text)},
                     {"binding", O(Form)},
                     {"claim", Claim},
                     {"model", identity},
                     {"result", O(Row)}};
      if (Replay) {
        require(Saved == Evidence, "rewrite certificate mismatch");
        Row["replay"] = "ACCEPTED";
      }
      if (Negative)
        Row["counterexample"] = functionCounterexample(Row, Form);
      Certificate = std::move(Evidence);
      if (Explain) {
        Failures.push_back(
            O{{"stage", "kernel"}, {"outcome", field(Row, "status")}});
        Row["explain"] = std::move(Failures);
      }
      return Row;
    }
    require(!Replay, "rewrite claim rejected");
    auto Reason = searchReason(Failures, str(Row, "reason"));
    Row["status"] = openStatus(Reason);
    Row["reason"] = Reason;
    if (Explain)
      Row["explain"] = A(Failures);
    Row["failures"] = std::move(Failures);
    return Row;
  }

  // Add the attempts of the other path that stopped at a time limit.
  static void addTimeouts(O &Row, const A &Others) {
    A Failures(array(Row, "failures"));
    for (const auto &Failure : Others)
      if (obj(Failure).getBoolean("timeout").value_or(false))
        Failures.push_back(Failure);
    auto Reason = searchReason(Failures, str(Row, "reason"));
    Row["status"] = openStatus(Reason);
    Row["reason"] = Reason;
    if (Row.get("explain"))
      Row["explain"] = A(Failures);
    Row["failures"] = std::move(Failures);
  }

  // Which paths can decide a rewrite. Replay uses the path that the evidence
  // names, and makes no new search.
  enum class Paths { Rewrite, Function, Fallback };

  // The answers for the facts of earlier claims, and the claims about facts
  // that the kernel checked in this process.
  std::map<std::string, O> PremiseAnswers;
  std::set<std::string> PremiseClaims;
  static constexpr StringLiteral NoPremiseCheck =
      "the tool has no check for these facts";
  // The facts and the input widths of the last rewrite that had a binding.
  std::optional<std::pair<V, A>> Stated;

  // The evidence of an undecided check has no proof. Make the check again, so
  // that a change of the evidence cannot hide a contradiction. A limit gives no
  // answer here, and it does not reject the evidence.
  void recheckPremises(const V &Guard, const A &Widths, const A &Lines,
                       const O &Saved) {
    auto Again = checkPremises(Guard, Widths, Lines, nullptr, true);
    auto Status = str(Again, "status");
    require(Status != "contradictory",
            "the facts contradict each other, but the evidence says undecided");
    require((Saved.getString("reason") == NoPremiseCheck) ==
                (Again.getString("reason") == NoPremiseCheck),
            "invalid reason of an undecided premise check");
    const auto *Core = Again.get("core");
    if (Core || Status == "satisfiable")
      require((Core ? *Core : V(nullptr)) ==
                  (Saved.get("core") ? *Saved.get("core") : V(nullptr)),
              "the evidence names other facts that contradict each other");
  }

  // Check that the facts of a claim can be true together. The status is
  // "satisfiable" or "contradictory" after a check in the kernel, else
  // "undecided". This changes no verdict. Replay makes a query only for an
  // undecided check. A row without a certificate has no claim, because the
  // answer is sufficient to make the claim again.
  O checkPremises(const V &Guard, const A &Widths, const A &Lines,
                  const O *Saved, bool Replay = false) {
    auto RequireInstallation = [&] {
      if (Replay && !installationError().empty())
        stopReplay(Unfinished);
      requireInstallation();
    };
    auto Facts = guardFacts(Guard);
    // Name each line one time, also if it gives facts for many lanes.
    auto Name = [&](O &Answer, const A &Core) {
      A Names;
      for (const auto &Index : Core) {
        auto I = Index.getAsUINT64().value_or(Facts.size());
        require(I < Facts.size(), "invalid position of a premise");
        V Text = Lines.size() == Facts.size() ? Lines[I] : V(bytes(Facts[I]));
        if (!llvm::is_contained(Names, Text))
          Names.push_back(std::move(Text));
      }
      Answer["facts"] = std::move(Names);
    };
    auto Decide = [&](bool Possible, const A &Values) {
      O Answer{{"status", Possible ? "satisfiable" : "contradictory"},
               {Possible ? "values" : "core", A(Values)},
               {"claim", premiseClaim(Guard, Widths, Possible, Values)}};
      if (!Possible) {
        Answer["reason"] = "no input with defined values satisfies these "
                           "facts: the result says nothing about such an input";
        Name(Answer, Values);
      }
      return Answer;
    };
    std::string Response;
    if (Saved) {
      auto Status = str(*Saved, "status");
      if (Status == "undecided") {
        O Answer{{"status", Status}, {"reason", field(*Saved, "reason")}};
        auto Reason = str(*Saved, "reason");
        require(!Reason.empty() && !StringRef(Reason).contains('\n'),
                "invalid reason of an undecided premise check");
        if (const auto *Core = Saved->getArray("core")) {
          Answer["core"] = A(*Core);
          Name(Answer, *Core);
        }
        recheckPremises(Guard, Widths, Lines, *Saved);
        return Answer;
      }
      bool Possible = Status == "satisfiable";
      require(Possible || Status == "contradictory",
              "invalid status of the premises");
      auto Answer =
          Decide(Possible, array(*Saved, Possible ? "values" : "core"));
      auto Claim = str(Answer, "claim");
      require(!Saved->get("claim") || str(*Saved, "claim") == Claim,
              "premise claim mismatch");
      if (PremiseClaims.insert(Claim).second)
        require(replayClaim(Claim, Response, false, opt.LeanSeconds) ==
                    KernelResult::Checked,
                "premise claim rejected");
      return Answer;
    }
    auto Query = premiseQuery(Guard, Widths);
    if (Query.empty())
      return O{{"status", "undecided"}, {"reason", NoPremiseCheck}};
    // The answer names the lines, and two files can have equal facts on other
    // lines.
    auto [It, Fresh] = PremiseAnswers.try_emplace(Query + bytes(A(Lines)));
    auto &Answer = It->second;
    if (!Fresh)
      return Answer;
    // The check gets a small part of the time of the claim.
    unsigned Seconds = std::max(10u, opt.LeanSeconds / 6);
    auto Open = [&](StringRef Reason) {
      Answer["status"] = "undecided";
      Answer["reason"] = Unfinished.empty()
                             ? Reason.str()
                             : "the check did not finish in its limit of " +
                                   std::to_string(Seconds) +
                                   " seconds, or Lean stopped";
      Answer.erase("claim");
      return Answer;
    };
    askLean(Query, Response, false, Seconds);
    RequireInstallation();
    auto Values = printedList(Response, "VALUES ");
    auto Core = printedList(Response, "CORE ");
    if (!Values && !Core)
      return Open("the solver gave no answer");
    Answer = Decide(Values.has_value(), Values ? *Values : *Core);
    auto Claim = str(Answer, "claim");
    auto Check = askLean(Claim, Response, false, Seconds);
    RequireInstallation();
    if (Check != KernelResult::Checked) {
      Answer.erase("values");
      return Open(Values ? "Lean did not accept the input of the solver"
                         : "the solver found no input with defined values that "
                           "satisfies these facts, but Lean has no proof");
    }
    PremiseClaims.insert(Claim);
    return Answer;
  }
  // The counterexample of a refuted claim satisfies the facts.
  static O refutedPremises() {
    return O{{"status", "satisfiable"}, {"basis", "counterexample"}};
  }

  // Decide a rewrite, and check its facts if the answer has evidence.
  O rewriteGoal(StringRef Text, bool Equiv, const V &Saved, V &Certificate,
                bool Explain, bool BatchReplay = false,
                Paths Use = Paths::Rewrite,
                function_ref<bool()> Dispatch = nullptr) {
    V Proof(Saved), Recorded(nullptr);
    if (auto *Fields = Proof.getAsObject())
      if (auto *Premises = Fields->get("premises")) {
        Recorded = std::move(*Premises);
        Fields->erase("premises");
      }
    Stated.reset();
    if (Saved == V(nullptr)) {
      Accepted.reset();
      if (!opt.NoCache)
        Accepted.emplace();
    }
    auto Row = rewriteSides(Text, Equiv, Proof, Certificate, Explain,
                            BatchReplay, Use, Dispatch);
    auto *Evidence = Certificate.getAsObject();
    if (!Evidence)
      return Row;
    // A worker can finish the premises and replay while the parent
    // starts another rewrite. Only the parent returns an empty row.
    if (!BatchReplay && Dispatch && Dispatch())
      return {};
    const auto *Side = Evidence;
    if (Equiv)
      Side = Evidence->getObject("forward") ? Evidence->getObject("forward")
                                            : Evidence->getObject("reverse");
    // Both directions have the same facts.
    const auto &Binding = object(*Side, "binding");
    const auto *Dag = Binding.getObject("dag");
    const auto *Guard = Dag ? Dag->get("guard") : Binding.get("guard");
    if (Guard && arr(*Guard)[0] != "true") {
      const auto &Widths =
          Dag ? array(*Dag, "inputs") : array(Binding, "widths");
      require(Saved == V(nullptr) || Recorded.getAsObject(),
              "missing premises");
      auto Premises =
          str(Row, "status") == "REFUTED"
              ? refutedPremises()
              : checkPremises(*Guard, Widths, factLines(Text, *Guard),
                              Saved == V(nullptr) ? nullptr : &obj(Recorded));
      (*Evidence)["premises"] = O(Premises);
      Premises.erase("claim");
      Row["premises"] = std::move(Premises);
    }
    const auto *Rebuilt = Evidence->get("premises");
    require(Saved == V(nullptr) ||
                (Rebuilt ? *Rebuilt : V(nullptr)) == Recorded,
            "premise evidence mismatch");
    return Row;
  }

  // A claim without a proof and without a counterexample can also have facts
  // that contradict each other. The row has the answer.
  void openPremises(O &Row, StringRef Text, const O *Saved = nullptr) {
    const O *Recorded = Saved ? Saved->getObject("premises") : nullptr;
    if (!isOpen(str(Row, "status")) || !Stated ||
        arr(Stated->first)[0] == "true") {
      require(!Recorded, "premises of a claim without facts");
      return;
    }
    if (Saved && !Recorded) {
      // The first run had no binding if the limit of the binding ended it.
      auto Limited = [](const O *Side) {
        return Side && Side->getString("reason") == BindLimit;
      };
      require(Limited(Saved) || Limited(Saved->getObject("forward")) ||
                  Limited(Saved->getObject("reverse")),
              "missing premises");
      return;
    }
    const auto &[Guard, Widths] = *Stated;
    auto Premises =
        checkPremises(Guard, Widths, factLines(Text, Guard), Recorded);
    Premises.erase("claim");
    Row["premises"] = std::move(Premises);
  }

  O rewriteSides(StringRef Text, bool Equiv, const V &Saved, V &Certificate,
                 bool Explain, bool BatchReplay, Paths Use,
                 function_ref<bool()> Dispatch) {
    auto Decide = [&](bool Reverse, const V &Proof, V &Result) {
      return Use == Paths::Function || usesFunctionPath(Proof)
                 ? functionDirection(Text, Reverse, Proof, Result, Explain)
                 : rewriteDirection(Text, Reverse, Proof, Result, Explain);
    };
    // Keep the answer of the rewrite path unless the other path has a verdict.
    auto Retry = [&](bool Reverse, O &Row, V &Result) {
      if (Use != Paths::Fallback || !isOpen(str(Row, "status")))
        return;
      V Found(nullptr);
      auto Other = functionDirection(Text, Reverse, nullptr, Found, Explain);
      if (!isVerdict(Other) && str(Other, "status") != "TOOL_ERROR") {
        // More time can give a verdict on the other path.
        if (str(Other, "status") == "TIMEOUT" &&
            str(Row, "status") == "UNKNOWN")
          addTimeouts(Row, array(Other, "failures"));
        return;
      }
      Row = std::move(Other);
      Result = std::move(Found);
    };
    if (!Equiv) {
      auto Row = Decide(false, Saved, Certificate);
      Retry(false, Row, Certificate);
      return Row;
    }
    bool Policy = isPolicyRewrite(Text);
    const bool Replay = Saved != V(nullptr);
    O Pair{{"format", "NativeEquivalence/v1"}, {"rewrite", Text.str()}};
    O Row{{"scope", Policy ? "Policy" : "Rewrite"}, {"goal", "equivalence"}};
    const V Empty(nullptr);
    for (bool Reverse : {false, true}) {
      // If the forward direction passed the audit, the worker can
      // take over before we start the reverse direction.
      if (Reverse && Dispatch && Dispatch())
        return {};
      StringRef Name = Reverse ? "reverse" : "forward";
      const auto &Proof = Replay ? field(obj(Saved), Name) : Empty;
      if (Policy && Reverse) {
        Row[Name] = O{{"status", "UNSUPPORTED"},
                      {"direction", "reverse"},
                      {"reason", "directional policy projection"}};
        Pair[Name] = nullptr;
        continue;
      }
      V Result(nullptr);
      // A missing direction makes no claim. Never repeat search on replay.
      O Side = Replay && Proof == Empty && !BatchReplay
                   ? O{{"status", "UNKNOWN"}, {"reason", "no checked evidence"}}
                   : Decide(Reverse, Proof, Result);
      if (Side.getString("scope") == "ValueSlice")
        Row["scope"] = "ValueSlice";
      // The pair names each direction that stopped at a time limit. This is no
      // claim, and replay checks only its form.
      if (const auto *Limits = Replay ? obj(Saved).getObject("open") : nullptr)
        if (auto Reason = Limits->getString(Name)) {
          require(Proof == Empty && isTimeReason(*Reason),
                  "invalid time limit of a direction");
          Side["status"] = "TIMEOUT";
          Side["reason"] = Reason->str();
        }
      Row[Name] = std::move(Side);
      Pair[Name] = std::move(Result);
    }
    auto HasStatus = [&](StringRef Status) {
      return object(Row, "forward").getString("status") == Status ||
             object(Row, "reverse").getString("status") == Status;
    };
    if (!Policy && !HasStatus("REFUTED"))
      for (StringRef Name : {"forward", "reverse"})
        Retry(Name == "reverse", *Row.getObject(Name), Pair[Name]);
    bool Checked = Pair["forward"] != Empty || Pair["reverse"] != Empty;
    bool Refuted = HasStatus("REFUTED");
    bool Unknown = !(isVerdict(object(Row, "forward")) &&
                     isVerdict(object(Row, "reverse")));
    bool Defect = HasStatus("TOOL_ERROR");
    if (Defect)
      for (StringRef Name : {"forward", "reverse"})
        if (str(object(Row, Name), "status") == "TOOL_ERROR")
          Row["reason"] = str(object(Row, Name), "reason");
    const char *Status = Policy                            ? "UNSUPPORTED"
                         : Defect                          ? "TOOL_ERROR"
                         : Refuted                         ? "REFUTED"
                         : Unknown && HasStatus("TIMEOUT") ? "TIMEOUT"
                         : Unknown                         ? "UNKNOWN"
                         : HasStatus("LICENSED")           ? "LICENSED"
                                                           : "PROVED";
    Row["status"] = Status;
    Pair["status"] = Status;
    O Limits;
    for (StringRef Name : {"forward", "reverse"})
      if (str(object(Row, Name), "status") == "TIMEOUT")
        Limits[Name] = field(object(Row, Name), "reason");
    if (!Limits.empty())
      Pair["open"] = std::move(Limits);
    if (Checked && !Defect)
      Certificate = std::move(Pair);
    if (Replay) {
      require(Checked && Saved == Certificate,
              "equivalence certificate mismatch");
      Row["replay"] = "ACCEPTED";
    }
    return Row;
  }

  // The rewrite path has no semantics for this file. It calls some operations
  // without a scalar meaning an invalid input, although LLVM accepts them.
  static bool lacksSemantics(const O &Error) {
    auto Status = Error.getString("status");
    auto Reason = Error.getString("reason").value_or("");
    return Status == "UNSUPPORTED" ||
           (Status == "INVALID_INPUT" &&
            (Reason.starts_with("no scalar semantics: ") ||
             Reason.starts_with("unsupported vector reduction: ") ||
             Reason.starts_with("unsupported standalone operation ")));
  }

  // Add the reason of the function path to a rejection of the rewrite path. A
  // file that the functions cannot state has no second reason.
  static O rejectRewrite(O Error, const O &Row, bool Explain = false) {
    if (str(Row, "status") == "TOOL_ERROR")
      return O{{"status", "TOOL_ERROR"}, {"reason", field(Row, "reason")}};
    const auto *Side = &Row;
    if (const auto *Forward = Row.getObject("forward"))
      Side = Forward;
    // More time can give a verdict for the file.
    if (str(Row, "status") == "TIMEOUT") {
      const auto *Stopped = Side;
      if (str(*Side, "status") != "TIMEOUT")
        Stopped = &object(Row, "reverse");
      O Result{{"status", "TIMEOUT"}, {"reason", field(*Stopped, "reason")}};
      for (StringRef Key : {"licence", "explain"})
        if (const auto *Value = Side->get(Key);
            Value && (Key != "explain" || Explain))
          Result[Key] = *Value;
      return Result;
    }
    auto Reason = Side->getString("reason");
    // Only the function path has a model of the rewrite flags. So its answer is
    // the answer for the file.
    if (const auto *Licence = Side->getObject("licence"))
      Error = O{{"status", "UNKNOWN"},
                {"reason", field(*Licence, "open")},
                {"licence", O(*Licence)}};
    if (Reason && Side->getBoolean("declined") != true &&
        Error.getString("reason") != Reason)
      Error["functionReason"] = Reason->str();
    if (const auto *Trace = Side->get("explain"); Trace && Explain)
      Error["explain"] = *Trace;
    return Error;
  }

  // The replay of a certificate that this process made. `State` is ACCEPTED,
  // REJECTED or NOT_FINISHED, and `Reason` has the cause of the last two.
  struct OwnReplay {
    StringRef State;
    std::string Reason;
    O Answer;
  };

  // Rebuild the binding and check the exact evidence that will be returned. A
  // rejection or a limit ends the process of a replay. So a child process does
  // it, and the verdict of this process and the other files of a batch stay.
  // The child has the library check of this process and the claims that Lean
  // accepted here. It starts Lean only for another text.
  OwnReplay replayOwn(StringRef Text, bool Equiv, const V &Saved) {
    auto Dir = opt.tmp / "replay";
    std::error_code Error;
    fs::remove_all(Dir, Error);
    require(fs::create_directory(Dir, Error), "replay directory");
    auto Log = Dir / "log", Answer = Dir / "answer";
    outs().flush();
    pid_t Child = ::fork();
    require(Child >= 0, "cannot start the process of a replay");
    if (!Child) {
      IsOwnReplay = true;
      // The exit of the child removes only its own files.
      opt.tmp = Dir / "files";
      setWorkerScratch(opt.tmp);
      int File = ::open(Log.c_str(), O_CREAT | O_WRONLY | O_TRUNC, 0600);
      if (!fs::create_directory(opt.tmp, Error) || File < 0 ||
          ::dup2(File, STDERR_FILENO) < 0)
        ::_exit(127);
      V Rebuilt(nullptr);
      auto Checked = rewriteGoal(Text, Equiv, Saved, Rebuilt, false);
      save(Answer, bytes(V(std::move(Checked))));
      std::exit(0);
    }
    int Status = 0;
    while (::waitpid(Child, &Status, 0) < 0)
      require(errno == EINTR, "lost the process of a replay");
    auto Messages = fs::exists(Log) ? readFile(Log.native()) : std::string();
    errs() << Messages;
    if (!WIFEXITED(Status) || WEXITSTATUS(Status) == 127)
      return {"NOT_FINISHED", "the process of the replay stopped", {}};
    if (!WEXITSTATUS(Status))
      return {"ACCEPTED", "",
              O(obj(parse(readFile(Answer.native()), true, 264)))};
    // The last diagnostic has the cause.
    std::string Reason = "no reason";
    auto Last = StringRef(Messages).rsplit("mir-diagnostic: ").second;
    if (auto Record = json::parse(Last.split('\n').first)) {
      if (const auto *Fields = Record->getAsObject())
        Reason = Fields->getString("reason").value_or(Reason).str();
    } else {
      llvm::consumeError(Record.takeError());
    }
    if (WEXITSTATUS(Status) != IncompleteReplay)
      return {"REJECTED", Reason, {}};
    StringRef Cause = Reason;
    Cause.consume_front(IncompletePrefix);
    return {"NOT_FINISHED", Cause.str(), {}};
  }

  // A replay that rejected a certificate or did not finish changes the exit
  // code of the command, but not the verdict. A counterexample keeps its code.
  static int replayStatus(int Code, const V &Summary) {
    const auto *States = obj(Summary).getObject("replay");
    if (!States)
      return Code;
    if (States->get("REJECTED"))
      return 2;
    return Code == 1 || Code == 2 || Code == 4 ? Code : IncompleteReplay;
  }

  // A proof from facts that contradict each other keeps its verdict, but
  // --strict-ci must not accept it. An error and a counterexample keep their
  // codes. export-lean has its own codes and no such option.
  static int reportStatus(const Options &Opt, int Code, const V &Summary) {
    const auto *Facts = obj(Summary).getObject("premises");
    auto Count = Facts ? Facts->getInteger("contradictory").value_or(0) : 0;
    if (Count && Opt.strict && Opt.command != "export-lean") {
      Diagnostic("premises", "CONTRADICTORY_PREMISES",
                 (Opt.out.empty() ? Opt.source : Opt.out).native())
          .emit(("results with facts that contradict each other: " +
                 Twine(Count) + ", see the field premises")
                    .str());
      if (Code != 1 && Code != 2 && Code != 4)
        Code = ContradictoryPremises;
    }
    return replayStatus(Code, Summary);
  }

  // The rewrite path decides first, and the function path is the fallback. If
  // the rewrite path rejected the file, `Rejected` has its answer.
  O proveRewrite(StringRef Text, bool Equiv, bool Explain, const fs::path &Path,
                 const O &Rejected = {}, Paths Use = Paths::Fallback,
                 function_ref<bool()> Dispatch = nullptr) {
    if (!Rejected.empty())
      Use = Paths::Function;
    V Certificate(nullptr);
    auto Row = rewriteGoal(Text, Equiv, nullptr, Certificate, Explain,
                           /*BatchReplay=*/false, Use, Dispatch);
    if (Row.empty())
      return {};
    if (Certificate == V(nullptr)) {
      // A report has no trace of a rejected file, because no replay can check
      // it.
      if (!Rejected.empty())
        Row = rejectRewrite(Rejected, Row, Explain && opt.command == "prove");
      openPremises(Row, Text);
      return Row;
    }
    if (!Path.empty())
      save(Path, bytes(Certificate) + "\n");
    V Saved = Path.empty() ? std::move(Certificate)
                           : parse(readFile(Path.native()), true, 264);
    auto Replay = replayOwn(Text, Equiv, Saved);
    if (Replay.State == "ACCEPTED" &&
        str(Replay.Answer, "status") != str(Row, "status"))
      Replay = {"REJECTED", "replay status mismatch", {}};
    Row["replay"] = Replay.State;
    if (Replay.State != "ACCEPTED")
      Row["replayReason"] = Replay.Reason;
    else if (Equiv)
      for (StringRef Name : {"forward", "reverse"})
        if (object(Replay.Answer, Name).get("replay"))
          (*Row.getObject(Name))["replay"] = "ACCEPTED";
    if (Path.empty())
      Row["certificate"] = std::move(Saved);
    else
      Row["certificate"] = Path.string();
    return Row;
  }

  O verifyRewrite(StringRef Text, StringRef Stem, bool Equiv, bool Explain,
                  function_ref<bool()> Dispatch) {
    auto Source = opt.out / (Stem + ".mir").str();
    auto Error = checkRewrite(opt, Source);
    if (!Error.empty() && !lacksSemantics(Error))
      return Error;
    auto Cert = (Stem + ".gmir").str();
    if (std::getenv("GMIR_FUNCTION_FIRST"))
      return comparePaths(Text, Equiv, opt.out / Cert, Error);
    auto Row = proveRewrite(Text, Equiv, Explain, opt.out / Cert, Error,
                            Paths::Fallback, Dispatch);
    if (Row.get("certificate"))
      Row["certificate"] = Cert;
    return Row;
  }

  // For a measurement only. Decide with each path alone, report both answers,
  // and prefer the function path. A replay does not accept this report.
  O comparePaths(StringRef Text, bool Equiv, const fs::path &Path,
                 const O &Error) {
    O Answers;
    auto Record = [&](StringRef Name, const O &Row) {
      O Answer;
      for (StringRef Key : {"status", "reason", "functionReason", "declined"})
        if (const auto *Value = Row.get(Key))
          Answer[Key] = *Value;
      if (Equiv)
        for (StringRef Side : {"forward", "reverse"})
          if (const auto *Row2 = Row.getObject(Side))
            for (StringRef Key : {"status", "reason", "declined"})
              if (const auto *Value = Row2->get(Key))
                Answer[(Side + "." + Key).str()] = *Value;
      Answers[Name] = std::move(Answer);
    };
    V Evidence(nullptr);
    auto Function = rewriteGoal(Text, Equiv, nullptr, Evidence, false, false,
                                Paths::Function);
    Record("function", Function);
    auto Row = Error.empty()
                   ? proveRewrite(Text, Equiv, false, Path, {}, Paths::Rewrite)
                   : O(Error);
    Record("rewrite", Row);
    // Two opposite verdicts show a defect of one path. Do not select one.
    std::string Defect;
    for (StringRef Side : {"", "forward", "reverse"}) {
      const auto *Old = Side.empty() ? &Row : Row.getObject(Side);
      const auto *New = Side.empty() ? &Function : Function.getObject(Side);
      if (Old && New && isVerdict(*Old) && isVerdict(*New) &&
          str(*Old, "status") != str(*New, "status"))
        Defect = ("the paths disagree: rewrite " + str(*Old, "status") +
                  ", function " + str(*New, "status") +
                  (Side.empty() ? "" : " for " + Side))
                     .str();
    }
    if (!Defect.empty())
      Row = O{{"status", "TOOL_ERROR"}, {"reason", Defect}};
    else if (isVerdict(Function) || str(Function, "status") == "TOOL_ERROR")
      Row = std::move(Function);
    Row.erase("certificate");
    Row["paths"] = std::move(Answers);
    return Row;
  }

  O translationGoal(StringRef Text, StringRef Stem) {
    auto File = (Stem + ".mir").str();
    auto Path = opt.out / (Stem + ".gmir").str();
    artifact(opt, File, Text);
    if (opt.replay && fs::exists(Path)) {
      // A time limit left no claim, so there is nothing to check again.
      auto Open = parse(readFile(Path.native()), true, 264);
      for (StringRef Limit : {LeanLimit, CheckLimit})
        if (O Row{{"status", "TIMEOUT"}, {"reason", Limit}};
            Open == V(O(Row))) {
          expected.insert(Path);
          return Row;
        }
    }
    if (auto Error = checkRewrite(opt, opt.out / File); !Error.empty()) {
      if (str(Error, "status") == "TIMEOUT") {
        artifact(opt, (Stem + ".gmir").str(), bytes(O(Error)) + "\n");
        return Error;
      }
      require(Error.getString("status") != "TOOL_ERROR", str(Error, "reason"));
      Error["status"] = "UNSUPPORTED";
      return Error;
    }
    auto Cert = (Stem + ".gmir").str();
    O First;
    if (!opt.replay) {
      V Evidence(nullptr);
      opt.command = "prove";
      First = rewriteGoal(Text, true, nullptr, Evidence, false);
      // Two open directions have no certificate.
      if (Evidence == V(nullptr) && str(First, "status") == "TIMEOUT") {
        O Open{{"status", "TIMEOUT"}, {"reason", LeanLimit}};
        artifact(opt, Cert, bytes(O(Open)) + "\n");
        return Open;
      }
      save(Path, bytes(Evidence) + "\n");
    }
    // Reconstruct both directions even on the producing run. An unchecked
    // direction stays open and has no replay claim. If this replay does not
    // finish, the row keeps the first answer, and one more file has the state.
    expected.insert(Path);
    auto Saved = parse(readFile(Path.native()), true, 264);
    if (Saved == V(nullptr))
      return O{{"status", "UNKNOWN"}, {"reason", "no checked evidence"}};
    auto State = (Stem + ".replay.json").str();
    O Row;
    if (opt.replay) {
      V Rebuilt(nullptr);
      Row = rewriteGoal(Text, true, Saved, Rebuilt, false);
      if (fs::exists(opt.out / State)) {
        expected.insert(opt.out / State);
        auto Recorded = load(opt.out / State);
        require(obj(Recorded).size() == 2 &&
                    str(obj(Recorded), "replay") != "ACCEPTED",
                "invalid replay state");
        restoreReplay(Row, obj(Recorded));
      }
    } else {
      auto Replay = replayOwn(Text, true, Saved);
      if (Replay.State == "ACCEPTED" &&
          str(Replay.Answer, "status") != str(First, "status"))
        Replay = {"REJECTED", "replay status mismatch", {}};
      if (Replay.State == "ACCEPTED") {
        Row = std::move(Replay.Answer);
      } else {
        O Recorded{{"replay", Replay.State}, {"replayReason", Replay.Reason}};
        Row = checkedPart(std::move(First), obj(Saved));
        for (const auto &KV : Recorded)
          Row[KV.first] = KV.second;
        artifact(opt, State, bytes(V(std::move(Recorded))) + "\n");
      }
    }
    Row["certificate"] = Cert;
    return Row;
  }

  // Give the row of a first check the form that a replay of its certificate
  // makes. A direction without evidence has only its status and its reason.
  static O checkedPart(O Row, const O &Certificate) {
    const auto *Limits = Certificate.getObject("open");
    Row["scope"] = "Rewrite";
    for (StringRef Name : {"forward", "reverse"}) {
      if (field(Certificate, Name) == V(nullptr)) {
        auto Limit = Limits ? Limits->getString(Name) : std::nullopt;
        Row[Name] = O{{"status", Limit ? "TIMEOUT" : "UNKNOWN"},
                      {"reason", Limit.value_or("no checked evidence").str()}};
      }
      if (object(Row, Name).getString("scope") == "ValueSlice")
        Row["scope"] = "ValueSlice";
    }
    return Row;
  }

  // Count the states of the replays in the rows of a translation check.
  static void countReplays(V &Summary, const O &Rows) {
    for (const auto &KV : Rows)
      Verdict::countReplay(Summary, obj(KV.second));
  }

  void checkTranslation(StringRef IR, StringRef Dump, O &Report, O &Counts) {
    std::string Error;
    auto Rows = translationRules(opt, IR, Dump, Error);
    if (!Error.empty()) {
      require(!opt.BaseLLC.empty(), Error);
      Report["validationError"] = Error;
      Counts["UNSUPPORTED"] = Counts.getInteger("UNSUPPORTED").value_or(0) + 1;
      return;
    }
    for (auto &[Name, Item] : Rows) {
      if (auto Text = obj(Item).getString("rewrite")) {
        auto Stem = sha(Name);
        auto Row = translationGoal(*Text, Stem);
        Row["model"] = "AArch64 integral p0";
        Row["rewrite"] = Stem + ".mir";
        Item = std::move(Row);
      }
      auto Status = str(obj(Item), "status");
      Counts[Status] = Counts.getInteger(Status).value_or(0) + 1;
    }
    Report[opt.BaseLLC.empty() ? "functions" : "validation"] = std::move(Rows);
  }

  int validate() {
    auto IR =
        readFile((opt.replay ? opt.out / "source.ll" : opt.source).native());
    auto Dump =
        readFile((opt.replay ? opt.out / "target.mir" : opt.other).native());
    artifact(opt, "source.ll", IR);
    artifact(opt, "target.mir", Dump);
    O Request{{"format", "NativeTranslationRequest/v1"},
              {"source", O{{"sha256", sha(IR)}}},
              {"target", O{{"sha256", sha(Dump)}}}};
    artifact(opt, "request.json", bytes(O(Request)) + "\n");
    O Counts;
    checkTranslation(IR, Dump, Request, Counts);
    Verdict Summary;
    Summary.add(Counts);
    Request["format"] = "NativeTranslation/v1";
    Request["counts"] = std::move(Counts);
    auto Totals = Summary.summary();
    countReplays(Totals, object(Request, "functions"));
    Request["summary"] = Totals;
    recordChecks(Request, opt);
    artifact(opt, "report.json", bytes(O(Request)) + "\n");
    require(inventory(opt.out) == expected, "unexpected evidence entries");
    if (audited)
      require(identity == model(opt), "model changed during proof");
    if (opt.replay) {
      O Answer{{"status", "ACCEPTED"}, {"summary", std::move(Totals)}};
      addChecks(Answer);
      outs() << V(std::move(Answer)) << '\n';
      return 0;
    }
    outs() << V(std::move(Request)) << '\n';
    return replayStatus(opt.strict ? Summary.status() : 0, Totals);
  }

  // Only the original search diagnostics are opaque. Rebuild all semantic
  // fields, including the assumptions and direction of an unresolved row.
  static void restoreDiagnostics(O &Row, const O &Saved, bool Explain) {
    bool Unknown = isOpen(str(Row, "status"));
    if (!Unknown && (!Explain || !Row.get("replay")))
      return;
    A Trace(array(Saved, Unknown ? "failures" : "explain"));
    if (!Unknown) {
      require(!Trace.empty(), "missing kernel result");
      Trace.pop_back();
    }
    for (const auto &Item : Trace) {
      const auto &Failure = obj(Item);
      require(Failure.getBoolean("refutation") &&
                  Failure.getString("response") &&
                  Failure.size() == (Failure.getBoolean("timeout") ? 3u : 2u),
              "invalid rewrite diagnostic");
    }
    if (Unknown) {
      auto Found = searchReason(Trace, str(Row, "reason"));
      auto Reason = Saved.getString("reason");
      requireSearch(Reason.value_or(""));
      bool Failed = Reason && isPathFailure(*Reason);
      if (Row.getString("path") == "function" &&
          (Failed || Found == BindLimit)) {
        // The first run had no binding of this direction.
        if (Failed)
          Found = Reason->str();
        for (StringRef Key : {"assumptions", "layout", "declined"})
          Row.erase(Key);
      }
      Row["reason"] = Found;
      Row["status"] = openStatus(Found);
      Row["failures"] = A(Trace);
    } else {
      Trace.push_back(
          O{{"stage", "kernel"}, {"outcome", field(Row, "status")}});
    }
    if (Explain)
      Row["explain"] = std::move(Trace);
  }

  // The reason of a binding is the same on each run. A search can also stop
  // at a limit, and no replay repeats it.
  static void restoreFunctionReason(O &Error, const O &Saved) {
    auto Known = Error.getString("functionReason");
    auto Reason = Saved.getString("functionReason");
    requireSearch(Reason.value_or(""));
    if (Reason && isPathFailure(*Reason)) {
      Error["functionReason"] = Reason->str();
      return;
    }
    if (Error.get("licence") && Reason && isSearchReason(*Reason)) {
      Error["functionReason"] = Reason->str();
      return;
    }
    if (!Known || !Reason ||
        (Known != "neither proof nor counterexample checked" &&
         !Known->starts_with("no proof for one order")) ||
        !isSearchReason(*Reason))
      return;
    Error["functionReason"] = Reason->str();
  }

  // Take the time limit of the first run for a file without a claim. Only a
  // direction that starts a search can stop at the limit of a Lean process.
  static void restoreTimeout(O &Row, const O &Saved) {
    auto Reason = str(Saved, "reason");
    requireSearch(Reason);
    require(isTimeReason(Reason), "invalid time limit of a rewrite");
    for (StringRef Name : {"", "forward", "reverse"}) {
      auto *Side = Name.empty() ? &Row : Row.getObject(Name);
      if (!Side || Side->getString("status") != "UNKNOWN")
        continue;
      auto Known = Side->getString("reason").value_or("");
      if (Reason != BindLimit && !Side->get("licence") &&
          Known != "neither proof nor counterexample checked" &&
          !Known.starts_with("no proof for one order"))
        continue;
      (*Side)["status"] = "TIMEOUT";
      (*Side)["reason"] = Reason;
      Row["status"] = "TIMEOUT";
      return;
    }
  }

  O replayRewrite(StringRef Text, StringRef Stem, bool Equiv, bool Explain,
                  const O &Saved, function_ref<bool()> Dispatch) {
    bool Stopped = str(Saved, "status") == "TIMEOUT";
    if (Stopped && Saved.getString("reason") == CheckLimit)
      return O{{"status", "TIMEOUT"}, {"reason", CheckLimit}};
    auto Cert = (Stem + ".gmir").str();
    V Proof(nullptr);
    bool Open = true;
    if (Saved.get("certificate")) {
      auto Path = opt.out / Cert;
      expected.insert(Path);
      Proof = parse(readFile(Path.native()), true, 264);
      require(Proof.getAsObject(), "missing rewrite proof");
      Open =
          Equiv && llvm::any_of(ArrayRef<StringRef>{"forward", "reverse"},
                                [&](StringRef Side) {
                                  return field(obj(Proof), Side) == V(nullptr);
                                });
    }
    // A direction without evidence keeps its reason. The path that gave it
    // depends on the answer of the rewrite path for the file.
    O Error;
    if (Open)
      Error = checkRewrite(opt, opt.out / (Stem + ".mir").str());
    // The first run had an answer, or replay stops before this check.
    if (Error.getString("status") == "TIMEOUT")
      stopReplay(CheckLimit);
    if (!Error.empty() && !lacksSemantics(Error))
      return Error;
    V Rebuilt(nullptr);
    auto Row =
        rewriteGoal(Text, Equiv, Proof, Rebuilt, false, /*BatchReplay=*/true,
                    Error.empty() ? Paths::Rewrite : Paths::Function, Dispatch);
    if (Row.empty())
      return {};
    if (!Error.empty() && !Proof.getAsObject()) {
      if (Stopped)
        restoreTimeout(Row, Saved);
      Error = rejectRewrite(std::move(Error), Row);
      restoreFunctionReason(Error, Saved);
      openPremises(Error, Text, &Saved);
      return Error;
    }
    if (Equiv) {
      for (StringRef Side : {"forward", "reverse"})
        restoreDiagnostics(*Row.getObject(Side), object(Saved, Side), Explain);
      const auto *Limits =
          Proof.getAsObject() ? obj(Proof).getObject("open") : nullptr;
      for (StringRef Side : {"forward", "reverse"}) {
        bool Limited = str(object(Row, Side), "status") == "TIMEOUT";
        require(!Proof.getAsObject() ||
                    Limited == (Limits && Limits->get(Side)),
                "rewrite time limit mismatch");
        if (Limited && str(Row, "status") == "UNKNOWN")
          Row["status"] = "TIMEOUT";
      }
    } else {
      restoreDiagnostics(Row, Saved, Explain);
    }
    if (Proof.getAsObject()) {
      Row["certificate"] = Cert;
      restoreReplay(Row, Saved);
    } else {
      openPremises(Row, Text, &Saved);
    }
    return Row;
  }

  // The state is about the run that made the evidence, so the report keeps it.
  // This replay checked the certificate without regard to the state.
  static void restoreReplay(O &Row, const O &Saved) {
    auto State = str(Saved, "replay");
    if (State == "ACCEPTED")
      return;
    require(State != "REJECTED",
            "the run that made this evidence rejected a certificate");
    auto Reason = str(Saved, "replayReason");
    require(State == "NOT_FINISHED" && !Reason.empty() &&
                !StringRef(Reason).contains('\n'),
            "invalid replay state");
    Row["replay"] = State;
    Row["replayReason"] = Reason;
    for (StringRef Side : {"forward", "reverse"})
      if (auto *Direction = Row.getObject(Side))
        Direction->erase("replay");
  }

  int verifyRewrites(bool Equiv, bool Explain, const O *Request = nullptr) {
    V Saved(nullptr);
    if (Request) {
      auto Data = readFile((opt.out / "report.json").native());
      require(sha(Data) == str(*Request, "reportHash"),
              "rewrite report digest mismatch");
      Saved = parse(Data, true, 264);
      const auto &Files = array(*Request, "files");
      require(!Files.empty() &&
                  Files.size() == array(obj(Saved), "results").size(),
              "rewrite batch size mismatch");
      for (const auto &Item : Files)
        opt.sources.push_back(str(obj(Item), "file"));
    } else if (opt.out.empty()) {
      SmallString<256> Output;
      require(!sys::fs::createUniqueDirectory("gmir-rewrites", Output),
              "temporary output directory");
      opt.out = Output.str().str();
    } else {
      std::error_code Error;
      require(fs::create_directories(opt.out, Error),
              "new output directory required");
    }
    opt.Evidence = opt.out;
    A Rows;
    Verdict Summary;
    unsigned Invalid = 0, Errors = 0;
    std::map<std::string, O> Cache;
    A Files;
    unsigned Jobs = opt.sources.size() > 1 ? functionJobs() : 1;
    unsigned Running = 0;
    auto Collect = [&] {
      auto Worker = finishWorker("rewrite worker stopped");
      auto Reply = readAnswer(opt, Worker);
      Cache.at(Worker.Name) = std::move(*Reply.getObject("row"));
    };
    for (auto [I, File] : llvm::enumerate(opt.sources)) {
      opt.source = File;
      std::string Text;
      if (Request) {
        auto Hash = str(obj(array(*Request, "files")[I]), "sha256");
        require(Hash.size() == 64 && llvm::all_of(Hash, isHexDigit),
                "invalid rewrite digest");
        auto Path = opt.out / (Hash + ".mir");
        expected.insert(Path);
        Text = readFile(Path.native());
        require(sha(Text) == Hash, "rewrite digest mismatch");
      } else {
        Text = readFile(File);
      }
      auto Stem = sha(Text);
      Files.push_back(O{{"file", File}, {"sha256", Stem}});
      auto [It, Fresh] = Cache.try_emplace(Stem);
      if (!Fresh) {
        require(readFile((opt.out / (Stem + ".mir")).native()) == Text,
                "rewrite digest collision");
        continue;
      }
      // Publish the input before dispatch so a duplicate can check its
      // contents without waiting for the first proof to finish.
      if (!Request)
        save(opt.out / (Stem + ".mir"), Text);
      bool InWorker = false;
      // Before the first audit, keep working in the parent. After it,
      // fork at most once per rewrite, including the one that ran the
      // audit. The parent fills its cache entry when it collects the row.
      auto Dispatch = [&, Index = I] {
        if (!audited || Jobs == 1 || InWorker ||
            (Index + 1 == opt.sources.size() && !Running))
          return false;
        waitForSlot(Running, Jobs, Collect);
        auto Dir = opt.tmp / ("rewrite-" + std::to_string(Index));
        pid_t Child = startWorker(Dir, Stem);
        if (Child > 0) {
          ++Running;
          return true;
        }
        if (Child < 0) {
          while (hasWorkers())
            Collect();
          Jobs = 1;
        } else {
          opt.tmp = Dir;
          expected.clear();
          InWorker = true;
        }
        return false;
      };
      if (Dispatch())
        continue;
      It->second =
          Request
              ? replayRewrite(Text, Stem, Equiv, Explain,
                              obj(array(obj(Saved), "results")[I]), Dispatch)
              : verifyRewrite(Text, Stem, Equiv, Explain, Dispatch);
      if (InWorker)
        sendAnswer(opt, std::move(It->second));
    }
    while (hasWorkers())
      Collect();

    for (auto [I, File] : llvm::enumerate(opt.sources)) {
      auto Stem = str(obj(Files[I]), "sha256");
      O Row(Cache.at(Stem));
      if (Explain && Row.get("reason") && !Row.get("explain"))
        Row["explain"] = A{O{{"stage", "decode"},
                             {"outcome", "unavailable"},
                             {"reason", field(Row, "reason")}}};
      Row["file"] = File;
      Row["rewrite"] = Stem + ".mir";
      auto Status = str(Row, "status");
      Invalid += Status == "INVALID_INPUT";
      Errors += Status == "TOOL_ERROR";
      Summary.add(O{{Status, 1}});
      Rows.push_back(std::move(Row));
    }
    auto Totals = Summary.summary();
    for (const auto &Row : Rows) {
      Verdict::countPremises(Totals, obj(Row));
      Verdict::countReplay(Totals, obj(Row));
    }
    auto &Counts = *Totals.getAsObject();
    Counts["requestedScope"] = "supplied rewrites";
    Counts["coverage"] = double(num(Counts, "attempted")) / Rows.size();
    Counts["invalid"] = Invalid;
    Counts["errors"] = Errors;
    Counts["discovered"] = Rows.size();
    if (Invalid || Errors)
      Counts["verdict"] = Errors ? "TOOL_ERROR" : "INVALID_INPUT";
    auto Status = str(Counts, "verdict");
    O Report{{"status", Status},
             {"results", std::move(Rows)},
             {"summary", std::move(Totals)}};
    recordChecks(Report, opt);
    auto Data = bytes(O(Report)) + "\n";
    O Index{{"format", "NativeRewriteRequest/v1"},
            {"files", std::move(Files)},
            {"equiv", Equiv},
            {"explain", Explain},
            {"reportHash", sha(Data)}};
    artifact(opt, "report.json", Data);
    artifact(opt, "request.json", bytes(O(Index)) + "\n");
    if (Request)
      return finish(opt, V(std::move(Report)));
    Report["output"] = opt.out.string();
    int Code = Errors                                  ? 1
               : Invalid                               ? 2
               : opt.strict || Status == "UNSUPPORTED" ? Summary.status()
                                                       : 0;
    Code = reportStatus(opt, Code, field(Report, "summary"));
    outs() << V(std::move(Report)) << '\n';
    return Code;
  }
  int rewrite(ArrayRef<char *> Args) {
    const bool Replay = opt.command == "replay";
    bool Equiv = false, Explain = false, StrictReplay = false;
    bool Verify = opt.command == "verify";
    bool Proof = Verify || opt.command == "prove";
    StringRef File, Original, Certificate, Inputs;
    while (!Args.empty()) {
      StringRef Arg = Args.front();
      Args = Args.drop_front();
      if ((Arg == "--inputs" && opt.command == "eval") ||
          (Arg == "--rewrite" && Replay) ||
          (Arg == "--certificate" && opt.command == "prove")) {
        auto &Path = Replay              ? Original
                     : Arg == "--inputs" ? Inputs
                                         : Certificate;
        require(!Args.empty() && Path.empty(), "expected one path for " + Arg);
        Path = Args.front();
        Args = Args.drop_front();
      } else if (Arg == "--output" && Verify) {
        require(!Args.empty() && opt.out.empty(), "expected one output path");
        opt.out = fs::absolute(Args.front());
        Args = Args.drop_front();
      } else if (Arg == "--equiv" && Proof) {
        Equiv = true;
      } else if (Arg == "--explain" && Proof) {
        Explain = true;
      } else if (Arg == "--strict-ci" && Proof) {
        opt.strict = true;
      } else if (Arg == "--strict" && Replay) {
        StrictReplay = true;
      } else {
        require(!Arg.starts_with("-") && (Verify || File.empty()),
                "unexpected argument " + Arg);
        File = Arg;
        if (Verify)
          opt.sources.push_back(Arg.str());
      }
    }
    require(!File.empty(), "expected a rewrite or certificate");
    if (Verify)
      return verifyRewrites(Equiv, Explain);
    opt.source = File.str();
    Diagnostic Context("rewrite", Replay ? "REPLAY_REJECTED" : "INVALID_INPUT",
                       File);
    if (Replay && !StrictReplay) {
      // The original certificate CLI reports rejections as a single JSON
      // diagnostic. Both modes rebuild and check the same evidence.
      JSONReplay = true;
      ReplayError = [](StringRef Reason) {
        errs() << V(O{{"diagnostic", "REPLAY_REJECTED"},
                      {"reason", Reason.str()}})
               << '\n';
        std::exit(1);
      };
      Context.OnError = ReplayError;
    } else if (!Replay) {
      Context.OnError = [](StringRef Reason) {
        outs() << V(O{{"status", "INVALID_INPUT"}, {"reason", Reason.str()}})
               << '\n';
      };
    }
    O Row;
    if (Replay) {
      // Conjunctions may contain 256 right-nested atoms.
      auto Saved = parse(readFile(File), true, 264);
      auto Text = str(obj(Saved), "rewrite");
      if (!Original.empty())
        require(readFile(Original) == Text, "rewrite differs from certificate");
      V Rebuilt(nullptr);
      Row =
          rewriteGoal(Text, str(obj(Saved), "format") == "NativeEquivalence/v1",
                      Saved, Rebuilt, false);
    } else {
      auto Text = readFile(File);
      if (opt.command == "check" || opt.command == "eval") {
        outs() << V(inspectRewrite(opt, Text, Inputs)) << '\n';
        return 0;
      }
      if (opt.command == "export-lean") {
        V Evidence(nullptr);
        auto Error = checkRewrite(opt, opt.source);
        bool Rejected = lacksSemantics(Error);
        Row = rewriteGoal(Text, false, nullptr, Evidence, false, false,
                          Rejected ? Paths::Function : Paths::Fallback);
        // The rewrite path reports its own rejection.
        if (Rejected && Evidence == V(nullptr) && !Row.get("licence"))
          bindRewrite(opt, Text);
        if (Evidence != V(nullptr)) {
          // The standard output is a Lean file.
          if (!StoredChecks.empty())
            errs() << "gmir: used stored successes of the library check: "
                   << V(O(StoredChecks)) << '\n';
          outs() << str(obj(Evidence), "claim");
          return 0;
        }
        opt.strict = true;
      } else {
        auto Error = checkRewrite(opt, opt.source);
        bool Expired = Error.getString("status") == "TIMEOUT";
        if (!Expired && !lacksSemantics(Error))
          Error = {};
        Row = Expired ? std::move(Error)
                      : proveRewrite(Text, Equiv, Explain, Certificate.str(),
                                     Error);
        // The rewrite path reports an invalid input on stderr.
        if (str(Row, "status") == "INVALID_INPUT")
          bindRewrite(opt, Text);
        bool Defect = str(Row, "status") == "TOOL_ERROR";
        if (Defect || str(Row, "status") == "UNSUPPORTED") {
          outs() << V(std::move(Row)) << '\n';
          return Defect ? 2 : 3;
        }
      }
    }
    Verdict Summary;
    Summary.add(O{{str(Row, "status"), 1}});
    auto Totals = Summary.summary();
    Verdict::countPremises(Totals, Row);
    Verdict::countReplay(Totals, Row);
    bool Unsupported = Row.getString("status") == "UNSUPPORTED";
    int Code = reportStatus(
        opt, opt.strict || (!Replay && Unsupported) ? Summary.status() : 0,
        Totals);
    Row["summary"] = std::move(Totals);
    if (!StoredChecks.empty())
      Row["storedChecks"] = O(StoredChecks);
    outs() << V(std::move(Row)) << '\n';
    return Code;
  }
  // The lines of an interface apply to each function of the pair, so all the
  // functions have the same answer and one file with its proof.
  void interfacePremises(O &Row, StringRef Status, const O &Interface,
                         const A &Lines) {
    const auto &Guard = field(Interface, "guard");
    if (arr(Guard)[0] == "true")
      return;
    auto Reverse = Row.getObject("reverse");
    auto Is = [&](StringRef Verdict) {
      return Status == Verdict || Row.getString("forwardStatus") == Verdict ||
             (Reverse && Reverse->getString("status") == Verdict);
    };
    if (Is("REFUTED")) {
      Row["premises"] = refutedPremises();
      return;
    }
    if (!Is("PROVED") && !Is("LICENSED") && !isOpen(Status))
      return;
    constexpr StringLiteral File = "premises.lean";
    O Saved;
    if (opt.replay) {
      if (SavedReport == V(nullptr))
        SavedReport = load(opt.out / "report.json");
      const auto &Runs = array(obj(SavedReport), "runs");
      require(Runs.size() == 1, "expected one replay run");
      Saved = object(object(object(obj(Runs[0]), "functions"), Function),
                     "premises");
      if (str(Saved, "status") != "undecided")
        Saved["claim"] = readFile((opt.out / File.str()).native());
    }
    auto Premises = checkPremises(Guard, array(Interface, "widths"), Lines,
                                  opt.replay ? &Saved : nullptr);
    if (auto Claim = Premises.getString("claim")) {
      if (opt.replay || !fs::exists(opt.out / File.str()))
        artifact(opt, File.str(), *Claim);
      Premises.erase("claim");
    }
    Row["premises"] = std::move(Premises);
  }
  V runOne() {
    SavedReport = nullptr;
    auto &o = opt;
    Diagnostic Job(o.replay ? "replay" : "request",
                   o.replay ? "REPLAY_FAILED" : "INVALID_REQUEST",
                   (o.replay ? o.out : o.source).native());
    V req = o.replay ? load(o.out / "request.json") : request(o);
    bool Partial = o.PR && o.BaseLLC.empty() &&
                   (o.command == "expectation" || o.command == "diff");
    bool Retry = Partial && o.replay && fs::exists(o.out / "unsupported.json");
    if (o.replay && (o.PR || !o.BaseLLC.empty())) {
      require(req == request(o), "comparison child request mismatch");
      const auto *Input = flag(obj(req), "file") ? "input.mir" : "input.ll";
      require(Retry || readFile((o.out / Input).native()) ==
                           readFile(o.source.native()),
              "PR input differs from fresh extraction");
      if (!Retry && !o.other.empty())
        require(readFile((o.out / "right.mir").native()) ==
                    readFile(o.other.native()),
                "PR output differs from fresh compilation");
    }
    if (!o.PR && str(obj(req), "mode") == "expectation")
      require(o.command == "expectation" && o.run == str(obj(req), "run"),
              "unexpected MIR expectation");
    artifact(o, "request.json", bytes(req) + "\n");
    Job.Fields["pass"] = str(obj(req), "pass");
    Job.Fields["run"] = str(obj(req), "run");
    const auto &Build = o.Offline.Build;
    bool Logged = !o.Offline.LogHash.empty();
    if (!Build.empty()) {
      artifact(o, "capture.json", Manifest);
      if (Logged) {
        auto Path = (o.replay ? o.out : o.source) / (Build + ".log");
        require(!fs::is_symlink(Path), "offline log is a link");
        o.Offline.Log = readFile(Path.native());
        require(!o.Offline.Log.empty() &&
                    sha(o.Offline.Log) == o.Offline.LogHash,
                "offline log digest");
        artifact(o, Build + ".log", o.Offline.Log);
      }
    }
    // A failed import must not leave half of a pair in the evidence. On
    // replay, reproduce the same rejection from freshly reconstructed inputs.
    Options Capture = o;
    bool Stage = Partial && (!o.replay || Retry);
    if (Stage) {
      Capture.replay = false;
      Capture.out = o.tmp / "endpoints";
      require(fs::create_directory(Capture.out), "capture staging directory");
    }
    O Failure;
    auto r = capture(Capture, obj(req), Failure);
    if (!Failure.empty()) {
      require(Stage, "previously accepted PR capture failed");
      Failure["status"] = "UNSUPPORTED";
      Failure["functions"] = O{};
      artifact(o, "unsupported.json", bytes(O(Failure)) + "\n");
      return O{{"runs", A{std::move(Failure)}},
               {"counts", O{{"UNSUPPORTED", 1}}}};
    }
    require(!Retry, "previously unsupported PR capture succeeded");
    if (Stage)
      for (const auto *Name :
           {"input.mir", "right.mir", "input.run", "right.run"})
        fs::copy_file(Capture.out / Name, o.out / Name);
    if (obj(req).get("leanSeconds"))
      o.LeanSeconds = std::min(o.LeanSeconds, num(obj(req), "leanSeconds"));
    bool FileDiff = obj(req).getBoolean("fileDiff").value_or(false);
    bool FromIR = FileDiff && !flag(obj(req), "file");
    bool diff = FileDiff || str(obj(req), "mode") != "pass";
    if (FileDiff) {
      expected.insert(o.out / "delta.json");
      expected.insert(o.out / "input.mir");
    }
    expected.insert(o.out /
                    (flag(obj(req), "file") ? "input.mir" : "input.ll"));
    expected.insert(o.out / "input.run");
    expected.insert(o.out / "machine.json");
    if (diff) {
      expected.insert(o.out / "right.mir");
      expected.insert(o.out / "right.run");
    }
    o.diffOnly = flag(obj(req), "diffOnly");
    o.Total = obj(req).getBoolean("total").value_or(false);
    auto report = o.out / "machine.json";
    Strings args = {(o.bin / "mir").string(), diff ? "compare" : "analyze",
                    (o.out / "input.run").string()};
    if (diff)
      args.push_back((o.out / "right.run").string());
    if (!o.replay) {
      Job.Fields["stage"] = "analysis";
      Job.Fields["code"] = "MIR_ANALYSIS";
      require(!execute(args, report), "native analysis");
    }
    args[0] = (o.bin / "mir-check").string();
    args[1] = diff ? "check-compare" : "check";
    args.push_back(report.string());
    Job.Fields["stage"] = "check";
    Job.Fields["code"] = "STRUCTURAL_CHECK";
    require(!execute(args, o.tmp / "check"), "structural audit");
    Job.Fields["stage"] = o.replay ? "replay" : "evidence";
    Job.Fields["code"] = o.replay ? "REPLAY_FAILED" : "EVIDENCE_FAILED";
    auto doc = load(report);
    auto &pairs = array(obj(doc), "pairs");
    require(pairs.size() == r.pairs.size(), "request cardinality");
    O functions, run, counts;
    std::string Comparison = "base.after_refines_base.before";
    if (!Build.empty()) {
      Comparison = Build + ".after_refines_" + Build + ".before";
      run["comparison"] = Comparison;
      run["build"] = Build;
    }
    bool Pipeline = StringRef(o.Stop).starts_with("-run-pass=") ||
                    StringRef(o.Stop).starts_with("-passes=");
    std::set<std::string> FailedISel;
    if (!o.Comparison.empty()) {
      Comparison = o.Comparison;
      run["comparison"] = Comparison;
      run["run"] = o.run;
      run["stop"] = o.Stop;
      for (unsigned I = 0; I < 2; ++I) {
        StringRef Stop = I ? o.Stop : o.SourceStop;
        A Names;
        for (const auto &Pair : r.pairs) {
          Names.push_back(str(Pair.identity, "fn"));
          const V *Side = I ? &Pair.now : &Pair.old;
          auto Properties = str(object(obj(*Side), "facts"), "properties");
          StringRef Props = Properties;
          require(!Props.contains("FailsVerification"),
                  "failed GlobalISel compilation");
          // With fallback enabled a dump can mix successful functions with
          // failed attempts. Never bind either side of a failed pair.
          if (Props.contains("FailedISel")) {
            require(Partial, "failed GlobalISel compilation");
            FailedISel.insert(str(Pair.identity, "fn"));
            continue;
          }
          if (Pipeline)
            continue;
          require(!Props.starts_with("Selected") &&
                      !Props.contains(", Selected") &&
                      !Props.contains("NoVRegs"),
                  "failed GlobalISel compilation");
          bool Banked =
              Stop == "-stop-before=amdgpu-reg-bank-legalize" ||
              (Stop.starts_with("-stop-after=") && Stop.contains("bank-"));
          bool Legalized = Stop != "-stop-before=legalizer" &&
                           Stop != "-stop-after=ir-translator";
          require(Props.contains("Legalized") == Legalized &&
                      Props.contains("RegBankSelected") == Banked,
                  "compiler output stage mismatch");
        }
        if (Stop.starts_with("-stop-after="))
          require(Names == o.Completed[I], "incomplete compiler pass trace");
      }
    }
    if (str(obj(req), "mode") == "expectation") {
      Comparison = "expected_mir_refines_input";
      run["comparison"] = Comparison;
      run["run"] = str(obj(req), "run");
      run["fileCheck"] = "passed";
    }
    if (FileDiff) {
      O Delta{{"sha256", sha(readFile((o.out / "delta.json").native()))},
              {"byteExact", true}};
      if (FromIR) {
        Delta["inputSHA256"] = sha(readFile((o.out / "input.ll").native()));
        Delta["pass"] = str(obj(req), "pass");
      }
      run["fileDiff"] = std::move(Delta);
    }
    bool needsModel = false;
    A unchanged;

    // Reuse a local theorem only on exact canonical statement equality.
    // No cache entry discharges a whole-program or interface obligation.
    std::map<std::string, O> localClaims;
    std::set<std::string> seen;
    bool RepeatedFunction = false;
    O InterfaceSpec;
    A InterfaceLines;
    if (auto Text = obj(req).getString("interface")) {
      InterfaceSpec = parseInterface(o, *Text);
      if (auto *Lines = InterfaceSpec.getArray("lines"))
        InterfaceLines = std::move(*Lines);
      InterfaceSpec.erase("lines");
    }
    // Workers inherit the completed library audit and the local theorems
    // available at dispatch. Collect diagnostics and evidence in input order.
    // The functions of an interface with facts share one premise check and the
    // file premises.lean. See interfacePremises. Two workers would both write
    // the file, and their checks could have different answers.
    const auto *Premises = InterfaceSpec.getArray("facts");
    unsigned Jobs =
        o.diffOnly || (Premises && !Premises->empty()) ? 1 : functionJobs();
    auto Record = [&](const std::string &Name, O Row) {
      auto Status = str(Row, "status");
      functions[Name] = std::move(Row);
      counts[Status] = counts.getInteger(Status).value_or(0) + 1;
    };
    auto Collect = [&] {
      auto Worker = finishWorker("function worker stopped");
      auto Reply = readAnswer(o, Worker);
      for (const auto &Entry : object(Reply, "locals"))
        localClaims.emplace(Entry.first.str(), obj(Entry.second));
      Record(Worker.Name, std::move(*Reply.getObject("row")));
    };
    unsigned Running = 0;
    auto Drain = [&] {
      while (hasWorkers())
        Collect();
      Running = 0;
    };
    for (unsigned i = 0; i < pairs.size(); i++) {
      auto &p = r.pairs[i];
      // An interface replaces the layout, so read the one of the file first.
      auto Refused = refusedLayout(p);
      auto InterfaceGap = InterfaceSpec.empty()
                              ? std::string()
                              : bindInterface(p, InterfaceSpec);
      auto fn = str(p.identity, "fn");
      if (!seen.insert(fn).second) {
        RepeatedFunction = true;
        fn += "@" + str(p.identity, "id") + "#" +
              std::to_string(num(p.identity, "occurrence"));
        require(seen.insert(fn).second, "duplicate identity");
      }
      auto &analysis = object(obj(pairs[i]), "analysis");
      Function = fn;
      Facts =
          readIRFacts(p, !InterfaceSpec.empty(), Modules, o.Offline.Commands);
      O Location;
      auto Profile = obj(req).getString("semanticProfile").value_or("auto");
      bool Failed = FailedISel.count(str(p.identity, "fn"));
      if (Refused.empty())
        Refused = refusedFeatures(p);
      if (Refused.empty())
        Refused = refusedConvention(p, Modules);
      V binding = Failed ? V(O{{"kind", "UNSUPPORTED"},
                               {"reason", "failed GlobalISel compilation"}})
                  : !Refused.empty()
                      ? V(O{{"kind", "UNSUPPORTED"}, {"reason", Refused}})
                  : !InterfaceGap.empty()
                      ? V(O{{"kind", "UNSUPPORTED"}, {"reason", InterfaceGap}})
                      : bindGMIR(p, analysis, Location, Profile, FileDiff);
      auto LimitObservations = [&](O &Binding, bool Hide) {
        for (auto *Program : {&Binding, Binding.getObject("refutation")})
          if (Program) {
            if (Hide)
              Facts.hidePrivateMemory(*Program);
            Facts.limitChoices(*Program);
            Facts.statePointers(*Program);
          }
      };
      LimitObservations(*binding.getAsObject(), /*Hide=*/true);
      auto kind = str(obj(binding), "kind");
      auto BindingFile = "binding-" + std::to_string(i) + ".json";
      if (!InterfaceSpec.empty())
        stateInterfaceTarget(o, BindingFile, *binding.getAsObject());
      stateAccessFormat(o, BindingFile, *binding.getAsObject());
      artifact(o, BindingFile, bytes(binding) + "\n");
      if (kind == "UNSUPPORTED" || kind == "UNKNOWN") {
        Drain();
        bool Right = Location.getString("side") == "new";
        auto File = o.source;
        if (FileDiff || str(obj(req), "mode") == "expectation")
          File = o.out / (Right ? "right.mir" : "input.mir");
        else if (o.replay)
          File = o.out / (diff && Right            ? "right.mir"
                          : flag(obj(req), "file") ? "input.mir"
                                                   : "input.ll");
        else if (str(obj(req), "mode") == "offline")
          File /= Build + (Right ? ".after.mir" : ".before.mir");
        else if (diff && Right)
          File = o.other;
        bool Structural = Location.getArray("gaps");
        Diagnostic Gap(Structural          ? "analysis"
                       : kind == "UNKNOWN" ? "proof"
                                           : "semantics",
                       Structural          ? "SSA_COVERAGE"
                       : kind == "UNKNOWN" ? "PROOF_LIMIT"
                                           : "UNSUPPORTED_BINDING",
                       File.native());
        for (auto &Entry : Location)
          Gap.Fields[Entry.first] = std::move(Entry.second);
        Gap.Fields["function"] = fn;
        Gap.Fields["pair"] = i;
        Gap.Fields["pass"] = str(obj(req), "pass");
        Gap.Fields["run"] = str(obj(req), "run");
        Gap.Fields["binding"] = kind;
        Gap.emit(str(obj(binding), "reason"));
      }
      if (kind == "NO_GMIR_CHANGE") {
        unchanged.push_back(fn);
        continue;
      }
      bool InWorker = false;
      if (Jobs > 1 && audited && needsModel && kind != "UNKNOWN" &&
          kind != "UNSUPPORTED") {
        // A slow first function must not leave a slot idle. Keep completed
        // workers in input order until their diagnostics and claims are due.
        waitForSlot(Running, Jobs, Collect);
        // A repeated statement must use the first local theorem and its
        // original claim path, including during strict replay.
        std::set<std::string> Statements;
        if (const auto *Regions = obj(binding).getArray("regions"))
          for (const auto &Region : *Regions)
            if (const auto *Dag = obj(Region).get("dag")) {
              auto Statement = bytes(*Dag);
              if (!localClaims.count(Statement))
                Statements.insert(std::move(Statement));
            }
        if (hasPendingStatement(Statements))
          Drain();

        auto Dir = o.tmp / ("pair-" + std::to_string(i));
        pid_t Child = startWorker(Dir, fn, std::move(Statements));
        if (Child > 0) {
          ++Running;
          continue;
        }
        if (Child < 0) {
          Drain();
          Jobs = 1;
        } else {
          expected.clear();
          InWorker = true;
          o.tmp = Dir;
        }
      }
      O NewClaims;
      O row{{"pairCheck", diff && !Logged ? "not-run" : "pass"},
            {"captureSource", Pipeline ? "llvm-pipeline"
                              : FromIR || !o.Comparison.empty() ? "llvm-stops"
                              : Logged ? "paired-replay"
                              : diff   ? "supplied"
                                       : "native"},
            {"comparison", Comparison},
            {"direction", "new_refines_old"},
            {"index", i},
            {"binding", sha(bytes(binding))}};
      row["structural"] = O{{"regions", array(analysis, "regions").size()},
                            {"ports", array(analysis, "ports").size()},
                            {"gaps", A(array(analysis, "gaps"))}};
      if (Profile != "auto")
        row["requestedProfile"] = Profile.str();
      // The facts that the claims do not use, for each side.
      if (Facts.any())
        row["irFacts"] = O{{"old", Facts.names(0)}, {"new", Facts.names(1)}};
      if (!Facts.Machine.empty())
        row["machineFacts"] = A(Facts.Machine);
      if (const auto *Fields = InterfaceSpec.getArray("facts"))
        row["interface"] = O{{"inputs", field(InterfaceSpec, "inputs")},
                             {"facts", A(*Fields)},
                             {"results", field(InterfaceSpec, "results")}};
      std::string status = kind;
      auto RecordReverse = [&](O Reverse, const std::string &ReverseStatus) {
        Reverse["status"] = ReverseStatus;
        row["forwardStatus"] = status;
        row["reverse"] = std::move(Reverse);
        row["direction"] = "both";
        row["comparison"] = "equivalence";
        if (ReverseStatus == "REFUTED" || status == "REFUTED")
          status = "REFUTED";
        else if (ReverseStatus == "TIMEOUT" || status == "TIMEOUT")
          status = "TIMEOUT";
        else if (ReverseStatus == "UNKNOWN" || status == "UNKNOWN")
          status = "UNKNOWN";
        else if (ReverseStatus == "LICENSED")
          status = "LICENSED";
        row["conclusion"] = o.Total              ? "total_on_admissible_inputs"
                            : status == "PROVED" ? "behavioral_equivalence"
                            : status == "LICENSED" ? "licensed_equivalence"
                            : status == "REFUTED"  ? "counterexample"
                                                   : "unresolved";
        row["basis"] = status == "REFUTED" ? "function-refutation"
                       : isOpen(status)    ? "incomplete"
                                           : "two-function-theorems";
      };
      if (o.diffOnly && !Failed)
        status = "GMIR_CHANGE";
      else if (o.Total &&
               (kind == "Branch" || kind == "Selected" || kind == "Memory" ||
                kind == "Choice" || obj(binding).getObject("wave") ||
                obj(binding).get("sourceNumberChoices") ||
                obj(binding).get("opaque") || obj(binding).get("freeOrder") ||
                obj(binding).getString("frexp") == "source-specialization")) {
        status = "UNSUPPORTED";
        row["reason"] = "totality requires a deterministic scalar program";
      } else if (kind == "ValueSlice") {
        // Keep the function unresolved even on a successful value proof.
        status = "UNSUPPORTED";
        auto &B = obj(binding);
        row["reason"] =
            B.getArray("effects")
                ? "stack and memory effects outside value slice"
                : "NEON status and exceptional state outside value slice";
        O Slice{{"direction", "new_refines_old"},
                {"entry", field(B, "entry")},
                {"returns", field(B, "returns")},
                {"observations", field(B, "observations")}};
        if (!needsModel)
          bindModel();
        needsModel = true;
        Slice["status"] = prove(B, Slice, i, false, true);
        row["valueSlice"] = std::move(Slice);
      } else if (kind == "Selected") {
        if (!needsModel)
          bindModel();
        needsModel = true;
        auto &B = obj(binding);
        row["semanticProfile"] = field(B, "selected");
        for (const auto *Key : {"target", "features", "entry", "returns",
                                "observations", "assumptions"})
          row[Key] = field(B, Key);
        if (B.get("waveSize"))
          row["waveSize"] = field(B, "waveSize");
        row["semanticKey"] = sha(bytes(binding));
        status = prove(B, row, i);
        if (!flag(obj(req), "forward") &&
            (str(obj(req), "mode") == "expectation" || !o.Comparison.empty())) {
          O Reverse{{"direction", "old_refines_new"}};
          std::string Back = "UNKNOWN";
          if (B.getString("selected") == "machine-v1" || B.get("conditions")) {
            O Swapped = B;
            std::swap(Swapped["old"], Swapped["new"]);
            Back = prove(Swapped, Reverse, i, true);
          } else if (B.getObject("dag")) {
            // Recompute byte choices and the witness in the other direction.
            auto Swapped = bindRegisterBytes(object(obj(p.old), "facts"),
                                             object(obj(p.now), "facts"), true);
            require(Swapped.has_value(), "missing reverse byte binding");
            Back = prove(*Swapped, Reverse, i, true);
          } else {
            Reverse["reason"] = "instruction lowering has no reverse theorem";
          }
          RecordReverse(std::move(Reverse), Back);
        }
      } else if (kind == "Branch" || kind == "Control" || kind == "Memory" ||
                 kind == "Choice") {
        if (!needsModel)
          bindModel();
        needsModel = true;
        auto &b = obj(binding);
        status = prove(b, row, i);
        row["semanticKey"] = sha(bytes(binding));
        if (kind == "Branch") {
          row["composition"] = "branch-context";
          for (const auto *Key : {"mi", "block", "width", "old", "new"})
            row[Key] = field(b, Key);
        } else if (kind == "Control") {
          row["composition"] = "block-lockstep";
          row["blocks"] = array(b, "blocks").size();
        } else if (kind == "Memory") {
          auto Model = str(object(b, "memory"), "model");
          row["composition"] =
              Model == "sequential" ? "sequential-memory" : Model;
          row["memory"] = field(b, "memory");
        } else if (isFPChoiceProgram(b) ||
                   b.getString("profile") == "amdgpu-fp-cfg/v1") {
          row["composition"] = "fp-choice";
          if (b.get("entryPolicy")) {
            row["entryPolicy"] = field(b, "entryPolicy");
            row["widths"] = field(b, "widths");
          }
          if (b.getString("profile") == "amdgpu-fp-cfg/v1")
            row["blocks"] = arr(array(b, "effects")[0]).size();
          for (const auto *Key : {"profile", "entry", "exit", "environment"})
            row[Key] = field(b, Key);
        } else if (b.get("insert")) {
          row["composition"] = "scalable-insert";
          for (const auto *Key : {"profile", "entry", "exit", "insert"})
            row[Key] = field(b, Key);
        } else {
          row["composition"] = b.getString("fixChoices") == "freeze"
                                   ? "choice-freeze"
                               : b.get("fixExtensions") ? "choice-extension"
                               : b.get("fixChoices")    ? "choice-value"
                                                        : "choice-lockstep";
          row["coverage"] = "partial";
          row["gaps"] = A{O{{"name", "nondeterministic-value"}}};
        }
        if (!flag(obj(req), "forward")) {
          O reverse = b;
          if (needsReverseBinding(b)) {
            // Target coins and source witnesses are directional. Rebuild the
            // whole program, which uses no matched regions or cuts.
            O ReverseLocation;
            auto Back = bindGMIR({p.identity, p.now, p.old}, analysis,
                                 ReverseLocation, Profile, FileDiff);
            reverse = std::move(*Back.getAsObject());
            LimitObservations(reverse,
                              Facts.PrivateEnds && reverse.getObject("memory"));
          } else if (kind == "Branch") {
            std::swap(reverse["old"], reverse["new"]);
          } else if (kind == "Memory" &&
                     object(b, "memory").getString("model") ==
                         "aarch64-neon-interleave") {
            (*reverse.getObject("dag"))["reverse"] = true;
          } else if (kind != "Control") {
            reverseEffects(reverse);
          } else {
            if (const auto *Order = b.getArray("blockOrder")) {
              A Blocks, Inverse = *Order;
              for (unsigned J = 0; J < Order->size(); ++J) {
                unsigned K = integer((*Order)[J]);
                Blocks.push_back(array(b, "blocks")[K]);
                Inverse[K] = J;
              }
              reverse["blocks"] = std::move(Blocks);
              reverse["blockOrder"] = std::move(Inverse);
            }
            std::swap(reverse["oldConst"], reverse["newConst"]);
            for (auto &v : *reverse.getArray("blocks")) {
              auto &block = *v.getAsObject();
              // The inverse of a complement is a complement too.
              for (const char *Key : {"inputs", "outputs", "flipInputs"})
                if (auto *Pairs = block.getArray(Key))
                  for (auto &Rel : *Pairs) {
                    auto &Pair = *Rel.getAsArray();
                    std::swap(Pair[1], Pair[2]);
                  }
              for (auto suffix : {"", "Edges", "Condition"})
                std::swap(block[std::string("old") + suffix],
                          block[std::string("new") + suffix]);
              if (block.getObject("reverseDag")) {
                std::swap(block["dag"], block["reverseDag"]);
                continue;
              }
              auto &d = object(block, "dag");
              A roots;
              for (auto &pair : array(d, "outputs"))
                roots.push_back(A{arr(pair)[1], arr(pair)[0]});
              auto dag =
                  Canonical{array(d, "nodes")}.dag(array(d, "inputs"), roots);
              block["dag"] = std::move(dag);
            }
          }
          O rev{{"direction", "old_refines_new"}};
          std::string ReverseStatus;
          if (reverse.getString("kind") == kind) {
            ReverseStatus = prove(reverse, rev, i, true);
          } else {
            ReverseStatus = "UNKNOWN";
            rev["reason"] = reverse.getString("reason")
                                .value_or("unresolved reverse choice binding")
                                .str();
          }
          RecordReverse(std::move(rev), ReverseStatus);
        }
      } else if (kind == "Rule") {
        if (!needsModel)
          bindModel();
        needsModel = true;
        auto &b = obj(binding);
        status = prove(b, row, i);
        if (FileDiff) {
          auto *Plan = b.getObject("slice");
          if (Plan && Plan->getArray("segments")) {
            row["proofPlan"] = "region-sequence";
            row["segments"] = array(*Plan, "segments").size();
          } else {
            row["proofPlan"] = Plan ? "single-region" : "whole-program";
          }
        }
        row["semanticKey"] = sha(
            bytes(A{field(b, "profile"), field(b, "entry"), field(b, "exit"),
                    field(b, "direction"), field(b, "dag")}));
        if (!flag(obj(req), "forward")) {
          auto &dag = object(b, "dag");
          A roots;
          for (auto &v : array(dag, "outputs"))
            roots.push_back(A{arr(v)[1], arr(v)[0]});
          O reverse{{"dag", Canonical{array(dag, "nodes")}.dag(
                                array(dag, "inputs"), roots)}};
          if (auto *Back = b.getObject("reverseDag")) {
            reverse["dag"] = O(*Back);
            reverse["reverseDag"] = O(dag);
          }
          if (b.get("interface"))
            for (const auto *Key : {"dag", "reverseDag"})
              if (auto *Dag = reverse.getObject(Key))
                (*Dag)["guard"] = field(dag, "guard");
          // Copy each key that limits a claim or its assumptions.
          for (const auto *Key :
               {"wave", "ldsSize", "workitemX", "frexp", "sourceNumberChoices",
                "opaque", "launch", "freeOrder", "openRanges", "copies",
                "atomics", "interface", "inputs", "undeclaredBits", "ranged"})
            if (const auto *Context = b.get(Key))
              reverse[Key] = *Context;
          auto &programs = array(b, "programs");
          reverse["programs"] = A{programs[1], programs[0]};
          if (auto *cut = b.getObject("slice")) {
            O swapped = *cut;
            auto flip = [](O &piece) {
              auto &sub = object(piece, "dag");
              auto &ends = arr(array(sub, "outputs")[0]);
              auto reversed = Canonical{array(sub, "nodes")}.dag(
                  array(sub, "inputs"), A{V(A{ends[1], ends[0]})});
              piece["dag"] = std::move(reversed);
            };
            if (auto *steps = swapped.getArray("segments")) {
              std::swap(swapped["oldConstants"], swapped["newConstants"]);
              for (auto &v : *steps) {
                auto &step = *v.getAsObject();
                std::swap(step["old"], step["new"]);
                flip(step);
              }
            } else
              flip(swapped);
            reverse["slice"] = std::move(swapped);
          }
          O rev{{"direction", "old_refines_new"}};
          auto back = prove(reverse, rev, i, true);
          RecordReverse(std::move(rev), back);
        }
      } else
        row["reason"] = str(obj(binding), "reason");
      for (const auto *Key :
           {"ldsSize", "workitemX", "frexp", "opaque", "freeOrder",
            "openRanges", "copies", "atomics", "approximate"})
        if (const auto *Context = obj(binding).get(Key))
          row[Key] = *Context;
      // The names of the operations and the limits of a launch are not in the
      // expression graph.
      if (row.get("opaque") || obj(binding).get("launch"))
        row["semanticKey"] = sha(bytes(binding));
      if (const auto *Wave = obj(binding).getObject("wave")) {
        row["wave"] = O(*Wave);
        if (status == "REFUTED")
          (*row.getObject("wave"))["witnessEntry"] =
              "all active, replicated inputs";
        row["semanticKey"] = sha(bytes(binding));
      }
      if (row.get("admissible"))
        row["semanticKey"] =
            sha(bytes(A{"total_on_admissible_inputs", field(row, "binding"),
                        field(row, "admissible")}));
      if (!o.diffOnly && status != "UNSUPPORTED" &&
          obj(binding).getArray("regions")) {
        auto &b = obj(binding);
        auto forward = row.getString("forwardStatus").value_or(status);
        A results;
        std::set<std::string> distinct;
        for (auto &v : array(b, "regions")) {
          auto &local = obj(v);
          O item{{"id", num(local, "region")}, {"status", "UNSUPPORTED"}};
          if (auto *d = local.get("dag")) {
            auto statement = bytes(*d);
            distinct.insert(statement);
            bool sameRule = (kind == "Rule" &&
                             (*d == field(b, "dag") || b.getObject("slice"))) ||
                            (kind == "Choice" && *d == field(b, "dag"));
            // An input of a region can be poison. A proof under the entry
            // contract does not prove its rule.
            if (sameRule && forward == "PROVED" && !row.get("entryPolicy")) {
              item["status"] = "REGION_PROVED";
              item["claim"] = field(row, "claim");
            } else if (sameRule && !o.Total && !b.getObject("slice") &&
                       forward == "REFUTED") {
              item["status"] = "REGION_REFUTED";
              item["claim"] = field(row, "claim");
              item["witness"] = field(row, "witness");
              if (const auto *Search = row.get("witnessSearch"))
                item["witnessSearch"] = *Search;
            } else if (kind != "UNKNOWN" &&
                       array(obj(*d), "nodes").size() <= 128) {
              auto [it, fresh] = localClaims.try_emplace(statement);
              if (fresh) {
                auto &answer = it->second;
                auto verdict = prove(local, answer, i, false, true);
                answer["status"] =
                    isOpen(verdict) ? verdict : "REGION_" + verdict;
                if (InWorker)
                  NewClaims[statement] = O(answer);
              }
              item = it->second;
              item["id"] = num(local, "region");
            } else {
              item["status"] = "UNKNOWN";
              item["reason"] = "local DAG limit";
            }
            item["statementKey"] = sha(statement);
          }
          if (kind == "UNKNOWN") {
            item["status"] = "UNKNOWN";
            item["reason"] = str(b, "reason");
          }
          item["scope"] = "ValueSlice";
          auto &members = object(local, "members");
          item["oldOps"] = array(members, "old").size();
          item["newOps"] = array(members, "new").size();
          item["instanceKey"] =
              sha(bytes(A{field(row, "binding"), field(local, "region")}));
          results.push_back(std::move(item));
        }
        row["uniqueGoals"] = distinct.size();
        row["regions"] = std::move(results);
      }
      if (InterfaceSpec.get("guard"))
        interfacePremises(row, status, InterfaceSpec, InterfaceLines);
      row["status"] = status;
      if (InWorker)
        sendAnswer(o, std::move(row), std::move(NewClaims));
      Record(fn, std::move(row));
    }
    Drain();
    if ((functions.empty() ||
         ((o.PR || !o.BaseLLC.empty()) && !unchanged.empty())) &&
        r.Modules.empty())
      counts["NO_GMIR_CHANGE"] = unchanged.size();
    if (!r.Modules.empty()) {
      A Modules;
      for (const auto &Entry : r.Modules) {
        O Row = Entry.identity;
        Row["old"] = field(obj(Entry.old), "order");
        Row["new"] = field(obj(Entry.now), "order");
        StringRef Status = Entry.old == Entry.now ? "NO_GMIR_CHANGE"
                           : o.diffOnly           ? "GMIR_CHANGE"
                                                  : "UNSUPPORTED";
        Row["status"] = Status;
        if (Status == "UNSUPPORTED")
          Row["reason"] =
              "module transformation requires interprocedural semantics";
        counts[Status] = counts.getInteger(Status).value_or(0) + 1;
        Modules.push_back(std::move(Row));
      }
      run["modules"] = std::move(Modules);
    }
    if (!diff)
      run["native"] = O(r.header);
    // Emit a combined dump only when it represents one coherent module.
    // Otherwise each invocation still has both endpoints in the checked run.
    if (!diff && !RepeatedFunction &&
        (r.Modules.empty() || (r.Modules.size() == 1 && r.pairs.empty()))) {
      for (bool Old : {true, false}) {
        if (!r.pairs.empty()) {
          auto Module = [Old](const Pair &P) -> const V & {
            return field(obj(Old ? P.old : P.now), "module");
          };
          if (llvm::any_of(r.pairs, [&](const Pair &P) {
                return Module(P) != Module(r.pairs.front());
              }))
            continue;
        }
        auto Path = o.tmp / "dump";
        const auto *Name = Old ? "old.mir" : "new.mir";
        require(!execute({(o.bin / "mir-check").string(), "dump",
                          (o.out / "input.run").string(), Old ? "old" : "new"},
                         Path),
                "cannot dump captured module");
        artifact(o, Name, readFile(Path.native()));
        run[Old ? "base" : "head"] = O{{"dump", Name}};
      }
    }
    run["functions"] = std::move(functions);
    run["unchangedFunctions"] = std::move(unchanged);
    Verdict v;
    v.add(counts);
    auto summary = v.summary();
    for (const auto &Entry : object(run, "functions"))
      Verdict::countPremises(summary, obj(Entry.second));
    V result = O{{"format", "NativeEvidence/v1"},
                 {"engine", "llvm-cpp"},
                 {"request", sha(bytes(req))},
                 {"machine", sha(readFile(report.native()))},
                 {"run", r.digest},
                 {"counts", std::move(counts)},
                 {"runs", A{std::move(run)}},
                 {"summary", summary}};
    recordChecks(*result.getAsObject(), o);
    if (needsModel)
      (*result.getAsObject())["model"] = sha(bytes(identity));
    if (str(obj(req), "mode") == "offline")
      (*result.getAsObject())["offlineManifest"] =
          sha(readFile((o.out / "capture.json").native()));
    artifact(o, "report.json", bytes(result) + "\n");
    return result;
  }

  int run(std::vector<unsigned> Numbers) {
    const Options base = opt;
    Diagnostic Context(base.replay ? "replay" : "request",
                       base.replay ? "REPLAY_FAILED" : "INVALID_REQUEST",
                       (base.replay ? base.out : base.source).native());
    if (base.replay)
      inventory(base.out);
    if (base.command == "validate")
      return validate();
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
        return finish(base, verifyPulls(base, Numbers));
      }
      bool PRRequest =
          Format == "NativePRRequest/v1" || Format == "NativePRRequest/v2";
      require(base.PRTools.empty() || PRRequest,
              "--pr-tools requires PR evidence");
      if (Format == "NativeRewriteRequest/v1")
        return verifyRewrites(flag(obj(index), "equiv"),
                              flag(obj(index), "explain"), &obj(index));
      if (Format == "NativeTranslationRequest/v1")
        return validate();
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
      return finish(base, verifyPulls(base, Numbers));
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
    return finish(base, runJobs(base, Pull, jobs));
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
      expected.insert(Child.out);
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
      Session Check{Child};
      auto Report = Check.runJobs(Child, Pull, Jobs);
      if (Check.audited) {
        if (identity == V(nullptr))
          identity = std::move(Check.identity);
        else
          require(identity == Check.identity, "model changed between PRs");
        audited = true;
      }
      // The output of this command has its own checks, and the report has the
      // checks of the reports that it contains.
      LibraryRuns += Check.LibraryRuns;
      addStored(StoredChecks, Check.StoredChecks);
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
    artifact(Base, "request.json", bytes(O(Index)) + "\n");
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
    artifact(Base, "report.json", bytes(Result) + "\n");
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
      opt = Jobs.front();
      result = runOne();
    } else {
      V Index = PR ? Pull
                   : V(O{{"format", "RequestList/v1"}, {"count", Jobs.size()}});
      artifact(Base, "request.json", bytes(Index) + "\n");
      O counts;
      if (PR) {
        if (auto *Tests = PR->getArray("tests"))
          for (const auto &Test : *Tests)
            expected.insert(Base.out / str(obj(Test), "file"));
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
        opt = Job;
        std::string dir = "run-" + std::to_string(i++);
        opt.out /= dir;
        expected.insert(opt.out);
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
          artifact(opt, "right.mir", readFile(Job.other.native()));
        } else {
          auto Child = runOne();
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
          checkTranslation(readFile(Job.TranslationSource.native()),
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
      recordChecks(*result.getAsObject(), Base);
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
      artifact(Base, "report.json", bytes(result) + "\n");
    }
    return result;
  }

  int finish(const Options &Base, const V &Result) {
    require(inventory(Base.out) == expected, "unexpected evidence entries");
    if (audited)
      require(identity == model(Base), "model changed during proof");
    if (Base.replay) {
      O Answer{{"status", "ACCEPTED"},
               {"summary", field(obj(Result), "summary")}};
      addChecks(Answer);
      outs() << V(std::move(Answer)) << "\n";
      return 0;
    }
    outs() << Result << "\n";
    Verdict v;
    v.add(object(obj(Result), "counts"));
    if (const auto *Validation = obj(Result).getObject("validationCounts"))
      v.add(*Validation);
    return reportStatus(Base,
                        Base.strict ? v.status()
                        : v.refuted ? 4
                                    : 0,
                        field(obj(Result), "summary"));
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
      (o.command == "replay" &&
       llvm::none_of(Args, [](StringRef Arg) { return Arg == "--evidence"; })))
    return Session{o}.rewrite(Args);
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
  int Status = Session{o}.run(std::move(Numbers));
  cleanupWorkers();
  return Status;
}
} // namespace

} // namespace mir
int main(int argc, char **argv) { return mir::mainImpl(argc, argv); }
