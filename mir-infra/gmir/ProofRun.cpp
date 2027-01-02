//===- ProofRun.cpp - Proof attempts shared by passes and rewrites --------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "ProofRun.h"
#include "Diagnostic.h"
#include "LibraryStore.h"
#include "Licence.h"
#include "Report.h"
#include "Workers.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Program.h"
#include <unistd.h>
#include <utility>

namespace mir {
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
// Lean checked a counterexample, but its text has an unexpected form. The claim
// stays open, and the other claims of the run keep their verdicts.
constexpr StringLiteral NoWitness = "the counterexample cannot be shown: ";
static bool isStopReason(StringRef Reason) {
  unsigned Status;
  return Reason.consume_front(StoppedLean) && !Reason.getAsInteger(10, Status);
}
// The reason of an unresolved claim. A checked counterexample stays one with
// more time, so its reason is first. Then a time limit is the cause if it ended
// one attempt or more, because a larger limit can change the answer. After
// that, an attempt in which Lean stopped.
std::string searchReason(const A &Failures, StringRef Otherwise) {
  std::string Limit, Stop;
  for (const auto &Failure : Failures) {
    auto Response = obj(Failure).getString("response").value_or("");
    auto Detail = Response.split(NoWitness).second.split('\n').first;
    if (!Detail.empty())
      return (NoWitness + Detail).str();
    if (obj(Failure).getBoolean("timeout").value_or(false) &&
        Limit != LeanLimit)
      Limit = (Response == BindLimit ? BindLimit : LeanLimit).str();
    auto Last = Response.rsplit('\n').second;
    if (isStopReason(Last))
      Stop = Last.str();
  }
  return !Limit.empty() ? Limit : !Stop.empty() ? Stop : Otherwise.str();
}
// Earlier versions gave UNKNOWN if the solver was missing. Such evidence has no
// answer for the claim, so replay does not accept or reject it.
void requireSearch(StringRef Reason) {
  if (Reason.contains("solver cadical not found at "))
    stopReplay("the run that made this evidence did not find the solver "
               "cadical: make the evidence again");
}
// A reason that depends on the run of a search and not on the claim.
bool isSearchReason(StringRef Reason) {
  if (isStopReason(Reason))
    return true;
  return Reason.consume_front(NoWitness) && !Reason.empty() &&
         !Reason.contains('\n');
}
// A reason of the verdict TIMEOUT for a claim.
bool isTimeReason(StringRef Reason) {
  return Reason == LeanLimit || Reason == BindLimit;
}
// The verdict of a claim without a proof and without a counterexample.
StringRef openStatus(StringRef Reason) {
  return isTimeReason(Reason) ? "TIMEOUT" : "UNKNOWN";
}
bool isOpen(StringRef Status) {
  return Status == "UNKNOWN" || Status == "TIMEOUT";
}
// A list that a checked claim printed after this key.
std::optional<A> printedList(StringRef Response, StringRef Key) {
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
std::string restoreModel(std::string Claim, StringRef Saved) {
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
bool hasLongStep(StringRef Claim) {
  return Claim.contains(LongStep) && !hasQuery(Claim) &&
         splitImports(Claim).second.starts_with("open ") &&
         Claim.size() + DeferLongStep.size() <= ClaimLimit;
}
std::string deferLongStep(StringRef Claim) {
  auto [Open, Body] = splitImports(Claim).second.split('\n');
  auto Start = Claim.drop_back(Body.size());
  return (Start + DeferLongStep + Body).str();
}
// Replay generates the attempt that Lean accepted. The caller compares the two
// texts.
std::string restoreProof(std::string Claim, StringRef Saved) {
  if (hasLongStep(Claim) &&
      splitImports(Saved).second.split('\n').second.starts_with(DeferLongStep))
    return deferLongStep(Claim);
  return Claim;
}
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
void addSearch(O &Row, StringRef Claim, StringRef Search, const O *Saved) {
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
O openWitness(const Twine &Why) {
  return O{{"refutation", true},
           {"timeout", false},
           {"response", (NoWitness + Why).str()}};
}
std::string rangedNames(const O &Binding) {
  std::string Names;
  for (const auto &Name : array(Binding, "ranged"))
    Names += (" " + *Name.getAsString()).str();
  return Names;
}
std::string undischarged(const O &Binding) {
  if (auto Flag = Binding.getString("ignoredFlag"))
    return ("no proof, and no counterexample because the tool has no model of "
            "a flag of the old side that can make the result poison: " +
            *Flag)
        .str();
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
  if (const auto *Sites = Binding.getArray("approximate")) {
    std::string Name = Sites->front().getAsString()->str();
    return (lacksDeviceModel(Binding)
                ? "no proof because a division of 25 to 32 bits needs the "
                  "device model of " +
                      Name + ", which is not in use for this CPU"
                : std::string("no proof")) +
           ", and no counterexample because the result of an approximate "
           "operation is not known: " +
           Name;
  }
  if (shortObjects(Binding))
    return "no proof, and no counterexample because the search does not know "
           "the limit of 32 bits for the object of a pointer in address space "
           "6 in a function with a floating-point operation, and the old side "
           "has two accesses through such a pointer";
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
  if (joinsAccesses(Binding) && findsUndefinedEnd(Binding) &&
      *array(Binding, "objectHoles")[0].getAsBoolean())
    return "no proof, and no counterexample in which the new side can access "
           "the bytes between two accesses of the old side: the pointers of "
           "these accesses are in one object";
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
// The proof can use a rewrite that a flag of the old side permits. Then the
// answer names each such flag, and it is not PROVED.
bool recordLicence(O &Row, const O &Binding) {
  auto Flags = licenceFlags(Binding);
  if (Flags.empty())
    return false;
  Row["licence"] = O{{"flags", std::move(Flags)}};
  return true;
}
// A replay that rejected a certificate or did not finish changes the exit
// code of the command, but not the verdict. A counterexample keeps its code.
int replayStatus(int Code, const V &Summary) {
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
int reportStatus(const Options &Opt, int Code, const V &Summary) {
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

// Count the states of the replays in the rows of a translation check.
void countReplays(V &Summary, const O &Rows) {
  for (const auto &KV : Rows)
    Verdict::countReplay(Summary, obj(KV.second));
}

ProofRun::ClaimKey ProofRun::claimKey(const std::string &Source, bool Total,
                                      unsigned Seconds) const {
  return {sha(bytes(State.identity)), Total, Seconds, Source};
}
void ProofRun::bindModel() {
  if (State.identity == V(nullptr))
    State.identity = model(opt);
  auto Model = bytes(State.identity) + "\n";
  require(!opt.replay || !isOtherRevision(opt, Model),
          "the evidence is from another revision of lean-gmir: make the "
          "evidence again");
  Files.artifact(opt, "model.json", Model);
}
KernelResult ProofRun::checkLean(const std::string &Source, std::string &Result,
                                 bool Total, unsigned Seconds) {
  auto Check = askLean(bridge, opt.tmp, Source, Result, Total, Seconds);
  Unfinished = std::move(Check.Unfinished);
  if (isStopReason(Unfinished)) {
    // searchReason reads the last line of an attempt.
    Result += "\n" + Unfinished;
    // A replay has its own diagnostic. `replay FILE` does not set opt.replay.
    if (!opt.replay && opt.command != "replay" && !IsOwnReplay)
      Diagnostic("proof", "LEAN_STOPPED", opt.source.native()).emit(Unfinished);
  }
  return Check.Result;
}
// The diagnostic if a program did not start, or if Lean could not load its
// library. This is an error of the installation and no answer for a claim.
StringRef ProofRun::installationError() const {
  StringRef Cause = Unfinished;
  return Cause.starts_with(NoStart)       ? "LEAN_START"
         : Cause.starts_with(NoSolver)    ? "SOLVER_START"
         : Cause.starts_with(LostLibrary) ? "LEAN_LIBRARY"
                                          : "";
}
void ProofRun::requireInstallation() const {
  auto Code = installationError();
  if (Code.empty())
    return;
  Diagnostic("proof", Code.str(), opt.source.native()).emit(Unfinished);
  std::exit(2);
}
// Look for the solver one time, before the first new claim. A proof does not
// need it, but a batch must not lose its answers at a later claim. If Lean
// does not start, the claim reports it.
void ProofRun::requireSolver() {
  if (std::exchange(State.SolverChecked, true))
    return;
  auto Args = bridge;
  Args.push_back("solver");
  auto Output = opt.tmp / "solver";
  std::string Error;
  // No function has an answer without the bridge, so this ends the run.
  if (!sys::findProgramByName(Args.front())) {
    Diagnostic::OnFatal = nullptr;
    require(false, "executable not found: " + Args.front());
  }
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
// Check a new claim.
KernelResult ProofRun::kernel(const std::string &Source, std::string &Result,
                              bool Total, unsigned Seconds) {
  requireSolver();
  auto Check = checkLean(Source, Result, Total, Seconds);
  requireInstallation();
  if (Accepted && Check == KernelResult::Checked)
    Accepted->try_emplace(claimKey(Source, Total, Seconds), Result);
  return Check;
}
// Tell if the complete proof can succeed after its first attempt failed. An
// attempt that did not end has no mark, so its answer is not known.
bool ProofRun::needsLongStep(StringRef Response, bool Timeout) const {
  return Timeout || !Unfinished.empty() || Response.contains(LongStepMark);
}
// Replace the short attempt in place when its complete proof fails.
// Return true if this timeout rules out an assumed proof.
bool ProofRun::addFailure(A &Failures, std::optional<unsigned> &Deferred,
                          Attempt Step, bool Short, KernelResult Result,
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
KernelResult ProofRun::replayClaim(const std::string &Claim,
                                   std::string &Result, bool Total,
                                   unsigned Seconds) {
  if (IsOwnReplay && Accepted) {
    auto It = Accepted->find(claimKey(Claim, Total, Seconds));
    if (It != Accepted->end()) {
      Result = It->second;
      Unfinished.clear();
      return KernelResult::Checked;
    }
  }
  auto Check = checkLean(Claim, Result, Total, Seconds);
  if (!Unfinished.empty())
    stopReplay(Unfinished);
  return Check;
}
// Check a claim. If it has a query, one process searches for the model, and
// a second one checks the claim with the last model that the first one
// printed. So a counterexample stays if the time limit ends the search.
// `Claim` then contains the model, and `Search` has the state of the search.
KernelResult ProofRun::solve(std::string &Claim, std::string &Result,
                             std::string &Search, bool Total,
                             unsigned Seconds) {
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
A ProofRun::laneWitness(const A &Pairs, A &Failures, std::string &Search) {
  std::string Response, Query = laneQuery(Pairs);
  bool Timeout = solve(Query, Response, Search, false, opt.LeanSeconds) ==
                 KernelResult::Timeout;
  auto Witness =
      json::parse(StringRef(Response).split("LANE ").second.split('\n').first);
  if (Witness && Witness->getAsArray())
    return std::move(*Witness->getAsArray());
  llvm::consumeError(Witness.takeError());
  if (Timeout || !Unfinished.empty())
    Failures.push_back(
        O{{"refutation", true}, {"timeout", Timeout}, {"response", Response}});
  return {};
}
void ProofRun::audit(bool Replay) {
  if (State.audited)
    return;
  auto Limit = [&](int Status, StringRef Step, unsigned Seconds,
                   const fs::path &Output) {
    auto Cause =
        missingLean(bridge, opt.tmp, Status, readFile(Output.native()));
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
      State.StoredChecks[LibraryStore::name(Kind)] = Key;
    return !Key.empty();
  };
  // Make a real check. Without a key, the bridge makes it, and nothing can be
  // stored. The bridge ends a check at the limit, and the second limit ends
  // the bridge. Return true if the programs of the key made the check.
  auto Check = [&](LibraryStore::Kind Kind, StringRef Step, unsigned Seconds) {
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
  pid_t Child = NeedsLibrary && NeedsTrust && Parallel ? startWorker(Dir) : -1;
  if (!Child) {
    opt.tmp = Dir;
    if (Trust())
      save(Dir / "keyed", "");
    ::_exit(0);
  }
  if (NeedsLibrary) {
    bool Keyed = Check(LibraryStore::Library, "library check", 1800);
    ++State.LibraryRuns;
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
  State.audited = true;
}
static constexpr StringLiteral NoPremiseCheck =
    "the tool has no check for these facts";

// The evidence of an undecided check has no proof. Make the check again, so
// that a change of the evidence cannot hide a contradiction. A limit gives no
// answer here, and it does not reject the evidence.
void ProofRun::recheckPremises(const V &Guard, const A &Widths, const A &Lines,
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
O ProofRun::checkPremises(const V &Guard, const A &Widths, const A &Lines,
                          const O *Saved, bool Replay) {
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
    auto Answer = Decide(Possible, array(*Saved, Possible ? "values" : "core"));
    auto Claim = str(Answer, "claim");
    require(!Saved->get("claim") || str(*Saved, "claim") == Claim,
            "premise claim mismatch");
    if (State.PremiseClaims.insert(Claim).second)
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
  auto [It, Fresh] = State.PremiseAnswers.try_emplace(Query + bytes(A(Lines)));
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
  checkLean(Query, Response, false, Seconds);
  RequireInstallation();
  auto Values = printedList(Response, "VALUES ");
  auto Core = printedList(Response, "CORE ");
  if (!Values && !Core)
    return Open("the solver gave no answer");
  Answer = Decide(Values.has_value(), Values ? *Values : *Core);
  auto Claim = str(Answer, "claim");
  auto Check = checkLean(Claim, Response, false, Seconds);
  RequireInstallation();
  if (Check != KernelResult::Checked) {
    Answer.erase("values");
    return Open(Values ? "Lean did not accept the input of the solver"
                       : "the solver found no input with defined values that "
                         "satisfies these facts, but Lean has no proof");
  }
  State.PremiseClaims.insert(Claim);
  return Answer;
}
// The counterexample of a refuted claim satisfies the facts.
O ProofRun::refutedPremises() {
  return O{{"status", "satisfiable"}, {"basis", "counterexample"}};
}

// The state that a worker can change if it runs alone. The parent makes the
// identity of the model before it starts a worker.
O CommandChecks::send() const {
  O Answers;
  for (const auto &[Query, Answer] : PremiseAnswers)
    Answers[Query] = O(Answer);
  return O{{"audited", audited},
           {"libraryRuns", LibraryRuns},
           {"storedChecks", O(StoredChecks)},
           {"solverChecked", SolverChecked},
           {"premiseAnswers", std::move(Answers)},
           {"premiseClaims", A(PremiseClaims)}};
}
void CommandChecks::receive(const O &Sent) {
  audited = flag(Sent, "audited");
  LibraryRuns = num(Sent, "libraryRuns");
  StoredChecks = object(Sent, "storedChecks");
  SolverChecked = flag(Sent, "solverChecked");
  for (const auto &[Query, Answer] : object(Sent, "premiseAnswers"))
    PremiseAnswers.try_emplace(Query.str(), obj(Answer));
  for (const auto &Claim : array(Sent, "premiseClaims"))
    PremiseClaims.insert(Claim.getAsString()->str());
}

// Add the checks of this command to its output.
void CommandChecks::addChecks(O &Output) const {
  Output["libraryChecks"] = LibraryRuns;
  if (!StoredChecks.empty())
    Output["storedChecks"] = O(StoredChecks);
}
// Add the checks to a report of the evidence. A replay makes its own checks,
// so it keeps the entry of the run that made the evidence. The entry is not a
// reason to accept something, but it must have a form that a run can write.
void CommandChecks::recordChecks(O &Report, const Options &Opt) const {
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
int CommandChecks::finish(const Options &Base, const V &Result,
                          const Evidence &Files) {
  require(inventory(Base.out) == Files.expected, "unexpected evidence entries");
  if (audited)
    require(identity == model(Base), "model changed during proof");
  if (Base.replay) {
    printReplay(Base, obj(Result));
    return 0;
  }
  outs() << Result << "\n";
  Verdict v;
  v.add(object(obj(Result), "counts"));
  if (const auto *Validation = obj(Result).getObject("validationCounts"))
    v.add(*Validation);
  return reportStatus(Base,
                      Base.strict || v.ToolErrors ? v.status()
                      : v.refuted                 ? 4
                                                  : 0,
                      field(obj(Result), "summary"));
}
} // namespace mir
