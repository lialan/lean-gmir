//===- ProofRun.h - Shared proof attempts -----------------------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_PROOFRUN_H
#define GMIR_PROOFRUN_H

#include "Evidence.h"
#include "LeanCheck.h"
#include <map>
#include <optional>
#include <tuple>

namespace mir {
// The reasons of the verdict TIMEOUT. Each one names the limit that ended.
constexpr StringLiteral LeanLimit =
    "time limit of a Lean process: increase it with --lean-seconds";
constexpr StringLiteral BindLimit =
    "time limit of 180 seconds for the two functions of a rewrite: no option "
    "changes it";
constexpr StringLiteral CheckLimit =
    "time limit of 180 seconds for the check of a rewrite: no option changes "
    "it";
// The reason of a claim without a proof and without a special limit.
constexpr StringLiteral Undischarged =
    "kernel did not discharge the complete claim";
constexpr int IncompleteReplay = 9;
constexpr int ContradictoryPremises = 10;
constexpr StringLiteral IncompletePrefix = "replay did not finish: ";
// The attempts for one claim, in this order. LongProof runs only if Proof
// failed and the long step can change its answer.
enum class Attempt { Proof, Refutation, Cycle, LongProof, AssumedProof };

// Checks shared by the jobs of a command, including its function workers.
struct CommandChecks {
  // True if this session needed the library check and has its success. Before
  // that, only one function worker runs at a time. It makes the check and uses
  // the store, and its answer has the changes of this state.
  bool audited = false;
  // The real library checks of this command, and the key of each success that
  // it took from the store.
  unsigned LibraryRuns = 0;
  O StoredChecks;
  V identity = nullptr;
  bool SolverChecked = false;
  // The answers for the facts of earlier claims, and the claims about facts
  // that the kernel checked in this process.
  std::map<std::string, O> PremiseAnswers;
  std::set<std::string> PremiseClaims;
  // The triple and the CPU of the functions in each replayed comparison, by
  // the directory of its evidence.
  std::map<std::string, std::set<std::pair<std::string, std::string>>> Targets;
  O send() const;
  void receive(const O &Sent);
  void addChecks(O &Output) const;
  void recordChecks(O &Report, const Options &Opt) const;

  // Print the answer of a replay that accepted the evidence.
  void printReplay(const Options &Base, const O &Report) const;
  int finish(const Options &Base, const V &Result, const Evidence &Files);
};

struct ProofRun {
  CommandChecks &State;
  Options &opt;
  Evidence &Files;
  ProofRun(CommandChecks &State, Options &Opt, Evidence &Files)
      : State(State), opt(Opt), Files(Files) {}

  Strings bridge = {"python3", "-I", "-S",
                    (opt.root / "mir-infra/lean_bridge.py").string()};
  // Why the last Lean process ended before it could decide the claim.
  std::string Unfinished;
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
                    unsigned Seconds) const;

  void bindModel();
  KernelResult checkLean(const std::string &Source, std::string &Result,
                         bool Total, unsigned Seconds);
  StringRef installationError() const;
  void requireInstallation() const;
  void requireSolver();
  KernelResult kernel(const std::string &Source, std::string &Result,
                      bool Total, unsigned Seconds);
  bool needsLongStep(StringRef Response, bool Timeout) const;
  bool addFailure(A &Failures, std::optional<unsigned> &Deferred, Attempt Step,
                  bool Short, KernelResult Result,
                  const std::string &Response) const;
  KernelResult replayClaim(const std::string &Claim, std::string &Result,
                           bool Total, unsigned Seconds);
  KernelResult solve(std::string &Claim, std::string &Result,
                     std::string &Search, bool Total, unsigned Seconds);
  A laneWitness(const A &Pairs, A &Failures, std::string &Search);
  void audit(bool Replay);
  void recheckPremises(const V &Guard, const A &Widths, const A &Lines,
                       const O &Saved);
  O checkPremises(const V &Guard, const A &Widths, const A &Lines,
                  const O *Saved, bool Replay = false);
  static O refutedPremises();
};

V model(const Options &o);
std::string searchReason(const A &Failures, StringRef Otherwise);
void requireSearch(StringRef Reason);
bool isSearchReason(StringRef Reason);
bool isTimeReason(StringRef Reason);
StringRef openStatus(StringRef Reason);
bool isOpen(StringRef Status);
std::optional<A> printedList(StringRef Response, StringRef Key);
std::string restoreModel(std::string Claim, StringRef Saved);
bool hasLongStep(StringRef Claim);
std::string deferLongStep(StringRef Claim);
std::string restoreProof(std::string Claim, StringRef Saved);
void addSearch(O &Row, StringRef Claim, StringRef Search, const O *Saved);
O openWitness(const Twine &Why);
std::string rangedNames(const O &Binding);
std::string undischarged(const O &Binding);
bool recordLicence(O &Row, const O &Binding);
int reportStatus(const Options &Opt, int Code, const V &Summary);
int replayStatus(int Code, const V &Summary);
void countReplays(V &Summary, const O &Rows);
} // namespace mir

#endif
