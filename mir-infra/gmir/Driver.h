#pragma once
#include "Infra.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include <filesystem>
#include <optional>
namespace llvm {
class APInt;
class DataLayout;
} // namespace llvm
namespace mir {
namespace fs = std::filesystem;
using Strings = std::vector<std::string>;
struct OfflineInput {
  std::string Build, Hashes[2], LogHash, Log, Pass;
  unsigned Occurrence = 0;
  bool NewPM = false;
  // The recorded compiler commands.
  std::vector<Strings> Commands;
};
std::vector<OfflineInput> offlineInputs(StringRef Manifest,
                                        const fs::path &Dir);
struct Options {
  fs::path bin, root, out, tmp, source, other;
  fs::path Interface, Delta, BaseLLC, HeadLLC, TranslationSource, PRTools;
  // Disable the library store, proof reuse across runs, and reuse in the
  // replay of a new certificate. The claims about the
  // facts of a rewrite do not change, see PremiseClaims.
  bool NoCache = false;
  unsigned PR = 0;
  std::string Comparison, SourceStop, Stop;
  A Completed[2];
  bool FileDiff = false;
  std::string command, run, pass;
  std::string Profile = "auto";
  Strings sources;
  OfflineInput Offline;
  static constexpr unsigned DefaultLeanSeconds = 90;
  // The limit of one Lean process.
  unsigned LeanSeconds = DefaultLeanSeconds;
  // The limit of the queries that make a witness smaller. The default depends
  // on the size of the query, see leastModel in GMIR/Separate/Circuit.lean.
  std::optional<unsigned> WitnessQueries;
  // Use and remember successes of the library check, and make the real check
  // also if there is one. See LibraryStore.h.
  bool Store = true, CheckLibrary = false;
  // The complete evidence directory, or empty. `out` can be a part of it.
  fs::path Evidence;
  // The function whose binding fails in a test, see GMIR_TEST_BIND_ERROR.
  std::string TestBindError;
  bool Total = false;
  bool forward = false, replay = false, diffOnly = false, strict = false;
};
int runBatch(Options &Opt, std::vector<unsigned> Numbers);
std::string hexBits(const APInt &Bits);
[[noreturn]] void unsupportedRewrite(StringRef Reason);
// A check of an instruction that the parser and the verifier of LLVM accepted.
// It is not an error in the input, so a refusal is a limit of the tool.
void requireModel(bool OK, const Twine &Reason);
O inspectRewrite(const Options &Opt, StringRef Rewrite, StringRef Inputs);
O bindRewrite(const Options &Opt, StringRef Text, bool Reverse = false);
O parseInterface(const Options &Opt, StringRef Text);
// Select a library theorem or a word rule for the proof of a decoded rule.
O selectRewriteProof(const Options &Opt, O Binding);
// Why the decoder of selectRewriteProof rejects a rule, or no text. An error in
// selectRewriteProof ends the process and with it a batch of files.
std::string decodeProblem(const Options &Opt, const O &Dag);
// A plain rewrite as two functions with a virtual interface.
struct RewriteFunctions {
  // A feature that this form cannot state, or empty.
  std::string Declined;
  std::string Sides[2], Interface;
  V Guard = nullptr;
};
RewriteFunctions rewriteFunctions(StringRef Text);
/// The line of each fact of a rewrite in the order of \p Guard. Empty if the
/// text has another form.
A factLines(StringRef Text, const V &Guard);
/// The facts of a guard in their order.
A guardFacts(const V &Guard);
/// Lean source that looks for a defined input that satisfies the facts. Empty
/// if the facts have no such check.
std::string premiseQuery(const V &Guard, const A &Widths);
/// The proof that the input \p Answer satisfies the facts, or that the facts at
/// the positions \p Answer contradict each other.
std::string premiseClaim(const V &Guard, const A &Widths, bool Possible,
                         const A &Answer);
// Bind one direction of a rewrite on the function path.
O bindRewriteFunctions(const Options &Opt, StringRef Text, bool Reverse);
// The status and the reason of a rejected rewrite, or an empty object.
O checkRewrite(const Options &Opt, const std::filesystem::path &Source,
               O *Checked = nullptr);
O translationRules(const Options &Opt, StringRef IR, StringRef Dump,
                   std::string &Error);
A extractCombines(StringRef IncludeDir, StringRef Selector);
int analyzeTracking(const Options &Opt, ArrayRef<char *> Args);
void save(fs::path path, StringRef text);
int execute(Strings args, fs::path output, fs::path input = {},
            unsigned timeout = 180);
/// \p Seconds is the time limit of the process.
std::string describeCrash(StringRef Tool, int Status, StringRef Error,
                          unsigned Seconds);
/// True if the time limit of runCommand ended the process.
bool isExpired(int Status, StringRef Error);
/// The error of a step that has no claim, so it gives no verdict.
std::string stepLimit(StringRef Step, unsigned Seconds);
/// End a replay for a cause that says nothing about the evidence.
[[noreturn]] void stopReplay(StringRef Cause);
O parseRunText(StringRef Mode, StringRef Text);
/// The pass in the RUN line of a MIR input, or an error.
StringRef inferPipeline(StringRef Command, std::string &Pass);
Strings commands(StringRef Text, unsigned *RunCount = nullptr,
                 bool AllowSed = false);
bool hasIRTarget(StringRef Text);
O parseMIRText(StringRef Mode, StringRef Triple, StringRef Text);
O irInfo(StringRef Mode, StringRef Text);
O layoutFields(StringRef Layout);
bool supportsReferenceLayout(const DataLayout &DL);
std::string preparePassRun(Options &Job, bool MIR, StringRef Data);
StringRef compilerBackend(StringRef Arch);
StringRef checkBackend(StringRef Arch);
O snapshotStages(const O &Request);
O runOptions(StringRef Mode, StringRef Arch, ArrayRef<StringRef> Tokens);
StringRef checkSnapshot(StringRef Target, const O &Options, bool MIR,
                        bool Merged, bool Stdin, bool Output);
StringRef checkCombiner(StringRef Mode, StringRef Pipeline, StringRef Target,
                        StringRef Selector);
StringRef selectCombinerRules(StringRef Pipeline, StringRef Target,
                              StringRef Selector, std::string &Translated);
std::string parseCompilerArguments(StringRef Run, StringRef Pass, bool File,
                                   Strings &Args);
/// The process gets \p Environment, or the environment of this process.
int runCommand(const Strings &Args, fs::path Output, fs::path Input,
               unsigned Timeout, fs::path Log, std::string &Error,
               const Strings *Environment = nullptr);
StringRef parseFileCheck(ArrayRef<StringRef> Tokens, Strings &Prefixes,
                         O *Discovery = nullptr);
StringRef parseExpectation(StringRef Run, Strings &Args, Strings &Prefixes,
                           bool *Selects = nullptr);
StringRef prepareExpectation(const Options &Opt, StringRef Run, Strings &Args,
                             Strings &FileCheckArgs);
V prepareComparison(const Options &Opt, const O *Saved,
                    std::vector<Options> &Jobs, StringRef Main = {});
V request(const Options &opt);
void importPair(const Options &Opt, function_ref<void(unsigned)> Import,
                O &Failure);
Run capture(const Options &opt, const O &req, O &Failure);
} // namespace mir
