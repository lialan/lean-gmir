//===- PassRun.cpp - Verify one captured pass -----------------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "PassRun.h"
#include "Diagnostic.h"
#include "IRFacts.h"
#include "Licence.h"
#include "Projection.h"
#include "ProofRun.h"
#include "Report.h"
#include "Workers.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include <algorithm>
#include <fstream>
#include <map>
#include <unistd.h>
#include <utility>

namespace mir {
// Write the fixed target values of an interface into the binding. The captured
// facts have the target of the parser, and a claim does not name these values.
static void stateInterfaceTarget(const Options &Opt, const std::string &Name,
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

// Bound the total text retained by the batch. A miss always runs Lean.
void RunProofs::remember(ProofRun::ClaimKey Key, StringRef Response) {
  size_t Size = std::get<3>(Key).size() + Response.size();
  if (Size <= Remaining &&
      Pending.try_emplace(std::move(Key), Response.str()).second)
    Remaining -= Size;
}

// Return only this worker's new proofs in its private reply.
A RunProofs::workerProofs() const {
  A Results;
  for (const auto &[Key, Response] : Pending) {
    const auto &[Model, Total, Seconds, Source] = Key;
    Results.push_back(A{Model, Total, Seconds, Source, Response});
  }
  return Results;
}

void RunProofs::collect(const A &Proofs) {
  for (const auto &Proof : Proofs) {
    const auto &Fields = arr(Proof);
    remember({Fields[0].getAsString()->str(), *Fields[1].getAsBoolean(),
              integer(Fields[2]), Fields[3].getAsString()->str()},
             *Fields[4].getAsString());
  }
}

namespace {
struct PassRun : ProofRun {
  ModuleCache &Modules;
  StringRef Manifest;
  RunProofs *Proofs;
  PassRun(CommandChecks &State, Options &Opt, Evidence &Files,
          ModuleCache &Modules, StringRef Manifest, RunProofs *Proofs)
      : ProofRun(State, Opt, Files), Modules(Modules), Manifest(Manifest),
        Proofs(Proofs) {}

  KernelResult checkProof(std::string &Claim, std::string &Response,
                          std::string &Search, bool Total, unsigned Seconds) {
    auto Key = claimKey(Claim, Total, Seconds);
    auto It = Proofs->Completed.find(Key);
    if (It != Proofs->Completed.end()) {
      Response = It->second;
      Unfinished.clear();
      return KernelResult::Checked;
    }
    auto Result = solve(Claim, Response, Search, Total, Seconds);
    if (Result == KernelResult::Checked && Claim == std::get<3>(Key))
      Proofs->remember(std::move(Key), Response);
    return Result;
  }

  std::string Function;
  // The facts of the current pair.
  IRFacts Facts;
  // In a worker of a new run, the file that tells the parent which parts of
  // the function began and ended. See toolError.
  fs::path Steps;
  void step(const Twine &Line) {
    if (!Steps.empty())
      std::ofstream(Steps, std::ios::app) << (Line + "\n").str();
  }
  // The reason of a function whose worker has no answer. It is only text: no
  // field of the row has the status of a part that ended. The worker can stop
  // during a write, so ignore an incomplete line.
  static std::string toolError(const WorkerResult &Worker) {
    auto File = Worker.Dir / "steps";
    auto Text = fs::exists(File) ? readFile(File.native()) : std::string();
    std::string Current, Ended;
    SmallVector<StringRef> Lines;
    StringRef(Text).rsplit('\n').first.split(Lines, '\n', -1, false);
    if (StringRef(Text).contains('\n'))
      for (auto Line : Lines) {
        auto [Word, Rest] = Line.split(' ');
        if (Word == "begin") {
          Current = Rest;
          continue;
        }
        auto [Part, Status] = Rest.split(' ');
        Current.clear();
        Ended += ("; the direction " + Part + " ended with " + Status).str();
      }
    auto Where = Current == "regions" ? std::string(" in the regions")
                 : Current.empty()    ? std::string()
                                      : " in the direction " + Current;
    return "error of the tool" + Where + ": " + Worker.Error + Ended;
  }
  // Make each binding in a child process, and return the error of each pair
  // whose binding failed. After an error, a new child continues with the next
  // pair.
  std::map<unsigned, std::string>
  bindingErrors(unsigned Count, function_ref<void(unsigned)> Bind) {
    std::map<unsigned, std::string> Errors;
    for (unsigned First = 0; First < Count; ++First) {
      auto Dir = opt.tmp / ("bindings-" + std::to_string(First));
      pid_t Child = startWorker(Dir);
      // Without a child, an error ends the run.
      if (Child < 0)
        break;
      if (Child == 0) {
        reportToParent(Dir);
        for (unsigned I = First; I < Count; ++I) {
          std::ofstream(Dir / "pair", std::ios::binary) << I << '\n';
          Bind(I);
        }
        ::_exit(0);
      }
      auto Worker = finishWorker("binding worker stopped", /*Contain=*/true);
      if (Worker.Error.empty()) {
        fs::remove_all(Dir);
        break;
      }
      unsigned Pair;
      require(!StringRef(readFile((Dir / "pair").native()))
                      .trim()
                      .getAsInteger(10, Pair) &&
                  Pair >= First && Pair < Count,
              "binding worker stopped");
      fs::remove_all(Dir);
      Errors[Pair] =
          "error of the tool in the model of the function: " + Worker.Error;
      First = Pair;
    }
    return Errors;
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
  std::string prove(const O &Binding, O &Row, unsigned I, bool Reverse = false,
                    bool Local = false) {
    if (Local)
      return proveReadings(Binding, Row, I, Reverse, Local);
    StringRef Direction = Reverse ? "old_refines_new" : "new_refines_old";
    step("begin " + Direction);
    auto Status = proveReadings(Binding, Row, I, Reverse, Local);
    step("end " + Direction + " " + Status);
    return Status;
  }
  // If the readings of an undefined value differ, a proof and a counterexample
  // have different program pairs (bindGMIR).
  std::string proveReadings(const O &Binding, O &Row, unsigned I, bool Reverse,
                            bool Local) {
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
    // LLVM does not give the result of the device either, so an old site with it
    // has no value.
    const auto *Sites = binding.getArray("approximate");
    if (!Sites)
      Sites = binding.getArray("deviceResult");
    if (Sites && reverse) {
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
      // The model has more results than the device. A "deviceResult" is one of
      // the permitted results, so its counterexample is right for both models.
      if (binding.get("approximate"))
        return false;
      // The old result can be poison, and then each new result is permitted.
      if (binding.get("ignoredFlag"))
        return false;
      const auto *Atomics = binding.getObject("atomics");
      return !Atomics || !Atomics->get("open");
    };
    // Try the claim for each entry state first. If it has no proof and no
    // counterexample with defined live-ins, assume the entry contract.
    std::optional<O> Restricted;
    if (!Total && !local)
      Restricted = binding.getArray("effects") ? joinEntryLanes(binding)
                                               : assumeEntryPolicy(binding);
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
                       ? effectSource(Assumed ? *Restricted : binding, Negative,
                                      Inputs, Choices)
                   : Negative && !binding.get("ranged") &&
                           (Total || CFG || binding.getObject("slice") ||
                            TrapSearch || Stated || Pointers)
                       ? programRefutation(binding, Cycles, Total, Stated)
                   : CFG || Branch ? controlSource(binding)
                                   : leanSource(Assumed ? *Restricted : binding,
                                                Negative, nullptr, expected);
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
                    : Proofs && !Negative
                        ? checkProof(Claim, response, Search, Total, Seconds)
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
      Files.artifact(opt, name, Claim);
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
        Files.artifact(opt, File.str(), *Claim);
      Premises.erase("claim");
    }
    Row["premises"] = std::move(Premises);
  }
  // A function with this status has no claim, so a replay has nothing to check.
  void rejectToolErrors() const {
    auto Path = opt.out / "report.json";
    if (!fs::exists(Path))
      return;
    auto Text = readFile(Path.native());
    if (!StringRef(Text).contains("\"TOOL_ERROR\""))
      return;
    auto Report = parse(Text, true, 264);
    std::set<std::string> Names;
    for (const auto &Run : array(obj(Report), "runs"))
      for (const auto &[Name, Row] : object(obj(Run), "functions"))
        if (str(obj(Row), "status") == "TOOL_ERROR")
          Names.insert(Name.str());
    require(Names.empty(), "the evidence has no answer for the function " +
                               (Names.empty() ? "" : *Names.begin()) +
                               ", which has the status TOOL_ERROR: make the "
                               "evidence again");
  }
  V runOne() {
    auto &o = opt;
    Diagnostic Job(o.replay ? "replay" : "request",
                   o.replay ? "REPLAY_FAILED" : "INVALID_REQUEST",
                   (o.replay ? o.out : o.source).native());
    V req = o.replay ? load(o.out / "request.json") : request(o);
    if (o.replay)
      rejectToolErrors();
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
    Files.artifact(o, "request.json", bytes(req) + "\n");
    Job.Fields["pass"] = str(obj(req), "pass");
    Job.Fields["run"] = str(obj(req), "run");
    const auto &Build = o.Offline.Build;
    bool Logged = !o.Offline.LogHash.empty();
    if (!Build.empty()) {
      Files.artifact(o, "capture.json", Manifest);
      if (Logged) {
        auto Path = (o.replay ? o.out : o.source) / (Build + ".log");
        require(!fs::is_symlink(Path), "offline log is a link");
        o.Offline.Log = readFile(Path.native());
        require(!o.Offline.Log.empty() &&
                    sha(o.Offline.Log) == o.Offline.LogHash,
                "offline log digest");
        Files.artifact(o, Build + ".log", o.Offline.Log);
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
      Files.artifact(o, "unsupported.json", bytes(O(Failure)) + "\n");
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
      Files.expected.insert(o.out / "delta.json");
      Files.expected.insert(o.out / "input.mir");
    }
    Files.expected.insert(o.out /
                          (flag(obj(req), "file") ? "input.mir" : "input.ll"));
    Files.expected.insert(o.out / "input.run");
    Files.expected.insert(o.out / "machine.json");
    if (diff) {
      Files.expected.insert(o.out / "right.mir");
      Files.expected.insert(o.out / "right.run");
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
    // An interface has no target.
    if (o.replay && InterfaceSpec.empty())
      for (const auto &Pair : r.pairs)
        for (const V *Side : {&Pair.old, &Pair.now}) {
          const auto &Target = object(obj(*Side), "facts");
          State.Targets[o.out.native()].emplace(str(Target, "triple"),
                                                str(Target, "cpu"));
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
    // In a new run, an error of one function gives a row for this function, and
    // the other functions keep their rows. For this, each proof runs in a
    // worker, also if there is only one job. In a replay, each error rejects
    // the evidence.
    const bool Contain = !o.replay;
    std::map<std::string, unsigned> Started;
    auto RecordError = [&](const std::string &Name, unsigned Index,
                           StringRef Stage, const std::string &Reason) {
      Diagnostic Error(Stage, "TOOL_ERROR", o.source.native());
      Error.Fields["function"] = Name;
      Error.Fields["pair"] = Index;
      Error.emit(Reason);
      Record(Name, O{{"status", "TOOL_ERROR"},
                     {"reason", Reason},
                     {"comparison", Comparison},
                     {"index", Index}});
    };
    auto Collect = [&] {
      auto Worker = finishWorker("function worker stopped", Contain);
      if (!Worker.Error.empty()) {
        // The worker had its own directory for its files. Only the binding is
        // in the evidence.
        unsigned Index = Started.at(Worker.Name);
        auto Binding = o.out / ("binding-" + std::to_string(Index) + ".json");
        Files.expected.erase(Binding);
        fs::remove(Binding);
        auto Reason = toolError(Worker);
        fs::remove_all(Worker.Dir);
        RecordError(Worker.Name, Index, "proof", Reason);
        return;
      }
      auto Reply = Files.readAnswer(o, Worker);
      if (const auto *Checks = Reply.getObject("checks"))
        State.receive(*Checks);
      if (Proofs)
        Proofs->collect(array(Reply, "proofs"));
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
    auto Profile = obj(req).getString("semanticProfile").value_or("auto");
    auto LimitObservations = [&](O &Binding, bool Hide) {
      for (auto *Program : {&Binding, Binding.getObject("refutation")})
        if (Program) {
          if (Hide)
            Facts.hidePrivateMemory(*Program);
          Facts.limitChoices(*Program);
          Facts.statePointers(*Program);
        }
    };
    // The names come first, because a child process also needs them.
    Strings FunctionNames;
    for (const auto &Pair : r.pairs) {
      auto Name = str(Pair.identity, "fn");
      if (!seen.insert(Name).second) {
        RepeatedFunction = true;
        Name += "@" + str(Pair.identity, "id") + "#" +
                std::to_string(num(Pair.identity, "occurrence"));
        require(seen.insert(Name).second, "duplicate identity");
      }
      FunctionNames.push_back(std::move(Name));
    }
    // Make the binding of a pair, and set Facts.
    auto Bind = [&](unsigned I, O &Location) -> V {
      auto &p = r.pairs[I];
      // An interface replaces the layout, so read the one of the file first.
      auto Refused = refusedLayout(p);
      auto InterfaceGap = InterfaceSpec.empty()
                              ? std::string()
                              : bindInterface(p, InterfaceSpec);
      auto &analysis = object(obj(pairs[I]), "analysis");
      Facts =
          readIRFacts(p, !InterfaceSpec.empty(), Modules, o.Offline.Commands);
      require(o.replay || FunctionNames[I] != o.TestBindError,
              "GMIR_TEST_BIND_ERROR has the name of this function");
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
      LimitObservations(*binding.getAsObject(), /*Hide=*/true);
      return binding;
    };
    // An error in a binding ends the process that makes it. So in a new run, a
    // child process makes each binding first, and only an error matters.
    std::map<unsigned, std::string> Broken;
    if (Contain)
      Broken = bindingErrors(r.pairs.size(), [&](unsigned I) {
        O Location;
        Bind(I, Location);
      });
    for (unsigned i = 0; i < pairs.size(); i++) {
      const auto &p = r.pairs[i];
      const auto &fn = FunctionNames[i];
      if (auto It = Broken.find(i); It != Broken.end()) {
        Drain();
        RecordError(fn, i, "semantics", It->second);
        continue;
      }
      auto &analysis = object(obj(pairs[i]), "analysis");
      bool Failed = FailedISel.count(str(p.identity, "fn"));
      Function = fn;
      O Location;
      V binding = Bind(i, Location);
      auto kind = str(obj(binding), "kind");
      auto BindingFile = "binding-" + std::to_string(i) + ".json";
      if (!InterfaceSpec.empty())
        stateInterfaceTarget(o, BindingFile, *binding.getAsObject());
      stateAccessFormat(o, BindingFile, *binding.getAsObject());
      Files.artifact(o, BindingFile, bytes(binding) + "\n");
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
      bool NotTotal =
          o.Total &&
          (kind == "Branch" || kind == "Selected" || kind == "Memory" ||
           kind == "Choice" || obj(binding).getObject("wave") ||
           obj(binding).get("sourceNumberChoices") ||
           obj(binding).get("opaque") || obj(binding).get("freeOrder") ||
           obj(binding).get("ignoredFlag") ||
           obj(binding).getString("frexp") == "source-specialization");
      bool Proves = !o.diffOnly && !NotTotal && kind != "UNKNOWN" &&
                    kind != "UNSUPPORTED" && kind != "NO_GMIR_CHANGE";
      if (Proves && !std::exchange(needsModel, true))
        bindModel();
      // Until the library check has its success, only one worker runs.
      bool Alone = Jobs == 1 || !State.audited;
      bool InWorker = false;
      if (Proves && (Contain || !Alone)) {
        // A slow first function must not leave a slot idle. Keep completed
        // workers in input order until their diagnostics and claims are due.
        if (Alone)
          Drain();
        else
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
        Started[fn] = i;
        pid_t Child = startWorker(Dir, fn, std::move(Statements));
        if (Child > 0) {
          ++Running;
          if (Alone)
            Drain();
          continue;
        }
        if (Child < 0) {
          Drain();
          Jobs = 1;
        } else {
          Files.expected.clear();
          if (Proofs)
            Proofs->Pending.clear();
          InWorker = true;
          o.tmp = Dir;
          if (Contain) {
            reportToParent(Dir);
            Steps = Dir / "steps";
            o.out = Dir / StagedFiles;
            require(fs::create_directory(o.out), "worker evidence directory");
          }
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
      // No model reads a flag of the old side (bindGMIR), and this is the new
      // side of the other direction. So that direction has no claim.
      auto IgnoredFlag =
          obj(binding).getString("ignoredFlag").value_or("").str();
      auto RecordIgnoredFlag = [&] {
        step("begin old_refines_new");
        RecordReverse(O{{"direction", "old_refines_new"},
                        {"reason", unmodeledFlagReason(IgnoredFlag)}},
                      "UNKNOWN");
      };
      if (o.diffOnly && !Failed)
        status = "GMIR_CHANGE";
      else if (NotTotal) {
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
        Slice["status"] = prove(B, Slice, i, false, true);
        row["valueSlice"] = std::move(Slice);
      } else if (kind == "Selected") {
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
          step("begin old_refines_new");
          O Reverse{{"direction", "old_refines_new"}};
          std::string Back = "UNKNOWN";
          if (!IgnoredFlag.empty()) {
            Reverse["reason"] = unmodeledFlagReason(IgnoredFlag);
          } else if (B.getString("selected") == "machine-v1" ||
                     B.get("conditions")) {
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
          auto Choices = b.getString("fixChoices");
          row["composition"] =
              Choices == "freeze" || Choices == "returned-freeze"
                  ? "choice-freeze"
              : b.get("fixExtensions") ? "choice-extension"
              : b.get("fixChoices")    ? "choice-value"
                                       : "choice-lockstep";
          row["coverage"] = "partial";
          row["gaps"] = A{O{{"name", "nondeterministic-value"}}};
        }
        if (!flag(obj(req), "forward") && !IgnoredFlag.empty()) {
          RecordIgnoredFlag();
        } else if (!flag(obj(req), "forward")) {
          step("begin old_refines_new");
          O reverse = b;
          if (needsReverseBinding(b)) {
            // Target coins and source witnesses are directional. Rebuild the
            // whole program.
            O ReverseLocation;
            auto [Exchanged, Mirror] = reversePair(p, analysis);
            auto Back =
                bindGMIR(Exchanged, Mirror, ReverseLocation, Profile, FileDiff);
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
        if (!flag(obj(req), "forward") && !IgnoredFlag.empty()) {
          RecordIgnoredFlag();
        } else if (!flag(obj(req), "forward")) {
          step("begin old_refines_new");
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
          // Copy each key that limits a claim or its assumptions. isLaunch()
          // finds the numbers of the workitem by the names in "entry".
          for (const auto *Key :
               {"wave", "ldsSize", "workitemX", "frexp", "sourceNumberChoices",
                "opaque", "launch", "entry", "freeOrder", "openRanges",
                "copies", "atomics", "interface", "inputs", "undeclaredBits",
                "ranged"})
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
      for (const auto *Key : {"ldsSize", "workitemX", "frexp", "opaque",
                              "freeOrder", "openRanges", "copies", "atomics",
                              "approximate", "deviceResult", "ignoredFlag"})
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
        step("begin regions");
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
        Files.sendAnswer(o, std::move(row), std::move(NewClaims),
                         Proofs ? Proofs->workerProofs() : A{},
                         Alone ? V(State.send()) : V(nullptr));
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
        // The structural audit already checked this capture. Reuse its
        // decoded snapshots instead of reading input.run again for each side.
        std::string Dump;
        raw_string_ostream OS(Dump);
        printMIRDump(OS, r, Old);
        require(Dump.size() <= MaxFileBytes, "file too large");
        const auto *Name = Old ? "old.mir" : "new.mir";
        Files.artifact(o, Name, Dump);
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
    State.recordChecks(*result.getAsObject(), o);
    if (needsModel)
      (*result.getAsObject())["model"] = sha(bytes(State.identity));
    if (str(obj(req), "mode") == "offline")
      (*result.getAsObject())["offlineManifest"] =
          sha(readFile((o.out / "capture.json").native()));
    Files.artifact(o, "report.json", bytes(result) + "\n");
    return result;
  }
};
} // namespace

V runOne(CommandChecks &State, Options &Opt, Evidence &Files,
         ModuleCache &Modules, StringRef Manifest, RunProofs *Proofs) {
  Evidence RunFiles;
  auto Result =
      PassRun(State, Opt, RunFiles, Modules, Manifest, Proofs).runOne();
  if (Proofs)
    Proofs->Completed.merge(Proofs->Pending);
  Files.expected.merge(RunFiles.expected);
  return Result;
}
} // namespace mir
