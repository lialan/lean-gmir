//===- RewriteRun.cpp - Prove and replay rewrites -------------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "RewriteRun.h"
#include "Diagnostic.h"
#include "Licence.h"
#include "Projection.h"
#include "ProofRun.h"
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

// A replay without --strict reports its error as one JSON line.
static bool JSONReplay = false;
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
struct RewriteRun : ProofRun {
  using ProofRun::ProofRun;
  void (*ReplayError)(StringRef) = nullptr;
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
    if (State.identity == V(nullptr))
      State.identity = model(opt);
    const auto &Model = State.identity;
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
    Row["reason"] = Binding.get("freeOrder")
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
    if (State.identity == V(nullptr))
      State.identity = model(opt);
    if (Replay)
      require(field(obj(Saved), "binding") == V(O(Form)) &&
                  str(obj(Saved), "rewriteHash") == sha(Text) &&
                  field(obj(Saved), "model") == State.identity,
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
      require(State.identity == model(opt), "model changed during rewrite");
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
      V Evidence = O{{"format", "NativeRewrite/v1"}, {"path", "function"},
                     {"rewrite", Text.str()},        {"rewriteHash", sha(Text)},
                     {"binding", O(Form)},           {"claim", Claim},
                     {"model", State.identity},      {"result", O(Row)}};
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

  // The facts and the input widths of the last rewrite that had a binding.
  std::optional<std::pair<V, A>> Stated;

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
    Files.artifact(opt, File, Text);
    if (opt.replay && fs::exists(Path)) {
      // A time limit left no claim, so there is nothing to check again.
      auto Open = parse(readFile(Path.native()), true, 264);
      for (StringRef Limit : {LeanLimit, CheckLimit})
        if (O Row{{"status", "TIMEOUT"}, {"reason", Limit}};
            Open == V(O(Row))) {
          Files.expected.insert(Path);
          return Row;
        }
    }
    if (auto Error = checkRewrite(opt, opt.out / File); !Error.empty()) {
      if (str(Error, "status") == "TIMEOUT") {
        Files.artifact(opt, (Stem + ".gmir").str(), bytes(O(Error)) + "\n");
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
        Files.artifact(opt, Cert, bytes(O(Open)) + "\n");
        return Open;
      }
      save(Path, bytes(Evidence) + "\n");
    }
    // Reconstruct both directions even on the producing run. An unchecked
    // direction stays open and has no replay claim. If this replay does not
    // finish, the row keeps the first answer, and one more file has the state.
    Files.expected.insert(Path);
    auto Saved = parse(readFile(Path.native()), true, 264);
    if (Saved == V(nullptr))
      return O{{"status", "UNKNOWN"}, {"reason", "no checked evidence"}};
    auto State = (Stem + ".replay.json").str();
    O Row;
    if (opt.replay) {
      V Rebuilt(nullptr);
      Row = rewriteGoal(Text, true, Saved, Rebuilt, false);
      if (fs::exists(opt.out / State)) {
        Files.expected.insert(opt.out / State);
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
        Files.artifact(opt, State, bytes(V(std::move(Recorded))) + "\n");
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
    Files.artifact(opt, "source.ll", IR);
    Files.artifact(opt, "target.mir", Dump);
    O Request{{"format", "NativeTranslationRequest/v1"},
              {"source", O{{"sha256", sha(IR)}}},
              {"target", O{{"sha256", sha(Dump)}}}};
    Files.artifact(opt, "request.json", bytes(O(Request)) + "\n");
    O Counts;
    checkTranslation(IR, Dump, Request, Counts);
    Verdict Summary;
    Summary.add(Counts);
    Request["format"] = "NativeTranslation/v1";
    Request["counts"] = std::move(Counts);
    auto Totals = Summary.summary();
    countReplays(Totals, object(Request, "functions"));
    Request["summary"] = Totals;
    State.recordChecks(Request, opt);
    Files.artifact(opt, "report.json", bytes(O(Request)) + "\n");
    require(inventory(opt.out) == Files.expected,
            "unexpected evidence entries");
    if (State.audited)
      require(State.identity == model(opt), "model changed during proof");
    if (opt.replay) {
      O Answer{{"status", "ACCEPTED"}, {"summary", std::move(Totals)}};
      State.addChecks(Answer);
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
      Files.expected.insert(Path);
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
    A FileList;
    unsigned Jobs = opt.sources.size() > 1 ? functionJobs() : 1;
    unsigned Running = 0;
    auto Collect = [&] {
      auto Worker = finishWorker("rewrite worker stopped");
      auto Reply = Files.readAnswer(opt, Worker);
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
        Files.expected.insert(Path);
        Text = readFile(Path.native());
        require(sha(Text) == Hash, "rewrite digest mismatch");
      } else {
        Text = readFile(File);
      }
      auto Stem = sha(Text);
      FileList.push_back(O{{"file", File}, {"sha256", Stem}});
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
        if (!State.audited || Jobs == 1 || InWorker ||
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
          Files.expected.clear();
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
        Files.sendAnswer(opt, std::move(It->second));
    }
    while (hasWorkers())
      Collect();

    for (auto [I, File] : llvm::enumerate(opt.sources)) {
      auto Stem = str(obj(FileList[I]), "sha256");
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
    State.recordChecks(Report, opt);
    auto Data = bytes(O(Report)) + "\n";
    O Index{{"format", "NativeRewriteRequest/v1"},
            {"files", std::move(FileList)},
            {"equiv", Equiv},
            {"explain", Explain},
            {"reportHash", sha(Data)}};
    Files.artifact(opt, "report.json", Data);
    Files.artifact(opt, "request.json", bytes(O(Index)) + "\n");
    if (Request)
      return State.finish(opt, V(std::move(Report)), Files);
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
          if (!State.StoredChecks.empty())
            errs() << "gmir: used stored successes of the library check: "
                   << V(O(State.StoredChecks)) << '\n';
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
    if (!State.StoredChecks.empty())
      Row["storedChecks"] = O(State.StoredChecks);
    outs() << V(std::move(Row)) << '\n';
    return Code;
  }
};

} // namespace

int runRewrite(CommandChecks &State, Options &Opt, Evidence &Files,
               ArrayRef<char *> Args) {
  return RewriteRun(State, Opt, Files).rewrite(Args);
}

int replayRewrites(CommandChecks &State, Options &Opt, Evidence &Files,
                   const O &Request) {
  return RewriteRun(State, Opt, Files)
      .verifyRewrites(flag(Request, "equiv"), flag(Request, "explain"), &Request);
}

int validateTranslation(CommandChecks &State, Options &Opt, Evidence &Files) {
  return RewriteRun(State, Opt, Files).validate();
}

void checkTranslation(CommandChecks &State, Options &Opt, Evidence &Files,
                      StringRef IR, StringRef Dump, O &Report, O &Counts) {
  RewriteRun(State, Opt, Files).checkTranslation(IR, Dump, Report, Counts);
}
} // namespace mir
