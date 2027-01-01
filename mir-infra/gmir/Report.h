#pragma once
#include "Driver.h"
namespace mir {
// Keep the requested scope and all diagnostic-only rows visible. Exit codes
// follow the original gmir strict-ci contract.
struct Verdict {
  unsigned proven = 0, refuted = 0, unknown = 0, unsupported = 0, skipped = 0;
  // Proofs that use a rewrite under a fast-math flag.
  unsigned Licensed = 0;
  // Open claims that a larger time limit can decide.
  unsigned Timeouts = 0;
  // The errors of the tool, and the compilers that failed.
  unsigned Errors = 0;
  unsigned ToolErrors = 0;
  void add(const O &counts) {
    auto count = [&](StringRef k) { return counts.getInteger(k).value_or(0); };
    Errors += count("COMPILATION_FAILURE") + count("TOOL_ERROR");
    ToolErrors += count("TOOL_ERROR");
    proven += count("PROVED");
    Licensed += count("LICENSED");
    refuted += count("REFUTED");
    unknown += count("UNKNOWN");
    Timeouts += count("TIMEOUT");
    unsupported += count("UNSUPPORTED");
    skipped += count("NO_GMIR_CHANGE") + count("GMIR_CHANGE") +
               count("NO_COMPARABLE_GMIR");
  }
  int status() const {
    if (Errors)
      return 1;
    if (refuted)
      return 4;
    if (proven || Licensed)
      return (unknown || Timeouts || unsupported || skipped) ? 6
             : Licensed                                      ? 8
                                                             : 0;
    return Timeouts ? 9 : unknown ? 5 : unsupported ? 3 : 7;
  }
  // Count the answers of the premise checks. A claim without premises has none.
  static void countPremises(V &Summary, const O &Row) {
    const auto *Premises = Row.getObject("premises");
    if (!Premises)
      return;
    auto &Counts = *Summary.getAsObject()
                        ->try_emplace("premises", O{})
                        .first->second.getAsObject();
    auto Status = str(*Premises, "status");
    Counts[Status] = Counts.getInteger(Status).value_or(0) + 1;
  }
  // Count the certificates that the replay of this run did not accept.
  static void countReplay(V &Summary, const O &Row) {
    auto State = Row.getString("replay");
    if (!State || *State == "ACCEPTED")
      return;
    auto &Counts = *Summary.getAsObject()
                        ->try_emplace("replay", O{})
                        .first->second.getAsObject();
    Counts[*State] = Counts.getInteger(*State).value_or(0) + 1;
  }
  V summary(unsigned ExpectationRefutations = 0) const {
    static const char *labels[] = {
        "PROVED",  "TOOL_ERROR", "INVALID_INPUT", "UNSUPPORTED", "REFUTED",
        "UNKNOWN", "PARTIAL",    "EMPTY",         "LICENSED",    "TIMEOUT"};
    unsigned tried = proven + Licensed + refuted + unknown + Timeouts;
    O Result{{"verdict", labels[status()]},
             {"proven", proven},
             {"refuted", refuted},
             {"unknown", unknown},
             {"unsupported", unsupported},
             {"skipped", skipped},
             {"attempted", tried},
             {"discovered", tried + unsupported + skipped + Errors}};
    if (Licensed)
      Result["licensed"] = Licensed;
    if (Timeouts)
      Result["timeout"] = Timeouts;
    // Keep the aggregate failure code even when only the expected MIR
    // disagrees with its input. This says nothing about compiler outputs.
    if (ExpectationRefutations) {
      Result["expectationRefutations"] = ExpectationRefutations;
      if (!Errors && ExpectationRefutations == refuted)
        Result["verdict"] = "EXPECTATION_REFUTED";
    }
    if (Errors)
      Result["errors"] = Errors;
    return Result;
  }
};
} // namespace mir
