#pragma once
#include "Driver.h"
namespace mir {
// Keep the requested scope and all diagnostic-only rows visible. Exit codes
// follow the original gmir strict-ci contract.
struct Verdict {
  unsigned proven = 0, refuted = 0, unknown = 0, unsupported = 0, skipped = 0;
  void add(const O &counts) {
    auto count = [&](StringRef k) { return counts.getInteger(k).value_or(0); };
    proven += count("PROVED");
    refuted += count("REFUTED");
    unknown += count("UNKNOWN");
    unsupported += count("UNSUPPORTED");
    skipped += count("NO_GMIR_CHANGE") + count("GMIR_CHANGE");
  }
  int status() const {
    if (refuted)
      return 4;
    if (proven)
      return (unknown || unsupported || skipped) ? 6 : 0;
    return unknown ? 5 : unsupported ? 3 : 7;
  }
  V summary() const {
    static const char *labels[] = {"PROVED",      "TOOL_ERROR", "INVALID_INPUT",
                                   "UNSUPPORTED", "REFUTED",    "UNKNOWN",
                                   "PARTIAL",     "EMPTY"};
    unsigned tried = proven + refuted + unknown;
    return O{{"verdict", labels[status()]},
             {"proven", proven},
             {"refuted", refuted},
             {"unknown", unknown},
             {"unsupported", unsupported},
             {"skipped", skipped},
             {"attempted", tried},
             {"discovered", tried + unsupported + skipped}};
  }
};
} // namespace mir
