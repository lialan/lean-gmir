//===- RewriteEvidence.cpp - Validate saved rewrite diagnostics -----------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "RewriteEvidence.h"
#include "Diagnostic.h"
#include "ProofRun.h"
#include <csignal>
#include <cstring>

namespace mir {
constexpr StringLiteral PathTool = "gmir-native";
std::string pathFailure(int Code, StringRef Error) {
  if (Code == -1)
    return ("subprocess failed: " + PathTool + " did not start").str();
  if (Code < 0)
    return describeCrash(PathTool, Code, Error, 180);
  return ("subprocess failed: " + PathTool + " exit status " + Twine(Code))
      .str();
}
// The texts of pathFailure. A process can stop in one run and not in the next.
bool isPathFailure(StringRef Reason) {
  for (int Signal = 1; Signal < NSIG; ++Signal)
    if (const char *Name = strsignal(Signal))
      if (Reason == pathFailure(-2, Name))
        return true;
  int Code;
  return !Reason.rsplit(' ').second.getAsInteger(10, Code) && Code > 0 &&
         Reason == pathFailure(Code, "");
}

// Only the original search diagnostics are opaque. Rebuild all semantic
// fields, including the assumptions and direction of an unresolved row.
void restoreDiagnostics(O &Row, const O &Saved, bool Explain) {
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
void restoreFunctionReason(O &Error, const O &Saved) {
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
void restoreTimeout(O &Row, const O &Saved) {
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

// The state is about the run that made the evidence, so the report keeps it.
// This replay checked the certificate without regard to the state.
void restoreReplay(O &Row, const O &Saved) {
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
} // namespace mir
