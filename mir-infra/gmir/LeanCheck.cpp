//===- LeanCheck.cpp - Check a claim through the Lean bridge --------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "LeanCheck.h"
#include "Driver.h"

namespace mir {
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
std::string missingLean(const Strings &Bridge, const fs::path &Tmp, int Status,
                        StringRef Response) {
  if (Status == NotStarted)
    return startError(Status, Response);
  if ((Status != 1 && Status != 2) || Response.contains(".lean:"))
    return {};
  auto Args = Bridge;
  Args.push_back("version");
  auto Output = Tmp / "version";
  std::string Error;
  Status = runCommand(Args, Output, {}, 150, {}, Error);
  return Status ? startError(Status, readFile(Output.native())) : std::string();
}
static std::string unfinished(const Strings &Bridge, const fs::path &Tmp,
                              int Status, StringRef Response) {
  if (auto Cause = missingLean(Bridge, Tmp, Status, Response); !Cause.empty())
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
  auto Message = Response.split('\n').first.split(".lean:1:0: error: ").second;
  if (Status && (Message.starts_with("object file '") ||
                 Message.starts_with("failed to read file '")))
    return (LostLibrary + Message).str();
  return {};
}
// Start Lean one time. `Unfinished` tells if Lean had no answer.
LeanCheck askLean(const Strings &Bridge, const fs::path &Tmp,
                  const std::string &Source, std::string &Result, bool Total,
                  unsigned Seconds) {
  auto Args = Bridge;
  Args.push_back("kernel");
  Args.push_back(std::to_string(Seconds));
  auto Path = Tmp / "task.lean";
  fs::remove(Path);
  save(Path, Source);
  auto Log = Tmp / "response";
  // The bridge ends Lean at the limit. The second limit ends the bridge.
  std::string Error;
  int Status = runCommand(Args, Log, Path, Seconds + 30, {}, Error);
  bool Expired = isExpired(Status, Error);
  require(Status >= 0 || Expired,
          describeCrash(Args.front(), Status, Error, Seconds + 30));
  Result = readFile(Log.native());
  if (Status == 124 || Expired)
    return {KernelResult::Timeout,
            "time limit of " + std::to_string(Seconds) +
                " seconds of a Lean process: increase it with --lean-seconds"};
  if (Status || !StringRef(Result).ends_with(Total ? "TOTAL_KERNEL_CHECKED\n"
                                                   : "KERNEL_CHECKED\n"))
    return {KernelResult::Rejected, unfinished(Bridge, Tmp, Status, Result)};
  return {KernelResult::Checked, {}};
}
} // namespace mir
