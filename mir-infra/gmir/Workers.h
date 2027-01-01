//===- Workers.h - Ordered child processes ---------------------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_WORKERS_H
#define GMIR_WORKERS_H

#include "Driver.h"
#include <set>
#include <sys/types.h>

namespace mir {
struct WorkerResult {
  fs::path Dir;
  std::string Name;
  /// Why the worker has no answer, if the run can continue without it.
  std::string Error;
};

/// The scratch directory belongs to this process, even if an inner session
/// uses another working directory.
void setWorkerScratch(const fs::path &Dir);
const fs::path &workerScratch();
void cleanupWorkers();

/// Stop this process when \p Parent, which started it, ends for any reason.
/// Only Linux has this function. On other systems it does nothing.
void endWithParent(pid_t Parent);
/// Call \p Run, which starts one command and waits for it. When it returns, or
/// when this process ends, no process of the command stays.
int runGroup(function_ref<int(std::string &)> Run, std::string &Error);

unsigned functionJobs();
/// Return zero in the child, its PID in the parent, or -1 on failure.
/// The parent queues each successful fork before returning.
pid_t startWorker(const fs::path &Dir, StringRef Name = {},
                  std::set<std::string> Statements = {});
/// Tell the parent about a fatal error of this worker.
void reportToParent(const fs::path &Dir);
bool hasWorkers();
bool hasPendingStatement(const std::set<std::string> &Statements);
/// Collect the oldest result, publishing its diagnostics before returning.
/// With \p Contain, an error that belongs to one function is in the result.
/// Each other error ends the run.
WorkerResult finishWorker(StringRef Error, bool Contain = false);
/// At the job limit wait for a slot and collect ready results in input order.
void waitForSlot(unsigned &Running, unsigned Jobs,
                 function_ref<void()> Collect);
} // namespace mir
#endif
