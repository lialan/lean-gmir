//===- Workers.cpp - Ordered child processes ------------------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "Workers.h"
#include "llvm/ADT/STLExtras.h"
#include <algorithm>
#include <cerrno>
#include <cstdlib>
#include <deque>
#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>
#include <utility>

namespace mir {
namespace {
// The paths below are created by this process only. Never execute a source
// file from the evidence directory, even following a successful comparison.
fs::path Scratch;

// A proof can exit through require() or stopReplay(). Even on these paths the
// parent must wait for its workers before removing their scratch directories.
struct WorkerProcess {
  pid_t PID;
  WorkerResult Result;
  std::set<std::string> Statements;
  std::optional<int> ExitCode;

  int wait() const {
    if (ExitCode)
      return *ExitCode;
    int Status;
    while (::waitpid(PID, &Status, 0) < 0)
      if (errno != EINTR)
        return -1;
    return WIFEXITED(Status) ? WEXITSTATUS(Status) : -1;
  }
};
std::deque<WorkerProcess> Workers;

} // namespace

void setWorkerScratch(const fs::path &Dir) { Scratch = Dir; }

const fs::path &workerScratch() { return Scratch; }

bool hasWorkers() { return !Workers.empty(); }

bool hasPendingStatement(const std::set<std::string> &Statements) {
  return llvm::any_of(Workers, [&](const WorkerProcess &Worker) {
    return llvm::any_of(Statements, [&](const std::string &Key) {
      return Worker.Statements.count(Key);
    });
  });
}

// Keep diagnostics private until the parent reaches this input.
pid_t startWorker(const fs::path &Dir, StringRef Name,
                  std::set<std::string> Statements) {
  outs().flush();
  pid_t Child = ::fork();
  if (Child > 0)
    Workers.push_back({Child, {Dir, Name.str()}, std::move(Statements), {}});
  if (Child)
    return Child;
  Workers.clear();
  Scratch.clear();
  std::error_code Error;
  if (!fs::create_directory(Dir, Error))
    ::_exit(127);
  int File = ::open((Dir / "log").c_str(), O_CREAT | O_WRONLY, 0600);
  if (File < 0 || ::dup2(File, STDERR_FILENO) < 0)
    ::_exit(127);
  if (File != STDERR_FILENO)
    ::close(File);
  return 0;
}

WorkerResult finishWorker(StringRef Error) {
  auto Worker = std::move(Workers.front());
  Workers.pop_front();
  int Status = Worker.wait();
  auto Log = Worker.Result.Dir / "log";
  if (fs::exists(Log))
    errs() << readFile(Log.native());
  require(Status >= 0 && Status != 127, Error);
  if (Status)
    std::exit(Status);
  return std::move(Worker.Result);
}

// Wait for any free slot, but publish completed results in input order.
void waitForSlot(unsigned &Running, unsigned Jobs,
                 function_ref<void()> Collect) {
  if (Running < Jobs)
    return;
  int Status;
  pid_t Child;
  do {
    Child = ::waitpid(-1, &Status, 0);
  } while (Child < 0 && errno == EINTR);
  auto It = llvm::find_if(Workers, [&](const WorkerProcess &Worker) {
    return !Worker.ExitCode && Worker.PID == Child;
  });
  require(It != Workers.end(), "lost worker");
  It->ExitCode = WIFEXITED(Status) ? WEXITSTATUS(Status) : -1;
  --Running;
  while (!Workers.empty() && Workers.front().ExitCode)
    Collect();
}

unsigned functionJobs() {
  unsigned Jobs;
  if (const char *Limit = std::getenv("GMIR_JOBS")) {
    require(!StringRef(Limit).getAsInteger(10, Jobs) && Jobs && Jobs <= 4,
            "GMIR_JOBS must be an integer from 1 to 4");
    return Jobs;
  }
  return std::clamp<long>(::sysconf(_SC_NPROCESSORS_ONLN), 1, 4);
}

void cleanupWorkers() {
  for (const auto &Worker : Workers)
    Worker.wait();
  std::error_code Error;
  if (!Scratch.empty())
    fs::remove_all(Scratch, Error);
  Scratch.clear();
}

void importPair(const Options &Opt, function_ref<void(unsigned)> Import,
                O &Failure) {
  // Each compiler needs its own working directory, environment and timeout.
  auto Dir = Opt.tmp / "import";
  pid_t Child = functionJobs() > 1 ? startWorker(Dir) : -1;
  if (!Child) {
    Import(1);
    save(Dir / "answer", bytes(std::move(Failure)));
    ::_exit(0);
  }
  Import(0);
  if (Child < 0) {
    if (Failure.empty())
      Import(1);
    return;
  }
  if (Failure.empty()) {
    finishWorker("import worker stopped");
    Failure = obj(parse(readFile((Dir / "answer").native())));
  } else {
    Workers.front().wait();
    Workers.pop_front();
  }
  fs::remove_all(Dir);
}
} // namespace mir
