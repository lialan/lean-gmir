//===- Workers.cpp - Ordered child processes ------------------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "Workers.h"
#include "Diagnostic.h"
#include "llvm/ADT/STLExtras.h"
#include <algorithm>
#include <cerrno>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fcntl.h>
#include <fstream>
#include <limits>
#include <sys/wait.h>
#include <unistd.h>
#include <utility>

namespace mir {
namespace {
// The paths below are created by this process only. Never execute a source
// file from the evidence directory, even following a successful comparison.
fs::path Scratch;

// The status of a child process: its exit code, or the negative number of the
// signal that stopped it.
constexpr int LostWorker = std::numeric_limits<int>::min();
int decode(int Status) {
  return WIFEXITED(Status) ? WEXITSTATUS(Status) : -WTERMSIG(Status);
}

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
        return LostWorker;
    return decode(Status);
  }
};
std::deque<WorkerProcess> Workers;

// The codes of the errors that belong to one function: its binding and its
// evidence, the text of a claim or a Lean bridge that stopped, and the answer
// of Lean. An error with another code ends the run. Examples are LEAN_AUDIT
// for the check of the library, and an unknown code.
constexpr StringLiteral FunctionErrors[] = {"EVIDENCE_FAILED", "LEAN_BRIDGE",
                                            "LEAN_RESULT"};

// Why a worker has no answer, or an empty text if this must end the run.
std::string functionError(int Status, const fs::path &Dir) {
  if (Status < 0 && Status != LostWorker)
    return "the worker process of the function stopped with signal " +
           std::to_string(-Status) + " (" + ::strsignal(-Status) + ")";
  auto File = Dir / "error";
  if (Status != 2 || !fs::exists(File))
    return {};
  auto Error = json::parse(readFile(File.native()));
  if (!Error) {
    consumeError(Error.takeError());
    return {};
  }
  const auto &Fields = obj(*Error);
  return llvm::is_contained(FunctionErrors, str(Fields, "code"))
             ? str(Fields, "reason")
             : std::string();
}

fs::path ErrorFile;
} // namespace

// The process is about to exit, so an error here cannot be fatal too. Without
// a complete file, the parent ends the run.
void reportToParent(const fs::path &Dir) {
  ErrorFile = Dir / "error";
  Diagnostic::OnFatal = [](StringRef Code, StringRef Reason) {
    std::ofstream(ErrorFile, std::ios::binary)
        << bytes(O{{"code", Code.str()}, {"reason", Reason.str()}});
  };
}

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
  Diagnostic::OnFatal = nullptr;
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

WorkerResult finishWorker(StringRef Error, bool Contain) {
  auto Worker = std::move(Workers.front());
  Workers.pop_front();
  int Status = Worker.wait();
  auto Log = Worker.Result.Dir / "log";
  if (fs::exists(Log))
    errs() << readFile(Log.native());
  if (Contain && Status) {
    Worker.Result.Error = functionError(Status, Worker.Result.Dir);
    if (!Worker.Result.Error.empty())
      return std::move(Worker.Result);
  }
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
  It->ExitCode = decode(Status);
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
