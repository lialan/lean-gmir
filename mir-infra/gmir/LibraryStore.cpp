//===- LibraryStore.cpp - Successes of the library check ------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
//
// The decision to skip a check is a trust decision, so the key has the content
// of each file that the check can read: no time stamp, no size and no digest of
// a build tool stands for a content. The driver then starts exactly the program
// whose content is in the key, with a small fixed environment.
//
// What the key does not have, and why:
//  - The C library, the dynamic loader and the kernel of the system. They are
//    outside the toolchain, and each program of the user depends on them.
//  - LEAN_NUM_THREADS. It changes the time and the memory, not the answer.
//  - The paths of the files. Two copies of one library have the same key.
//  - `lake`. It only names the directories and the toolchain, and the contents
//    that it names are in the key.
//  - `cadical`. Neither check starts it.
//  - The files .ilean, .trace and .hash, which Lean does not read in a check.
//
//===----------------------------------------------------------------------===//

#include "LibraryStore.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/ScopeExit.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/BLAKE3.h"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <fcntl.h>
#include <pthread.h>
#include <sys/stat.h>
#include <thread>
#include <unistd.h>

namespace mir {
// Change this number with each change of the inputs, of their order or of the
// way in which the driver starts a check.
constexpr StringLiteral KeyFormat = "lean-gmir library check key v1";
constexpr StringLiteral EntryFormat = "lean-gmir library check v1";
constexpr StringLiteral Libraries[] = {"GMIR", "RegionCore", "AMDGCN"};
constexpr StringLiteral TrustFile = "tests/Trust.lean";
// The files of a compiled module.
constexpr StringLiteral ModuleFiles[] = {".olean", ".olean.server",
                                         ".olean.private", ".ir", ".ir.sig"};
// The time for the check of another process on the same content. After it, this
// process makes its own check.
constexpr std::chrono::seconds LockLimit(240);
constexpr unsigned MaxEntries = 1000000;

static std::string hashFile(const std::string &Path,
                            MutableArrayRef<uint8_t> Buffer) {
  int File = ::open(Path.c_str(), O_RDONLY | O_NONBLOCK | O_CLOEXEC);
  if (File < 0)
    return {};
  llvm::scope_exit Close([&] { ::close(File); });
  struct stat Info;
  if (::fstat(File, &Info) || !S_ISREG(Info.st_mode))
    return {};
  BLAKE3 Hash;
  while (true) {
    ssize_t Size = ::read(File, Buffer.data(), Buffer.size());
    if (Size < 0 && errno == EINTR)
      continue;
    if (Size < 0)
      return {};
    if (!Size)
      break;
    Hash.update(ArrayRef<uint8_t>(Buffer.data(), Size));
  }
  auto Digest = Hash.final();
  return toHex(ArrayRef<uint8_t>(Digest), /*LowerCase=*/true);
}

namespace {
struct HashQueue {
  std::vector<std::pair<const std::string *, std::string *>> Files;
  std::atomic<size_t> Next{0};
  std::atomic<bool> Failed{false};
  void work() {
    // Reuse one read buffer across all files assigned to this worker.
    std::vector<uint8_t> Buffer(128 << 10);
    for (size_t I; !Failed && (I = Next++) < Files.size();) {
      *Files[I].second = hashFile(*Files[I].first, Buffer);
      if (Files[I].second->empty())
        Failed = true;
    }
  }
  bool run() {
    // Bound the number of concurrent reads when several commands share a host.
    unsigned Threads = std::min(8u, std::thread::hardware_concurrency());
    // A thread that does not start leaves its work to the others.
    std::vector<pthread_t> Helpers;
    for (unsigned I = 1; I < Threads; ++I) {
      pthread_t Helper;
      auto Start = [](void *Queue) -> void * {
        static_cast<HashQueue *>(Queue)->work();
        return nullptr;
      };
      if (!::pthread_create(&Helper, nullptr, Start, this))
        Helpers.push_back(Helper);
    }
    work();
    for (pthread_t Helper : Helpers)
      ::pthread_join(Helper, nullptr);
    return !Failed;
  }
};
} // namespace

namespace {
struct Input {
  std::string Name, Path, Digest;
};
} // namespace

// List the directory and all below it. A directory is an entry too, because
// Lean searches a module in the first directory that has its first component.
// The toolchain has its shared objects here, and links between them. Return
// false if the content is unclear.
static bool scan(const fs::path &Root, bool Toolchain,
                 std::vector<Input> &Entries) {
  std::error_code Error;
  size_t First = Entries.size();
  fs::recursive_directory_iterator It(Root, Error), End;
  for (; !Error && It != End; It.increment(Error)) {
    // Use the type from the directory entry when available. Only the
    // toolchain can have links, and each must point to a regular file.
    bool Link = It->is_symlink(Error);
    if (Error || (Link && !Toolchain) || Entries.size() > MaxEntries)
      return false;
    bool Regular = It->is_regular_file(Error);
    if (Error)
      return false;
    auto Path = It->path().native();
    auto Name = Path.substr(Root.native().size());
    if (!Regular) {
      if (Link || !It->is_directory(Error) || Error)
        return false;
      Entries.push_back({Name + "/", "", ""});
      continue;
    }
    auto File = It->path().filename().native();
    if (llvm::any_of(
            ModuleFiles,
            [&](StringRef End) { return StringRef(File).ends_with(End); }) ||
        (Toolchain && (StringRef(File).contains(".so") ||
                       StringRef(File).contains(".dylib"))))
      Entries.push_back({Name, Path, ""});
  }
  if (Error)
    return false;
  std::sort(Entries.begin() + First, Entries.end(),
            [](const Input &L, const Input &R) { return L.Name < R.Name; });
  return true;
}

StringRef LibraryStore::name(Kind Check) {
  return Check == Library ? "library" : "trust";
}

// Ask `lake` for the environment of a check, and find the programs in it.
bool LibraryStore::findInputs() {
  auto Output = Opt.tmp / "environment", Log = Opt.tmp / "environment.log";
  std::string Error;
  // The version of the toolchain depends on the directory of the process.
  int Status =
      runCommand({"/bin/sh", "-c", "cd \"$1\" && exec lake env /usr/bin/env -0",
                  "sh", Opt.root.string()},
                 Output, {}, 120, Log, Error);
  if (Status)
    return false;
  auto Data = readFile(Output.native());
  auto Get = [&](StringRef Name) -> StringRef {
    for (StringRef Line : llvm::split(StringRef(Data), '\0'))
      if (Line.consume_front(Name) && Line.consume_front("="))
        return Line;
    return {};
  };
  std::error_code Failure;
  fs::path Prefix = Get("LEAN_SYSROOT").str();
  if (!Prefix.is_absolute())
    return false;
  Sysroot = fs::canonical(Prefix, Failure);
  if (Failure)
    return false;
  // A different program with one of these names can do anything, and no digest
  // of its file says what it starts. Use only the programs of the toolchain.
  for (StringRef Program : {"leanchecker", "lean"}) {
    fs::path Found;
    for (StringRef Dir : llvm::split(Get("PATH"), ':')) {
      if (!Dir.starts_with("/"))
        return false;
      auto Path = fs::path(Dir.str()) / Program.str();
      if (fs::is_regular_file(Path, Failure) && !::access(Path.c_str(), X_OK)) {
        Found = fs::canonical(Path, Failure);
        break;
      }
    }
    if (Found.empty() || Found != Sysroot / "bin" / Program.str())
      return false;
  }
  auto Core = fs::canonical(Sysroot / "lib/lean", Failure);
  if (Failure)
    return false;
  for (StringRef Dir : llvm::split(Get("LEAN_PATH"), ':')) {
    if (!Dir.starts_with("/"))
      return false;
    auto Root = fs::canonical(Dir.str(), Failure);
    if (Failure || StringRef(Root.native()).contains(':'))
      return false;
    if (!llvm::is_contained(Roots, Root))
      Roots.push_back(Root);
  }
  // Lean always searches the toolchain last.
  if (!llvm::is_contained(Roots, Core))
    Roots.push_back(Core);
  std::string Path;
  for (const auto &Root : Roots)
    Path += (Path.empty() ? "" : ":") + Root.native();
  Environment = {"LEAN_PATH=" + Path, "LEAN_SYSROOT=" + Sysroot.native()};
  // These have no effect on the answer.
  for (StringRef Name : {"PATH", "HOME", "TMPDIR", "LEAN_NUM_THREADS"})
    if (auto Value = Get(Name); !Value.empty())
      Environment.push_back((Name + "=" + Value).str());
  return true;
}

// The length of each part makes the text of a list unique.
static std::string digest(ArrayRef<Input> Entries) {
  BLAKE3 Hash;
  for (const auto &Item : Entries)
    for (const auto *Part : {&Item.Name, &Item.Digest}) {
      Hash.update(std::to_string(Part->size()) + ":");
      Hash.update(*Part);
    }
  auto Digest = Hash.final();
  return toHex(ArrayRef<uint8_t>(Digest), /*LowerCase=*/true);
}

// The digest of all inputs now, or an empty string if one is unclear.
std::string LibraryStore::libraryKey() const {
  std::vector<Input> Entries;
  auto Mark = [&](const Twine &Name) {
    Entries.push_back({Name.str(), "", ""});
  };
  auto File = [&](const Twine &Name, const fs::path &Path) {
    Entries.push_back({Name.str(), Path.native(), ""});
  };
  Mark(KeyFormat);
  for (StringRef Name : Libraries)
    Mark("argument " + Name);
  for (StringRef Program : {"leanchecker", "lean"})
    File("program " + Program, Sysroot / "bin" / Program.str());
  std::error_code Failure;
  auto Objects = fs::canonical(Sysroot / "lib", Failure);
  auto Core = fs::canonical(Sysroot / "lib/lean", Failure);
  if (Failure)
    return {};
  // The compiled modules of the toolchain are below this directory.
  Mark("toolchain");
  if (!scan(Objects, /*Toolchain=*/true, Entries))
    return {};
  for (const auto &Root : Roots) {
    Mark(Root == Core ? "search toolchain" : "search directory");
    if (Root != Core && !scan(Root, /*Toolchain=*/false, Entries))
      return {};
  }
  HashQueue Queue;
  // The large shared libraries usually come last in name order. Start
  // reading them early without changing the order of the digest.
  for (auto &Item : llvm::reverse(Entries))
    if (!Item.Path.empty())
      Queue.Files.push_back({&Item.Path, &Item.Digest});
  if (!Queue.run())
    return {};
  return digest(Entries);
}

// The trust check reads the same library with the same `lean`.
std::string LibraryStore::trustKey(StringRef Library) const {
  uint8_t Buffer[4096];
  auto File = hashFile((Opt.root / TrustFile.str()).string(), Buffer);
  if (Library.empty() || File.empty())
    return {};
  return digest({{"library", "", Library.str()}, {"trust", "", File}});
}

// True if the path is the directory or is below it. The path need not exist.
static bool isInside(const fs::path &Path, const fs::path &Dir) {
  std::error_code Failure;
  auto Outer = fs::weakly_canonical(Dir, Failure);
  if (Failure)
    return true;
  auto Inner = fs::weakly_canonical(Path, Failure);
  if (Failure)
    return true;
  return std::mismatch(Outer.begin(), Outer.end(), Inner.begin(), Inner.end())
             .first == Outer.end();
}

// Only this user can change the store. Do not repair a wrong mode or owner.
bool LibraryStore::openStore() {
  const char *Cache = std::getenv("XDG_CACHE_HOME");
  const char *Home = std::getenv("HOME");
  fs::path Base;
  if (Cache && *Cache == '/')
    Base = Cache;
  else if (Home && *Home == '/')
    Base = fs::path(Home) / ".cache";
  else
    return false;
  auto Path = Base / "lean-gmir/library-checks";
  // Strict replay rejects evidence with other files, so write nothing there.
  if (!Opt.Evidence.empty() && isInside(Path, Opt.Evidence))
    return false;
  std::error_code Failure;
  fs::create_directories(Base, Failure);
  ::mkdir(Path.parent_path().c_str(), 0700);
  ::mkdir(Path.c_str(), 0700);
  Directory =
      ::open(Path.c_str(), O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
  struct stat Info;
  // A new directory gets the setgid bit of its parent. The bit only selects the
  // group of a new entry. It gives the group no permission here, and each entry
  // has the mode 0600.
  if (Directory < 0 || ::fstat(Directory, &Info) ||
      Info.st_uid != ::geteuid() || (Info.st_mode & 07777 & ~S_ISGID) != 0700)
    return false;
  LockFile = ::openat(Directory, "lock",
                      O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC, 0600);
  return true;
}

static std::string entryText(StringRef Name, StringRef Key) {
  return (EntryFormat + "\n" + Name + "\n" + Key + "\n").str();
}

bool LibraryStore::contains(Kind Check, StringRef Key) const {
  // A pipe or a device must not stop the driver.
  int File = ::openat(Directory, Key.str().c_str(),
                      O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
  if (File < 0)
    return false;
  llvm::scope_exit Close([&] { ::close(File); });
  struct stat Info;
  if (::fstat(File, &Info) || !S_ISREG(Info.st_mode) ||
      Info.st_uid != ::geteuid() || (Info.st_mode & 07777) != 0600)
    return false;
  char Data[256];
  ssize_t Size = ::read(File, Data, sizeof(Data));
  return Size > 0 && StringRef(Data, Size) == entryText(name(Check), Key);
}

void LibraryStore::add(Kind Check, StringRef Key) const {
  auto Text = entryText(name(Check), Key);
  auto Temporary = (Key + "." + Twine(::getpid()) + ".new").str();
  // A process with this number can have stopped before.
  ::unlinkat(Directory, Temporary.c_str(), 0);
  int File =
      ::openat(Directory, Temporary.c_str(),
               O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
  if (File < 0)
    return;
  bool Good = ::write(File, Text.data(), Text.size()) == ssize_t(Text.size());
  Good &= !::close(File);
  if (!Good ||
      ::renameat(Directory, Temporary.c_str(), Directory, Key.str().c_str()))
    ::unlinkat(Directory, Temporary.c_str(), 0);
}

// Lock one byte of the lock file for each key. The system releases the lock if
// this process stops. The lock belongs to the process and not to the open file:
// a child does not have it, and the end of a child does not release it.
bool LibraryStore::lock(StringRef Key) const {
  uint64_t Offset;
  if (Key.take_front(15).getAsInteger(16, Offset))
    return true;
  struct flock Range = {};
  Range.l_type = F_WRLCK;
  Range.l_whence = SEEK_SET;
  Range.l_start = Offset;
  Range.l_len = 1;
  if (!::fcntl(LockFile, F_SETLK, &Range))
    return true;
  // Without locks, two processes can make the same check. This is not an error.
  return errno != EACCES && errno != EAGAIN;
}

LibraryStore::LibraryStore(const Options &Opt) : Opt(Opt) {
  if (!Opt.Store || Opt.NoCache || !openStore() || !findInputs())
    return;
  Keys[Library] = libraryKey();
  Keys[Trust] = trustKey(Keys[Library]);
}
LibraryStore::~LibraryStore() {
  for (int File : {LockFile, Directory})
    if (File >= 0)
      ::close(File);
}

std::string LibraryStore::find(Kind Check) {
  const auto &Key = Keys[Check];
  if (Key.empty() || Opt.CheckLibrary)
    return {};
  auto End = std::chrono::steady_clock::now() + LockLimit;
  while (true) {
    bool Locked = lock(Key);
    // The other process can have stored its success before it lost the lock.
    if (contains(Check, Key)) {
      LibraryPassed |= Check == Library;
      return Key;
    }
    if (Locked || std::chrono::steady_clock::now() > End)
      return {};
    std::this_thread::sleep_for(std::chrono::milliseconds(100));
  }
}

std::optional<int> LibraryStore::run(Kind Check, const fs::path &Output,
                                     unsigned Seconds) const {
  const auto &Key = Keys[Check];
  if (Key.empty())
    return std::nullopt;
  Strings Args;
  if (Check == Library) {
    Args = {(Sysroot / "bin/leanchecker").string()};
    for (StringRef Name : Libraries)
      Args.push_back(Name.str());
  } else {
    Args = {(Sysroot / "bin/lean").string(),
            (Opt.root / TrustFile.str()).string()};
  }
  std::string Error;
  int Status = runCommand(Args, Output, {}, Seconds, {}, Error, &Environment);
  if (isExpired(Status, Error))
    return 124;
  // The program did not start in the small environment, so there is no answer.
  if (Status == -1 || Status == 126 || Status == 127)
    return std::nullopt;
  return Status < 0 ? 1 : Status;
}

void LibraryStore::keep(Kind Check) {
  if (Check == Trust && !LibraryPassed)
    return;
  // The content that was checked must be the content of the key.
  auto Now = libraryKey();
  const auto &Key = Keys[Check];
  if (Key.empty() || (Check == Library ? Now : trustKey(Now)) != Key)
    return;
  LibraryPassed |= Check == Library;
  add(Check, Key);
}
} // namespace mir
