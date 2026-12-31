//===- LibraryStore.h - Successes of the library check ----------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#pragma once
#include "Driver.h"
namespace mir {
/// The two checks of the compiled Lean library before a result, and a memory of
/// their successes. The name of a success is the digest of each input of the
/// check. If an input is unclear, there is no key: the caller then runs the
/// check in the usual way and nothing is stored.
class LibraryStore {
public:
  enum Kind { Library, Trust };
  explicit LibraryStore(const Options &Opt);
  ~LibraryStore();
  LibraryStore(const LibraryStore &) = delete;
  LibraryStore &operator=(const LibraryStore &) = delete;
  /// Return the key of a stored success, or an empty string. If another process
  /// checks the same content now, wait for its answer for a limited time.
  std::string find(Kind Check);
  /// Run the check with the programs of the key. Return the exit status, or
  /// nothing if there is no key or no program started. This does not change the
  /// store, so a child process can do it.
  std::optional<int> run(Kind Check, const fs::path &Output,
                         unsigned Seconds) const;
  /// Store the success of a check that run() made, if the content is still the
  /// content of the key. A success of the trust check is stored only after a
  /// success of the library check for the same key. Call this in the process
  /// that made this object, because that process has the locks.
  void keep(Kind Check);
  /// The name of the check in a report.
  static StringRef name(Kind Check);

private:
  bool findInputs();
  bool openStore();
  std::string libraryKey() const;
  std::string trustKey(StringRef Library) const;
  bool contains(Kind Check, StringRef Key) const;
  void add(Kind Check, StringRef Key) const;
  bool lock(StringRef Key) const;

  const Options &Opt;
  // The toolchain, and the directories that Lean searches for a module, in
  // their order.
  fs::path Sysroot;
  std::vector<fs::path> Roots;
  Strings Environment;
  std::string Keys[2];
  // The library check of this key has a success, stored or from this process.
  bool LibraryPassed = false;
  int Directory = -1, LockFile = -1;
};
} // namespace mir
