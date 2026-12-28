#pragma once
#include "Binding.h"
#include <filesystem>
namespace mir {
namespace fs = std::filesystem;
using Strings = std::vector<std::string>;
struct OfflineInput {
  std::string Build, Hashes[2], LogHash, Log, Pass;
  unsigned Occurrence = 0;
  bool NewPM = false;
};
std::vector<OfflineInput> offlineInputs(StringRef Manifest,
                                        const fs::path &Dir);
struct Options {
  fs::path bin, root, out, tmp, source, other;
  fs::path Delta;
  bool FileDiff = false;
  std::string command, run, pass;
  std::string Profile = "auto";
  Strings sources;
  OfflineInput Offline;
  static constexpr unsigned MaxLeanSeconds = 90;
  unsigned LeanSeconds = MaxLeanSeconds;
  bool Total = false;
  bool forward = false, replay = false, diffOnly = false, strict = false;
};
void save(fs::path path, StringRef text);
int execute(Strings args, fs::path output, fs::path input = {},
            unsigned timeout = 180);
Strings commands(StringRef text);
Strings prepareExpectation(const Options &Opt, StringRef Run);
V request(const Options &opt);
Run capture(const Options &opt, const O &req);
} // namespace mir
