#pragma once
#include "Binding.h"
#include <filesystem>
namespace mir {
namespace fs = std::filesystem;
using Strings = std::vector<std::string>;
struct Options {
  fs::path bin, root, out, tmp, source, other;
  std::string command, run, pass;
  bool replay = false, diffOnly = false, strict = false;
};
void save(fs::path path, StringRef text);
int execute(Strings args, fs::path output, fs::path input = {},
            unsigned timeout = 180);
V request(const Options &opt);
Run capture(const Options &opt, const O &req);
} // namespace mir
