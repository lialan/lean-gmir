//===- Evidence.cpp - Evidence files and worker replies -------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "Evidence.h"
#include "Binding.h"
#include "Workers.h"
#include <unistd.h>

namespace mir {
V load(fs::path p) {
  auto s = readFile(p.native());
  return parse(StringRef(s).rtrim("\n"));
}
Inventory inventory(const fs::path &root) {
  Inventory files;
  require(!fs::is_symlink(root), "evidence directory is a link");
  for (auto &e : fs::recursive_directory_iterator(root)) {
    require(!e.is_symlink() && (e.is_directory() || e.is_regular_file()),
            "non-regular evidence");
    require(files.size() < 100000, "evidence size");
    files.insert(e.path());
  }
  return files;
}
// The parent checks the complete inventory, including artifacts that were only
// read during strict replay.
[[noreturn]] void Evidence::sendAnswer(const Options &Opt, O Row, O Locals,
                                       A Proofs, V Checks) {
  A Files;
  for (const auto &Path : expected)
    Files.push_back(Path.filename().string());
  save(Opt.tmp / "answer", bytes(O{{"row", std::move(Row)},
                                   {"files", std::move(Files)},
                                   {"proofs", std::move(Proofs)},
                                   {"checks", std::move(Checks)},
                                   {"locals", std::move(Locals)}}));
  ::_exit(0);
}

O Evidence::readAnswer(const Options &Opt, const WorkerResult &Worker) {
  auto Reply = parse(readFile((Worker.Dir / "answer").native()), true, 264);
  auto Staged = Worker.Dir / StagedFiles;
  bool Copy = fs::exists(Staged);
  for (const auto &File : array(obj(Reply), "files")) {
    auto Name = File.getAsString()->str();
    bool Fresh = expected.insert(Opt.out / Name).second;
    if (!Copy)
      continue;
    // The functions of an interface share the file premises.lean.
    auto Text = readFile((Staged / Name).native());
    if (Fresh)
      save(Opt.out / Name, Text);
    else
      require(readFile((Opt.out / Name).native()) == Text,
              "two workers wrote " + Name);
  }
  fs::remove_all(Worker.Dir);
  return std::move(*Reply.getAsObject());
}

void Evidence::artifact(const Options &o, const std::string &name,
                        StringRef content) {
  expected.insert(o.out / name);
  if (o.replay)
    require(readFile((o.out / name).native()) == content, "mismatched " + name);
  else
    save(o.out / name, content);
}
// Compare the fixed target values in the binding of saved evidence with the
// values of this version.
void checkInterfaceTarget(const O &Saved) {
  const auto *Old = Saved.getObject("interfaceTarget");
  require(Old, "the evidence does not have the fixed target values of the "
               "interface: make the evidence again");
  require(*Old == interfaceTarget(),
          "the evidence has other fixed target values for the interface: make "
          "the evidence again");
}
} // namespace mir
