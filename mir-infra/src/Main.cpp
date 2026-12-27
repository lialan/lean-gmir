#include "Infra.h"
namespace mir {
static V load(const char *p) {
  auto s = readFile(p);
  return parse(StringRef(s).rtrim("\n"));
}
static int run(int argc, char **argv) {
  require(argc >= 3, "usage: mir info|analyze|side|check RUN ... | compare "
                     "LEFT RIGHT | diff|apply OLD NEW_OR_DELTA");
  StringRef cmd = argv[1];
  if (cmd == "diff" || cmd == "apply") {
    require(argc == 4, "two operands needed");
    auto a = load(argv[2]), b = load(argv[3]);
    outs() << (cmd == "diff" ? delta(a, b) : applyDelta(a, b)) << "\n";
    return 0;
  }
  bool compare = cmd == "compare" || cmd == "check-compare";
  bool checking = cmd == "check" || cmd == "check-compare";
  require(!compare || argc >= 4, "missing second run");
  Run r = compare ? supplied(argv[2], argv[3]) : decode(argv[2]);
  if (cmd == "dump") {
    require(argc == 4 && !r.pairs.empty(), "dump RUN old|new");
    StringRef which = argv[3];
    require(which == "old" || which == "new", "dump side");
    std::string module, text;
    std::set<std::string> names;
    for (auto &p : r.pairs) {
      auto &s = obj(which == "old" ? p.old : p.now);
      require(names.insert(str(p.identity, "fn")).second, "multiple instances");
      if (module.empty())
        module = str(s, "module");
      require(module == str(s, "module"), "multiple module versions");
      text += str(s, "mir");
    }
    outs() << module << text;
    return 0;
  }
  if (cmd == "side") {
    require(argc == 5, "side RUN INDEX old|new|import");
    unsigned i;
    require(!StringRef(argv[3]).getAsInteger(10, i), "index");
    StringRef which = argv[4];
    if (which == "import") {
      require(i < r.imports.size(), "import index");
      outs() << field(obj(r.imports[i]), "side") << "\n";
    } else {
      require(i < r.pairs.size() && (which == "old" || which == "new"),
              "pair index or side");
      outs() << (which == "old" ? r.pairs[i].old : r.pairs[i].now) << "\n";
    }
    return 0;
  }
  require((cmd == "info" || cmd == "analyze" || checking || compare) &&
              argc == 3 + int(checking) + int(compare),
          "command or arguments");
  O report{{"format", "MachineReport/v1"},
           {"run", r.digest},
           {"header", std::move(r.header)},
           {"skipped", std::move(r.skips)},
           {"imports", r.imports.size()}};
  A rows;
  V submitted = checking ? load(argv[argc - 1]) : V(nullptr);
  if (checking)
    require(array(obj(submitted), "pairs").size() == r.pairs.size(),
            "pair count");
  for (auto &p : r.pairs) {
    O row = p.identity;
    row["old"] = sha(bytes(p.old));
    row["new"] = sha(bytes(p.now));
    if (cmd != "info") {
      auto &a = field(obj(p.old), "facts"), &b = field(obj(p.now), "facts");
      if (checking) {
        const O &s = obj(array(obj(submitted), "pairs")[rows.size()]);
        auto &d = field(s, "diff");
        require(bytes(applyDelta(a, d)) == bytes(b), "endpoint mismatch");
        row["diff"] = d;
        check(p, object(s, "analysis"));
        row["analysis"] = field(s, "analysis");
      } else {
        row["diff"] = delta(a, b);
#ifdef MIR_CHECK_ONLY
        require(false, "checker does not perform search");
#else
        row["analysis"] = analyze(p);
#endif
      }
    }
    rows.push_back(std::move(row));
  }
  report["pairs"] = std::move(rows);
  if (checking) {
    require(bytes(submitted) == bytes(V(std::move(report))),
            "manifest mismatch");
    outs() << "structural check passed for " << r.pairs.size() << " pairs\n";
  } else
    outs() << V(std::move(report)) << "\n";
  return r.pairs.empty() && r.imports.empty() ? 7 : 0;
}
} // namespace mir
int main(int argc, char **argv) { return mir::run(argc, argv); }
