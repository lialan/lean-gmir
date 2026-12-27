#include "Diagnostic.h"
#include "Graph.h"
namespace mir {
static V load(const char *Path, StringRef Side = {}) {
  Diagnostic Context("decode", "JSON_FILE_IO", Path);
  if (!Side.empty())
    Context.Fields["side"] = Side.str();
  auto Contents = readFile(Path);
  Context.Fields["code"] = "INVALID_JSON";
  return parse(Contents, /*AllowTrailingNewlines=*/true);
}
static int run(int argc, char **argv) {
  Diagnostic Usage("arguments", "INVALID_ARGUMENTS", argv[0]);
  require(argc >= 2,
          "usage: mir info|analyze|side|module|check RUN ... | compare "
          "LEFT RIGHT | diff|apply|diff-mir|apply-mir OLD NEW_OR_DELTA | "
          "check-mir OLD DELTA NEW");
  StringRef cmd = argv[1];
  Usage.Fields["command"] = cmd.str();
  bool CheckFile = cmd == "check-mir";
  bool MIRFile = cmd == "diff-mir" || cmd == "apply-mir" || CheckFile;
  bool Apply = cmd == "apply" || cmd == "apply-mir" || CheckFile;
  if (MIRFile || Apply || cmd == "diff") {
    StringRef Operands = CheckFile ? " OLD DELTA NEW"
                         : Apply   ? " OLD DELTA"
                                   : " OLD NEW";
    require(argc == (CheckFile ? 5 : 4), Twine("usage: ") + cmd + Operands);
    Diagnostic Context(Apply ? "apply" : "diff",
                       Apply ? "INVALID_DELTA" : "MIR_DIFF", argv[3]);
    Context.Fields["oldFile"] = std::string(argv[2]);
    auto Read = [&](const char *Path, StringRef Side) {
      if (!MIRFile)
        return load(Path, Side);
      Diagnostic Input("mir-file", "MIR_FILE_IO", Path);
      Input.Fields["side"] = Side.str();
      return readMIRFile(readFile(Path), Path, Side);
    };
    auto Old = Read(argv[2], "old");
    if (!Apply) {
      // A delta can be larger than both inputs. Reject it before emitting
      // a file that the independent checker cannot read.
      auto Encoded = bytes(delta(Old, Read(argv[3], "new")));
      if (Encoded.size() >= MaxFileBytes) {
        Diagnostic Output("write", "DELTA_TOO_LARGE", "<stdout>");
        Output.Fields["side"] = "delta";
        Output.Fields["bytes"] = Encoded.size() + 1;
        Output.Fields["limit"] = MaxFileBytes;
        require(false, "delta exceeds input file limit");
      }
      outs() << Encoded << "\n";
    } else {
      Context.Fields["side"] = "delta";
      Context.OldMIR = MIRFile ? &Old : nullptr;
      auto Result = applyDelta(Old, load(argv[3], "delta"));
      Context.OldMIR = nullptr;
      if (!MIRFile) {
        outs() << Result << "\n";
      } else if (CheckFile) {
        checkMIRFile(Result, argv[4], argv[3]);
      } else {
        outs() << renderMIRFile(Result, argv[3]);
      }
    }
    // Handle a partial delta or reconstruction before LLVM tears down stdout.
    outs().flush();
    if (auto Error = outs().error()) {
      outs().clear_error();
      Diagnostic Output("write", "OUTPUT_IO", "<stdout>");
      Output.Fields["side"] = Apply ? "rebuilt" : "delta";
      require(false, Error.message());
    }
    return 0;
  }
  require(argc >= 3, Twine("missing input for ") + cmd);
  SearchOptions options;
  if (cmd == "compare" || cmd == "analyze") {
    while (argc > 3) {
      StringRef arg = argv[argc - 1];
      if (arg.consume_front("--joint=")) {
        auto [x, y] = arg.split(':');
        unsigned i, j;
        require(!x.getAsInteger(10, i) && !y.getAsInteger(10, j),
                "--joint=OLD_MI:NEW_MI");
        options.joints.push_back(A{i, j});
      } else if (arg.consume_front("--budget=")) {
        require(!arg.getAsInteger(10, options.budget) &&
                    options.budget <= 2000000,
                "budget");
      } else if (arg == "--force-collisions")
        options.collide = true;
      else
        break;
      --argc;
    }
  }
  bool compare = cmd == "compare" || cmd == "check-compare";
  bool checking = cmd == "check" || cmd == "check-compare";
  require(!compare || argc >= 4, "missing second run");
  Diagnostic Context(checking ? "check" : "analysis",
                     checking ? "STRUCTURAL_CHECK" : "MIR_ANALYSIS", argv[2]);
  if (compare && argc >= 4)
    Context.Fields["right"] = std::string(argv[3]);
  Run r = compare ? supplied(argv[2], argv[3]) : decode(argv[2]);
  require(options.joints.empty() || r.pairs.size() == 1,
          "joint requires one pair");
  if (cmd == "events") {
    require(argc == 3, "events RUN");
    outs() << V(std::move(r.timeline)) << "\n";
    return 0;
  }
  if (cmd == "explain") {
    unsigned index, seed;
    require(argc == 6 && !StringRef(argv[3]).getAsInteger(10, index) &&
                index < r.pairs.size() &&
                !StringRef(argv[5]).getAsInteger(10, seed),
            "explain RUN INDEX old|new SEED");
    auto &p = r.pairs[index];
    StringRef side = argv[4];
    require(side == "old" || side == "new", "side");
    outs() << explain(side == "old" ? p.old : p.now, seed) << "\n";
    return 0;
  }
  if (cmd == "module") {
    unsigned Index;
    require(argc == 5 && !StringRef(argv[3]).getAsInteger(10, Index) &&
                Index < r.Modules.size(),
            "module RUN INDEX old|new");
    StringRef Which = argv[4];
    require(Which == "old" || Which == "new", "module side");
    const auto &Entry = r.Modules[Index];
    outs() << (Which == "old" ? Entry.old : Entry.now) << "\n";
    return 0;
  }
  if (cmd == "dump") {
    require(argc == 4 && (!r.pairs.empty() || !r.Modules.empty()),
            "dump RUN old|new");
    StringRef which = argv[3];
    require(which == "old" || which == "new", "dump side");
    if (!r.Modules.empty()) {
      require(r.Modules.size() == 1 && r.pairs.empty(),
              "ambiguous module dump");
      const auto &Entry = r.Modules.front();
      const auto &Snapshot = obj(which == "old" ? Entry.old : Entry.now);
      outs() << str(Snapshot, "ir");
      const auto &Functions = object(Snapshot, "functions");
      for (const auto &Name : array(Snapshot, "order"))
        outs() << str(object(Functions, *Name.getAsString()), "mir");
      return 0;
    }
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
  if (cmd == "graph" || cmd == "side") {
    auto output = [&](const V &side) {
      if (cmd == "graph")
        outs() << Graph(side).flow() << "\n";
      else
        outs() << side << "\n";
    };
    require(argc == 5, "side RUN INDEX old|new|import");
    unsigned i;
    require(!StringRef(argv[3]).getAsInteger(10, i), "index");
    StringRef which = argv[4];
    if (which == "import") {
      require(i < r.imports.size(), "import index");
      output(field(obj(r.imports[i]), "side"));
    } else {
      require(i < r.pairs.size() && (which == "old" || which == "new"),
              "pair index or side");
      output(which == "old" ? r.pairs[i].old : r.pairs[i].now);
    }
    return 0;
  }
  require((cmd == "info" || cmd == "analyze" || checking || compare) &&
              argc == 3 + int(checking) + int(compare),
          "command or arguments");
  require(cmd == "info" || !r.pairs.empty() || !r.Modules.empty(),
          "no captured pairs");
  O report{{"format", "MachineReport/v1"},    {"run", r.digest},
           {"header", std::move(r.header)},   {"skipped", std::move(r.skips)},
           {"missing", std::move(r.missing)}, {"imports", r.imports.size()}};
  A rows;
  V submitted = checking ? load(argv[argc - 1]) : V(nullptr);
  if (!r.Modules.empty()) {
    require(options.joints.empty(), "module joint unsupported");
    report["format"] = "MachineReport/v2";
    A Modules;
    if (checking)
      require(array(obj(submitted), "modules").size() == r.Modules.size(),
              "module count");
    for (const auto &Entry : r.Modules) {
      O Row = Entry.identity;
      Row["old"] = sha(bytes(Entry.old));
      Row["new"] = sha(bytes(Entry.now));
      if (cmd != "info") {
        for (const auto *Endpoint : {&Entry.old, &Entry.now}) {
          const auto &Functions = object(obj(*Endpoint), "functions");
          for (const auto &Name : array(obj(*Endpoint), "order")) {
            Context.Fields["function"] = Name;
            Graph Checked(field(Functions, *Name.getAsString()));
          }
        }
        Context.Fields.erase("function");
      }
      if (checking) {
        const auto &Item = array(obj(submitted), "modules")[Modules.size()];
        const auto &Diff = field(obj(Item), "diff");
        require(bytes(applyDelta(Entry.old, Diff)) == bytes(Entry.now),
                "module endpoint mismatch");
        Row["diff"] = Diff;
      } else if (cmd != "info") {
#ifdef MIR_CHECK_ONLY
        require(false, "checker does not perform search");
#else
        Row["diff"] = delta(Entry.old, Entry.now);
#endif
      }
      Modules.push_back(std::move(Row));
    }
    report["modules"] = std::move(Modules);
  }
  if (!r.pairs.empty())
    report["format"] = "MachineReport/v4";
  if (checking) {
    require(field(obj(submitted), "format") == field(report, "format"),
            "machine report version");
    require(array(obj(submitted), "pairs").size() == r.pairs.size(),
            "pair count");
  }
  for (auto &p : r.pairs) {
    Context.Fields["function"] = str(p.identity, "fn");
    Context.Fields["pair"] = rows.size();
    O row = p.identity;
    row["old"] = sha(bytes(p.old));
    row["new"] = sha(bytes(p.now));
    if (cmd != "info") {
      if (checking) {
        const O &s = obj(array(obj(submitted), "pairs")[rows.size()]);
        auto &d = field(s, "diff");
        require(bytes(applyDelta(p.old, d)) == bytes(p.now),
                "endpoint mismatch");
        row["diff"] = d;
        check(p, object(s, "analysis"));
        row["analysis"] = field(s, "analysis");
      } else {
        row["diff"] = delta(p.old, p.now);
#ifdef MIR_CHECK_ONLY
        require(false, "checker does not perform search");
#else
        row["analysis"] = analyze(p, options);
#endif
      }
    }
    rows.push_back(std::move(row));
  }
  Context.Fields.erase("function");
  Context.Fields.erase("pair");
  report["pairs"] = std::move(rows);
  if (checking) {
    require(bytes(submitted) == bytes(V(std::move(report))),
            "manifest mismatch");
    if (!r.Modules.empty())
      outs() << "structural check passed for " << r.Modules.size()
             << " module transitions\n";
    outs() << "structural check passed for " << r.pairs.size() << " pairs\n";
  } else
    outs() << V(std::move(report)) << "\n";
  return r.pairs.empty() && r.Modules.empty() && r.imports.empty() ? 7 : 0;
}
} // namespace mir
int main(int argc, char **argv) { return mir::run(argc, argv); }
