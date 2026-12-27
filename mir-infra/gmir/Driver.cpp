#include "Driver.h"
#include "llvm/Support/FileSystem.h"
#include <iostream>
namespace mir {
namespace {
V load(fs::path p) {
  auto s = readFile(p.native());
  return parse(StringRef(s).rtrim("\n"));
}
void artifact(const Options &o, const std::string &name, StringRef content) {
  if (o.replay)
    require(readFile((o.out / name).native()) == content, "mismatched " + name);
  else
    save(o.out / name, content);
}
struct Session {
  Options opt;
  bool audited = false;
  Strings bridge = {"python3", "-I", "-S",
                    (opt.root / "integration/lean_bridge.py").string()};
  bool kernel(const std::string &source, std::string &result) {
    auto args = bridge;
    args.push_back("kernel");
    auto path = opt.tmp / "task.lean";
    fs::remove(path);
    save(path, source);
    auto log = opt.tmp / "response";
    int status = execute(args, log, path, 120);
    result = readFile(log.native());
    return status == 0 && StringRef(result).ends_with("KERNEL_CHECKED\n");
  }
  void audit() {
    if (audited)
      return;
    auto args = bridge;
    args.push_back("library");
    require(execute(args, opt.tmp / "audit", {}, 1850) == 0,
            "library check failed");
    audited = true;
  }
  std::string prove(const O &binding, O &row, unsigned i) {
    for (bool negative : {false, true}) {
      auto claim = leanSource(binding, negative);
      std::string response;
      if (!kernel(claim, response))
        continue;
      audit();
      auto name = "claim-" + std::to_string(i) + ".lean";
      artifact(opt, name, claim);
      row["claim"] = name;
      row["digest"] = sha(claim);
      row["scope"] = "Function";
      row["basis"] = negative ? "function-refutation" : "function-theorem";
      row["conclusion"] = negative ? "counterexample" : "behavioral_refinement";
      if (negative) {
        auto value =
            StringRef(response).split("WITNESS ").second.split('\n').first;
        auto w = json::parse(value);
        require(bool(w) && arr(*w).size() == 2, "witness feedback");
        row["witness"] = std::move(*w);
      }
      return negative ? "REFUTED" : "PROVED";
    }
    row["reason"] = "kernel did not discharge the complete claim";
    return "UNKNOWN";
  }
  int run() {
    auto &o = opt;
    V req = o.replay ? load(o.out / "request.json") : request(o);
    artifact(o, "request.json", bytes(req) + "\n");
    auto r = capture(o, obj(req));
    bool diff = str(obj(req), "mode") != "pass";
    o.diffOnly = flag(obj(req), "diffOnly");
    auto report = o.out / "machine.json";
    Strings args = {(o.bin / "mir").string(), diff ? "compare" : "analyze",
                    (o.out / "input.run").string()};
    if (diff)
      args.push_back((o.out / "right.run").string());
    if (!o.replay)
      require(!execute(args, report), "native analysis");
    args[0] = (o.bin / "mir-check").string();
    args[1] = diff ? "check-compare" : "check";
    args.push_back(report.string());
    require(!execute(args, o.tmp / "check"), "structural audit");
    auto doc = load(report);
    auto &pairs = array(obj(doc), "pairs");
    require(pairs.size() == r.pairs.size(), "request cardinality");
    O functions, run, counts;
    A unchanged;
    unsigned proven = 0, refuted = 0, unknown = 0;
    std::set<std::string> seen;
    for (unsigned i = 0; i < pairs.size(); i++) {
      auto &p = r.pairs[i];
      auto fn = str(p.identity, "fn");
      require(seen.insert(fn).second,
              "multiple occurrences: use mir analyze to inspect");
      auto binding = bindGMIR(p, object(obj(pairs[i]), "analysis"));
      auto kind = str(obj(binding), "kind");
      artifact(o, "binding-" + std::to_string(i) + ".json",
               bytes(binding) + "\n");
      if (kind == "NO_GMIR_CHANGE") {
        unchanged.push_back(fn);
        continue;
      }
      O row{{"pairCheck", diff ? "not-run" : "pass"},
            {"captureSource", diff ? "supplied" : "native"},
            {"comparison", "base.after_refines_base.before"},
            {"direction", "new_refines_old"},
            {"index", i},
            {"binding", sha(bytes(binding))}};
      std::string status = kind;
      if (o.diffOnly)
        status = "CHANGED";
      else if (kind == "Rule") {
        auto &b = obj(binding);
        status = prove(b, row, i);
        row["semanticKey"] = sha(
            bytes(A{field(b, "profile"), field(b, "entry"), field(b, "exit"),
                    field(b, "direction"), field(b, "dag")}));
        A results;
        for (auto &v : array(b, "regions")) {
          auto &local = obj(v);
          O item{{"id", num(local, "region")}, {"status", "UNSUPPORTED"}};
          if (auto *d = local.get("dag")) {
            auto key = sha(bytes(*d));
            item["statementKey"] = key;
            if (*d == field(b, "dag") && status == "PROVED") {
              item["status"] = "REGION_PROVED";
              item["claim"] = field(row, "claim");
            } else if (status == "PROVED") {
              auto src = leanSource(local, false);
              std::string reply;
              if (kernel(src, reply)) {
                auto name = "local-" + std::to_string(i) + "-" +
                            std::to_string(num(local, "region")) + ".lean";
                artifact(o, name, src);
                item["status"] = "REGION_PROVED";
                item["claim"] = name;
              } else
                item["status"] = "UNKNOWN";
            }
          }
          results.push_back(std::move(item));
        }
        row["regions"] = std::move(results);
      } else
        row["reason"] = str(obj(binding), "reason");
      if (status == "PROVED")
        ++proven;
      else if (status == "REFUTED")
        ++refuted;
      else
        ++unknown;
      row["status"] = status;
      functions[fn] = std::move(row);
      counts[status] = counts.getInteger(status).value_or(0) + 1;
    }
    if (functions.empty())
      counts["NO_GMIR_CHANGE"] = unchanged.size();
    if (!diff) {
      run["native"] = O(r.header);
      for (auto side : {"old", "new"}) {
        auto path = o.tmp / "dump";
        auto name = std::string(side) + ".mir";
        if (!execute({(o.bin / "mir-check").string(), "dump",
                      (o.out / "input.run").string(), side},
                     path)) {
          artifact(o, name, readFile(path.native()));
          run[StringRef(side) == "old" ? "base" : "head"] = O{{"dump", name}};
        }
      }
    }
    run["functions"] = std::move(functions);
    run["unchangedFunctions"] = std::move(unchanged);
    auto verdict = refuted   ? "REFUTED"
                   : unknown ? "PARTIAL"
                   : proven  ? "PROVED"
                             : "EMPTY";
    V summary = O{{"verdict", verdict},
                  {"proven", proven},
                  {"refuted", refuted},
                  {"unknown", unknown}};
    V result = O{{"format", "NativeEvidence/v1"},
                 {"engine", "llvm-cpp"},
                 {"request", sha(bytes(req))},
                 {"machine", sha(readFile(report.native()))},
                 {"run", r.digest},
                 {"counts", std::move(counts)},
                 {"runs", A{std::move(run)}},
                 {"libraryChecks", unsigned(audited)},
                 {"summary", summary}};
    if (str(obj(req), "mode") == "offline")
      (*result.getAsObject())["offlineManifest"] =
          sha(readFile((o.out / "capture.json").native()));
    artifact(o, "report.json", bytes(result) + "\n");
    if (o.replay) {
      outs() << V(O{{"status", "ACCEPTED"},
                    {"summary", summary},
                    {"libraryChecks", unsigned(audited)}})
             << "\n";
      return 0;
    }
    outs() << result << "\n";
    return refuted ? 4 : !o.strict ? 0 : unknown ? 6 : proven ? 0 : 7;
  }
};
int mainImpl(int argc, char **argv) {
  require(argc >= 3, "pass|diff|replay");
  Options o;
  o.bin = fs::canonical(argv[0]).parent_path();
  o.root = o.bin.parent_path().parent_path();
  o.command = argv[1];
  o.replay = o.command == "replay";
  require(o.command == "pass" || o.command == "diff" ||
              o.command == "offline" || o.replay,
          "unsupported native command");
  Strings files;
  for (int i = 2; i < argc; i++) {
    StringRef arg = argv[i];
    auto next = [&]() {
      require(++i < argc, "missing argument");
      return std::string(argv[i]);
    };
    if (arg == "--output" || arg == "--evidence")
      o.out = fs::absolute(next());
    else if (arg == "--strict" || arg == "--strict-ci")
      o.strict = true;
    else if (arg == "--diff-only")
      o.diffOnly = true;
    else if (arg == "--pass")
      o.pass = next();
    else if (arg == "--run")
      o.run = next();
    else if (arg == "--llc")
      require(fs::equivalent(next(), o.bin / "mir-llc"),
              "native --llc must be the local mir-llc");
    else if (arg == "--capture")
      require(next() == "native", "unsupported capture");
    else if (arg == "--no-cache" || arg == "--forward" ||
             arg == "--kernel-only")
      continue;
    else if (arg.starts_with("-"))
      require(false, "unsupported argument " + arg);
    else
      files.push_back(arg.str());
  }
  require(files.size() == (o.replay              ? 0
                           : o.command == "diff" ? 2
                                                 : 1),
          "one local pass input or two MIR files");
  SmallString<256> path;
  require(!sys::fs::createUniqueDirectory("gmir-native", path),
          "temporary directory");
  o.tmp = path.str().str();
  if (o.replay)
    require(o.strict && !o.out.empty() && fs::is_directory(o.out),
            "strict evidence required");
  else {
    o.source = fs::absolute(files[0]);
    if (files.size() == 2)
      o.other = fs::absolute(files[1]);
    if (o.out.empty())
      o.out = o.tmp / "evidence";
    require(fs::create_directory(o.out), "new output directory required");
  }
  int status = Session{o}.run();
  fs::remove_all(o.tmp);
  return status;
}
} // namespace
} // namespace mir
int main(int argc, char **argv) { return mir::mainImpl(argc, argv); }
