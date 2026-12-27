#include "Infra.h"
#include "Diagnostic.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineOperand.h"
#include "llvm/Support/Endian.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SHA256.h"
#include <cstdlib>
namespace mir {
void require(bool ok, const Twine &what) {
  if (!ok) {
    Diagnostic::reportError(what.str());
    std::exit(2);
  }
}
std::string sha(StringRef b) {
  SHA256 h;
  h.update(b);
  return toHex(h.final(), true);
}
std::string bytes(const V &v) {
  std::string s;
  raw_string_ostream out(s);
  out << v;
  return s;
}
std::string readFile(StringRef path) {
  auto b = MemoryBuffer::getFile(path);
  require(bool(b), Twine("cannot open ") + path);
  require((*b)->getBufferSize() <= 512 * 1024 * 1024, "file too large");
  return (*b)->getBuffer().str();
}
V parse(StringRef data) {
  int depth = 0;
  bool q = false, escape = false;
  for (char c : data) {
    if (escape) {
      escape = false;
      continue;
    }
    if (q && c == '\\') {
      escape = true;
      continue;
    }
    if (c == '"')
      q = !q;
    if (q)
      continue;
    if (c == '{' || c == '[')
      require(++depth <= 96, "nesting");
    if (c == '}' || c == ']')
      require(--depth >= 0, "nesting");
  }
  require(!depth && !q, "truncated record");
  auto val = json::parse(data);
  if (!val) {
    Diagnostic::reportError(toString(val.takeError()));
    std::exit(2);
  }
  // Capture and derived files have one canonical spelling. This rejects
  // duplicate keys, alternate integer encodings and reordered documents.
  require(bytes(*val) == data, "noncanonical record");
  return std::move(*val);
}
const O &obj(const V &v) {
  require(v.getAsObject(), "object");
  return *v.getAsObject();
}
const A &arr(const V &v) {
  require(v.getAsArray(), "array");
  return *v.getAsArray();
}
const V &field(const O &o, StringRef k) {
  auto *p = o.get(k);
  require(p, Twine("missing ") + k);
  return *p;
}
const O &object(const O &o, StringRef k) { return obj(field(o, k)); }
const A &array(const O &o, StringRef k) { return arr(field(o, k)); }
std::string str(const O &o, StringRef k) {
  auto p = o.getString(k);
  require(bool(p), k);
  return p->str();
}
unsigned integer(const V &v) {
  auto n = v.getAsInteger();
  require(n && *n >= 0 && uint64_t(*n) <= UINT32_MAX, "expected u32");
  return *n;
}
unsigned num(const O &o, StringRef k) { return integer(field(o, k)); }
bool flag(const O &o, StringRef k) {
  auto p = o.getBoolean(k);
  require(bool(p), k);
  return *p;
}
static V side(const O &o) {
  const auto &v = field(o, "side");
  const O &s = obj(v);
  const auto &Facts = object(s, "facts");
  auto Version = str(Facts, "format");
  require(str(s, "format") == "Side/v1" && (Version == "MachineSnapshot/v1" ||
                                            Version == "MachineSnapshot/v2" ||
                                            Version == "MachineSnapshot/v3" ||
                                            Version == "MachineSnapshot/v4"),
          "snapshot version");
  if (Version == "MachineSnapshot/v3" || Version == "MachineSnapshot/v4") {
    const auto &Target = field(Facts, "amdgpu");
    if (Target != V(nullptr)) {
      const auto &GPU = obj(Target);
      if (Version == "MachineSnapshot/v4") {
        const auto &X = field(GPU, "workitemX");
        if (X != V(nullptr)) {
          str(obj(X), "reg");
          num(obj(X), "mask");
          num(obj(X), "max");
        }
      }
      num(GPU, "waveSize");
      num(GPU, "ldsSize");
      num(GPU, "ldsLimit");
      str(GPU, "dynamicAlign");
      for (const auto *Key : {"localGlobals", "ldsAttribute", "immediateSize"})
        flag(GPU, Key);
    }
    for (const auto &MI : array(Facts, "mi"))
      for (const auto &Arg : array(obj(MI), "operands")) {
        const auto &Op = obj(Arg);
        if (num(Op, "kind") == MachineOperand::MO_IntrinsicID)
          require(num(Op, "intrinsicID") && !str(Op, "intrinsic").empty(),
                  "intrinsic identity");
        else
          require(!Op.get("intrinsicID") && !Op.get("intrinsic"),
                  "unexpected intrinsic identity");
      }
  }
  if (Version != "MachineSnapshot/v1")
    for (auto &MI : array(Facts, "mi"))
      for (auto &Mem : array(obj(MI), "memory")) {
        const auto &Type = field(obj(Mem), "llt");
        require(Type == V(nullptr) || Type.getAsString(), "memory LLT");
      }
  require(!str(s, "module").empty() && !str(s, "mir").empty(), "raw material");
  return v;
}
Run decode(StringRef file) {
  Diagnostic Context("decode", "INVALID_RUN", file);
  auto data = readFile(file);
  StringRef rest(data);
  Run r;
  r.digest = sha(data);
  std::vector<V> stack;
  std::map<std::string, unsigned> counts;
  unsigned seq = 0;
  bool end = false;
  SmallVector<StringRef> passes;
  std::string spec;
  std::map<std::string, unsigned> matched;
  std::map<std::pair<std::string, std::string>, unsigned> instances;
  while (!rest.empty()) {
    auto offset = data.size() - rest.size();
    Context.Fields["frame"] = seq + 1;
    Context.Fields["offset"] = offset;
    require(!end && rest.size() >= 4, "trailing bytes");
    unsigned n = support::endian::read32be(rest.data());
    rest = rest.drop_front(4);
    require(n && n <= 64 * 1024 * 1024 && rest.size() >= n, "frame length");
    auto val = parse(rest.take_front(n));
    rest = rest.drop_front(n);
    const auto &o = obj(val);
    require(num(o, "seq") == ++seq, "sequence");
    auto phase = str(o, "phase");
    if (seq == 1) {
      require(phase == "begin" && str(o, "format") == "NativeRun/v1", "header");
      r.header = o;
      spec = str(o, "passes");
      StringRef(spec).split(passes, ',');
      require(!spec.empty() && !array(o, "argv").empty() && o.size() == 11 &&
                  !str(o, "input").empty() && !str(o, "cwd").empty(),
              "request");
      for (auto k : {"compiler", "adapter", "inputHash"})
        require(str(o, k).size() == 64, "identity");
      require(str(o, "pin").size() == 40, "pin");
      continue;
    }
    if (phase == "end") {
      require(o.size() == 4 && stack.empty() && num(o, "frames") == seq - 1 &&
                  str(o, "digest") == sha(StringRef(data).take_front(offset)),
              "trailer mismatch");
      end = true;
      continue;
    }
    auto pm = str(o, "pm"), fn = str(o, "fn"), id = str(o, "id"),
         canon = str(o, "canon");
    unsigned inv = num(o, "invocation"), occ = num(o, "occurrence"),
             parent = num(o, "parent");
    require(seq <= 1000000 && stack.size() < 4096, "event limit");
    O meta;
    for (auto k : {"seq", "phase", "invocation", "parent", "occurrence", "fn",
                   "id", "pm", "canon", "number"})
      meta[k] = field(o, k);
    require(meta.size() + unsigned(o.get("side") != nullptr) == o.size(),
            "unexpected event fields");
    r.timeline.push_back(std::move(meta));
    if (phase == "import") {
      require(pm == "file" && spec == "@import" && inv == seq && !parent &&
                  !occ && !id.size() && stack.empty(),
              "import identity");
      side(o);
      ++matched["@import"];
      r.imports.push_back(std::move(val));
      continue;
    }
    require(pm == "legacy" || pm == "new", "pass manager");
    bool take = !fn.empty() &&
                ((id != "" && is_contained(passes, StringRef(id))) ||
                 (canon != "" && is_contained(passes, StringRef(canon))));
    require(bool(o.get("side")) ==
                (take && (phase == "enter" || phase == "exit")),
            "missing or extra side");
    if (phase == "enter" || phase == "skip") {
      require(inv == seq && parent == (stack.empty() ? 0
                                                     : num(obj(stack.back()),
                                                           "invocation")),
              "nesting");
      if (phase == "skip") {
        require(!occ, "skip occurrence");
        r.skips.push_back(std::move(val));
        continue;
      }
      auto key = bytes(A{pm, num(o, "number"), fn, id});
      require(occ == counts[key]++, "occurrence");
      if (take)
        side(o);
      stack.push_back(std::move(val));
      continue;
    }
    require((phase == "exit" || phase == "invalidated") && !stack.empty(),
            "unexpected close");
    auto &a = obj(stack.back());
    for (auto k : {"pm", "fn", "number", "id", "canon", "invocation", "parent",
                   "occurrence"})
      require(field(a, k) == field(o, k), Twine("pair mismatch: ") + k);
    if (phase == "invalidated")
      r.skips.push_back(val);
    else if (take) {
      O identity = a;
      identity.erase("side");
      identity.erase("phase");
      identity["exit"] = seq;
      // Repeated selectors require that many invocations per participating
      // function. Counts from unrelated functions must never satisfy them.
      ++instances[{id, fn}];
      if (id != canon)
        ++instances[{canon, fn}];
      r.pairs.push_back({std::move(identity), side(a), side(o)});
    }
    stack.pop_back();
  }
  require(end, "missing end");
  for (auto &[key, count] : instances) {
    auto [it, first] = matched.emplace(key.first, count);
    if (!first)
      it->second = std::min(it->second, count);
  }
  std::map<std::string, unsigned> requested;
  for (auto key : passes) {
    require(!key.empty(), "empty selector");
    if (key != "@trace" && ++requested[key.str()] > matched[key.str()])
      r.missing.push_back(key.str());
  }
  return r;
}
Run supplied(StringRef left, StringRef right) {
  Run a = decode(left), b = decode(right), r;
  require(!a.imports.empty() && !b.imports.empty(), "missing imported sides");
  r.digest = sha(a.digest + b.digest);
  r.header =
      O{{"format", "ImportedPair/v1"}, {"left", a.digest}, {"right", b.digest}};
  std::map<std::string, const V *> after;
  for (auto &v : b.imports)
    require(after.emplace(str(obj(v), "fn"), &v).second,
            "duplicate new function");
  for (auto &v : a.imports) {
    auto name = str(obj(v), "fn");
    auto it = after.find(name);
    require(it != after.end(), "unpaired function " + name);
    r.pairs.push_back({O{{"fn", name}, {"pm", "file"}}, side(obj(v)),
                       side(obj(*it->second))});
    after.erase(it);
  }
  require(after.empty(), "unexpected new function");
  return r;
}
} // namespace mir
