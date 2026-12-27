#include "Control.h"
#include "Projection.h"
#include "llvm/ADT/StringExtras.h"
#include <optional>
namespace mir {
namespace {
// Whole-function binding. No hypothesis about a matched instruction is
// introduced into the proof. Both sides are lowered from scratch.
struct Scalar {
  bool gpu = false, epilog = false;
  static unsigned regWidth(StringRef reg) {
    return reg.starts_with("X") || reg == "SGPR0_SGPR1" ? 64 : 32;
  }
  A inputs, nodes, origins;
  std::map<std::string, unsigned> ports;
  std::string error;
  bool fail(StringRef reason) {
    error = reason.str();
    return false;
  }
  bool project(const Graph &g, bool old, V &result, std::string &ret) {
    auto &f = g.facts;
    if (!flag(f, "ssa") || array(f, "blocks").size() != 1 || !g.gaps.empty())
      return fail("requires single-block effect-free SSA");
    auto &block = obj(array(f, "blocks")[0]);
    if (flag(block, "eh") || !array(block, "succ").empty() ||
        !array(block, "pred").empty())
      return fail("control-flow");
    std::set<std::string> live;
    for (auto &v : array(block, "live")) {
      auto &l = obj(v);
      auto reg = str(l, "reg");
      if (str(l, "lanes") != "18446744073709551615" ||
          !live.insert(reg).second ||
          (epilog ? (reg != "SGPR0_SGPR1" && reg != "SGPR2")
           : gpu  ? !(StringRef(reg).starts_with("VGPR") && reg.size() == 5 &&
                     reg[4] >= '0' && reg[4] <= '7')
                  : (reg.size() != 2 || (reg[0] != 'W' && reg[0] != 'X') ||
                    reg[1] < '0' || reg[1] > '7')))
        return fail("unsupported live-in");
      for (auto &other : live)
        if (other != reg && other.back() == reg.back())
          return fail("alias");
    }
    if (live.size() > 4)
      return fail("case budget");
    for (auto &r : live) {
      if (old) {
        ports[r] = inputs.size();
        inputs.push_back(regWidth(r));
      } else if (!ports.count(r))
        return fail("input identity");
    }
    if (ports.size() != live.size())
      return fail("input arity");
    std::map<unsigned, unsigned> width;
    std::map<unsigned, V> values;
    for (auto &v : array(f, "vregs")) {
      auto &o = obj(v);
      auto l = o.getString("llt");
      unsigned w;
      if (!l || !(l->consume_front("i") || l->consume_front("s")) ||
          l->getAsInteger(10, w) || !w || w > 128 ||
          field(o, "class") != V(nullptr) || field(o, "bank") != V(nullptr))
        return fail("requires unbanked integer LLT");
      width[num(o, "vreg")] = w;
    }
    A source;
    if (g.nodes.size() > 512 || g.nodes.size() < 2)
      return fail("size");
    for (unsigned i = 0; i < g.nodes.size(); i++) {
      auto &n = g.nodes[i];
      auto &mi = g.mi(i);
      auto &a = array(mi, "operands");
      bool last = !gpu && i + 1 == g.nodes.size();
      if (n.uncertain || num(mi, "flags") || num(mi, "mmoCount") ||
          flag(mi, "branch") || flag(mi, "return") != last ||
          flag(mi, "terminator") != last || flag(mi, "barrier") != last)
        return fail("effects or flags");
      for (unsigned j = 0; j < a.size(); ++j) {
        auto &o = obj(a[j]);
        if (o.get("def")) {
          if (flag(o, "def") != (j == 0 && !last) || flag(o, "debug") ||
              flag(o, "implicit") != last || flag(o, "undef") ||
              flag(o, "readsReg") == flag(o, "def") || num(o, "sub") ||
              o.get("tiedTo") || bool(o.get("vreg")) == bool(o.get("phys")))
            return fail("register role");
        } else if (num(o, "targetFlags") || n.op != "G_CONSTANT" || j != 1)
          return fail("non-register");
      }
      if (last) {
        if (n.op != (epilog ? "SI_RETURN_TO_EPILOG" : "RET_ReallyLR") ||
            a.size() != 1 || ret.empty() || !obj(a[0]).get("phys") ||
            str(obj(a[0]), "phys") != ret)
          return fail("exit observation");
        source.push_back(A{i, "exit", ret});
        continue;
      }
      if (a.size() < 2 || !obj(a[0]).get("def"))
        return fail("arity");
      auto &dst = obj(a[0]), &x = obj(a[1]);
      if (dst.get("phys")) {
        if (i + (gpu ? 1 : 2) != g.nodes.size() || n.op != "COPY" ||
            a.size() != 2 || !x.get("vreg"))
          return fail("physical write");
        auto r = num(x, "vreg");
        ret = str(dst, "phys");
        if ((epilog ? ret != "SGPR0_SGPR1"
             : gpu  ? ret != "VGPR0"
                    : (ret != "W0" && ret != "X0")) ||
            width[r] != regWidth(ret) || !values.count(r))
          return fail("output type");
        result = values.at(r);
        source.push_back(A{i, "output", result});
        continue;
      }
      unsigned d = num(dst, "vreg"), w = width[d];
      if (!w || values.count(d))
        return fail("bad definition");
      V ref(nullptr);
      if (n.op == "COPY" && a.size() == 2 && x.get("phys")) {
        auto r = str(x, "phys");
        if (!ports.count(r) || integer(inputs[ports.at(r)]) != w)
          return fail("unbound input");
        ref = A{"in", ports.at(r), w};
      } else if (n.constant && a.size() == 2 && x.get("bits") &&
                 num(x, "kind") == 2 && num(x, "width") == w) {
        auto bits = str(x, "bits");
        if (bits.empty() || bits.size() > (w + 3) / 4 ||
            !llvm::all_of(bits, [](char c) { return isHexDigit(c); }) ||
            (bits.size() * 4 > w &&
             hexDigitValue(bits[0]) >= (1u << (4 + w - bits.size() * 4))))
          return fail("literal");
        ref = A{"lit", w, std::string((w + 3) / 4 - bits.size(), '0') + bits};
      } else {
        static const std::set<std::string> binary = {
            "G_ADD", "G_SUB", "G_MUL",  "G_AND", "G_OR",
            "G_XOR", "G_SHL", "G_LSHR", "G_ASHR"};
        bool trunc = n.op == "G_TRUNC",
             ext = n.op == "G_ZEXT" || n.op == "G_SEXT";
        if (!(trunc || ext || binary.count(n.op)) ||
            a.size() != ((trunc || ext) ? 2 : 3))
          return fail("unsupported " + n.op);
        A args;
        for (unsigned k = 1; k < a.size(); k++) {
          auto &v = obj(a[k]);
          if (!v.get("vreg"))
            return fail("source");
          unsigned r = num(v, "vreg");
          if (!values.count(r) || !(trunc ? width[r] > w
                                    : ext ? width[r] < w
                                          : width[r] == w))
            return fail("width or use");
          args.push_back(values.at(r));
        }
        ref = A{"n", nodes.size(), 0};
        nodes.push_back(A{n.op, A{w}, std::move(args)});
      }
      values.emplace(d, ref);
      source.push_back(A{i, d, ref});
    }
    origins.push_back(std::move(source));
    return !ret.empty();
  }
};
std::string normalized(StringRef text) {
  std::string s;
  while (!text.empty()) {
    auto [line, rest] = text.split('\n');
    if (!line.starts_with("legalized:")) {
      s += line.str();
      s += '\n';
    }
    text = rest;
  }
  return s;
}
} // namespace
V bindGMIR(const Pair &p, const O &analysis) {
  auto &a = obj(p.old), &b = obj(p.now);
  auto &f = object(a, "facts"), &h = object(b, "facts");
  auto gap = [](StringRef why) -> V {
    return O{{"kind", "UNSUPPORTED"}, {"reason", why.str()}};
  };
  for (auto k : {"cpu", "features", "layout", "triple", "ssa"})
    if (field(f, k) != field(h, k))
      return gap("target or SSA transition");
  O l = f, r = h;
  l.erase("properties");
  r.erase("properties");
  auto props = [](const O &o) {
    auto s = str(o, "properties");
    auto i = s.find(", Legalized");
    if (i != std::string::npos)
      s.erase(i, 11);
    return s;
  };
  if (l == r && props(f) == props(h) &&
      normalized(str(a, "mir")) == normalized(str(b, "mir")) &&
      field(a, "module") == field(b, "module"))
    return O{{"kind", "NO_GMIR_CHANGE"}};
  bool gpu = StringRef(str(f, "triple")).starts_with("amdgcn-") &&
             str(f, "cpu") == "gfx1250" &&
             StringRef(str(f, "features")).contains("+wavefrontsize32");
  bool epilog = (StringRef(str(f, "triple")).starts_with("amdgcn-") ||
                 str(f, "triple") == "amdgpu6.00") &&
                str(f, "cpu") == "gfx600";
  if ((!gpu && !epilog &&
       !StringRef(str(f, "triple")).starts_with("aarch64")) ||
      props(f) != props(h))
    return gap("profile");
  for (auto *facts : {&f, &h}) {
    auto *frame = facts->getObject("frame");
    if (!frame || num(*frame, "objects") || str(*frame, "stackSize") != "0" ||
        StringRef(str(*facts, "properties")).contains("FailedISel"))
      return gap("missing or nonempty frame");
    for (auto role : {"variable", "calls", "tail", "opaqueSP", "stackMap",
                      "patchPoint", "frameAddress", "returnAddress", "winCFI"})
      if (flag(*frame, role))
        return gap("unsupported frame state");
  }
  Graph old(p.old), now(p.now);
  if (gpu && array(f, "blocks").size() > 1) {
    auto binding = controlBinding(old, now, analysis);
    return binding.getAsObject() ? std::move(binding)
                                 : gap("unsupported control or effect");
  }
  if (!array(analysis, "gaps").empty())
    return gap("incomplete coverage");
  Scalar s;
  s.gpu = gpu;
  s.epilog = epilog;
  V x(nullptr), y(nullptr);
  std::string left, right;
  if (!s.project(old, true, x, left) || !s.project(now, false, y, right))
    return gap(s.error);
  if (left != right)
    return gap("return register");
  A inputs;
  for (auto &[reg, id] : s.ports)
    inputs.push_back(A{reg, id});
  auto locals = projectRegions(old, now, analysis, s.origins, s.nodes);
  Canonical encoder{s.nodes};
  auto dag = encoder.dag(s.inputs, A{A{x, y}});
  for (auto &side : s.origins)
    for (auto &record : *side.getAsArray()) {
      auto &ref = (*record.getAsArray())[2];
      if (ref.getAsArray() && arr(ref)[0] == "n") {
        auto id = integer(arr(ref)[1]);
        if (!encoder.seen.count(id))
          return gap("unobserved definition");
        ref = encoder.seen.at(id);
      }
    }
  A programs{program(old, s.ports, left), program(now, s.ports, right)};
  V slice = nullptr;
  if (array(obj(dag), "nodes").size() > 64) {
    slice = splicePlan(programs, analysis, locals);
    if (!slice.getAsObject())
      return gap("large DAG without a closed single rewrite");
  }
  return O{{"kind", "Rule"},
           {"profile", epilog ? "gfx600-scalar-epilog/v1"
                       : gpu  ? "gfx1250-scalar-vgpr0/v1"
                              : "aarch64-scalar-ssa/v1"},
           {"direction", "new_refines_old"},
           {"entry", std::move(inputs)},
           {"exit", left},
           {"programs", std::move(programs)},
           {"slice", std::move(slice)},
           {"sourceMap", std::move(s.origins)},
           {"coverage", sha(bytes(V(O(analysis))))},
           {"dag", std::move(dag)},
           {"regions", std::move(locals)}};
}
} // namespace mir
