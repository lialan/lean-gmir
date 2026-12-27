#include "Control.h"
namespace mir {
namespace {
// Compact runs of affine SSA updates. The only free varying fields are
// destination and first input. Compare every row including the second input.
bool binary(const A &a) {
  auto &args = arr(a[4]);
  return a.size() == 5 && args.size() == 2 &&
         (a[3] == "G_XOR" || a[3] == "G_ADD" || a[3] == "G_SUB" ||
          a[3] == "G_AND" || a[3] == "G_OR") &&
         arr(args[0])[0] == "read" && arr(args[1])[0] == "read";
}
unsigned span(const A &body, unsigned i, unsigned end, unsigned period) {
  if (i + 2 * period > end)
    return 0;
  for (unsigned j = 0; j < period; j++)
    if (!binary(arr(body[i + j])))
      return 0;
  unsigned k = period;
  for (; i + k < end; k++) {
    auto &base = arr(body[i + k % period]), &next = arr(body[i + k]);
    auto &x = arr(base[4]), &y = arr(next[4]);
    unsigned offset = k - k % period;
    if (!binary(next) || base[1] != next[1] || base[3] != next[3] ||
        x[1] != y[1] || arr(x[0])[1] != arr(y[0])[1] ||
        integer(next[2]) != integer(base[2]) + offset ||
        integer(arr(y[0])[2]) != integer(arr(x[0])[2]) + offset)
      break;
  }
  return k - k % period;
}
void run(raw_ostream &s, const A &body, unsigned i, unsigned count,
         unsigned period) {
  s << "((List.range " << count / period << ").flatMap fun j => [";
  for (unsigned k = 0; k < period; k++) {
    auto &mi = arr(body[i + k]);
    auto &a = arr(mi[4]);
    if (k)
      s << ",";
    s << "⟨" << mi[1] << "," << mi[2] << " + j*" << period << ",.bin ."
      << mi[3].getAsString()->drop_front(2).lower()
      << " (.input (n:=" << arr(a[0])[1] << ") (" << arr(a[0])[2] << " + j*"
      << period << ")) (.input (n:=" << arr(a[1])[1] << ") " << arr(a[1])[2]
      << ")⟩";
  }
  s << "])";
}
void chunk(raw_ostream &s, const A &body, unsigned first, unsigned end) {
  bool list = false, more = false;
  for (unsigned i = first; i < end;) {
    unsigned best = 0, period = 0;
    for (unsigned p = 1; p <= 8; p++) {
      unsigned count = span(body, i, end, p);
      if (count >= 8 && count >= 2 * p && count > best) {
        best = count;
        period = p;
      }
    }
    if (!best && list)
      s << ",";
    else {
      if (list)
        s << "]";
      if (more)
        s << " ++ ";
      list = !best;
      more = true;
      if (list)
        s << "[";
    }
    if (best) {
      run(s, body, i, best, period);
      i += best;
    } else
      emitInstruction(s, arr(body[i++]));
  }
  if (list)
    s << "]";
  if (!more)
    s << "[]";
}
} // namespace
// Each piece gets its own kernel proof. No timeout or limit check is
// replaced by an assumption about the common context.
void emitContext(raw_ostream &s, StringRef name, StringRef relation,
                 const A &body, unsigned first, unsigned end) {
  unsigned count = 0;
  do {
    unsigned stop = std::min(first + 192, end);
    s << "def " << name << count << " : List Inst := ";
    chunk(s, body, first, stop);
    s << "\ntheorem " << name << count << "OK : InstsSim " << relation << " "
      << name << count << " " << name << count << " " << relation
      << " := InstsSim.same (by decide +kernel)\n";
    first = stop;
    ++count;
  } while (first < end);
  s << "def " << name << "Code : List Inst := ";
  for (unsigned i = 0; i < count; i++) {
    if (i)
      s << " ++ (";
    s << name << i;
  }
  s << std::string(count - 1, ')') << "\ntheorem " << name << "Sim : InstsSim "
    << relation << " " << name << "Code " << name << "Code " << relation
    << " :=\n  ";
  for (unsigned i = 0; i < count; i++) {
    if (i)
      s << ".append (";
    s << name << i << "OK";
  }
  s << std::string(count - 1, ')') << "\n";
}
} // namespace mir
