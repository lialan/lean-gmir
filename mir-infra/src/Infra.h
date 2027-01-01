#pragma once
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <vector>
namespace mir {
using namespace llvm;
using V = json::Value;
using A = json::Array;
using O = json::Object;
void require(bool ok, const Twine &what);
std::string sha(StringRef bytes);
std::string bytes(const V &v);
inline constexpr size_t MaxFileBytes = 512 * 1024 * 1024;
std::string readFile(StringRef path);
V parse(StringRef Data, bool AllowTrailingNewlines = false, int MaxDepth = 96);
std::string getMIRFunctionKey(StringRef Name, unsigned &Anonymous);
V loadMIRFile(StringRef File, StringRef Side);
std::string renderMIRFile(const V &Endpoint, StringRef File);
void checkMIRFile(const V &Endpoint, StringRef File, StringRef Delta);
const O &obj(const V &v);
const A &arr(const V &v);
const V &field(const O &o, StringRef key);
const O &object(const O &o, StringRef key);
const A &array(const O &o, StringRef key);
std::string str(const O &o, StringRef key);
unsigned integer(const V &v);
unsigned num(const O &o, StringRef key);
bool flag(const O &o, StringRef key);
struct Pair {
  O identity;
  V old, now;
};
struct Run {
  O header;
  std::vector<Pair> pairs, Modules;
  A skips, imports, timeline, missing;
  std::string digest;
};
unsigned snapshotVersion(const O &Facts);
Run decode(StringRef file);
void printMIRDump(raw_ostream &OS, const Run &Capture, bool Old);
Run supplied(StringRef left, StringRef right);
void requireEqual(const V &Expected, const V &Actual, StringRef Reason);
V delta(const V &a, const V &b);
V applyDelta(const V &a, const V &d);
struct SearchOptions {
  unsigned budget = 200000;
  bool collide = false;
  A joints;
};
V analyze(const Pair &p, const SearchOptions &options);
V explain(const V &side, unsigned seed);
void check(const Pair &p, const O &result);
} // namespace mir
