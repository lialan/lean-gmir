#pragma once
#include "Facts.h"
#include "llvm/CodeGen/MIRPrinter.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/Endian.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SHA256.h"
#include <cstdlib>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#endif
namespace mircapture {
using namespace llvm;
inline std::string digest(StringRef data) {
#ifdef __APPLE__
  if (data.size() <= UINT32_MAX) {
    uint8_t sum[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256(data.data(), data.size(), sum);
    return toHex(sum, true);
  }
#endif
  SHA256 H;
  H.update(data);
  return toHex(H.final(), true);
}
inline void require(bool C, const char *What) {
  if (!C)
    report_fatal_error(What, false);
}
struct Record {
  std::string pm, id, canon, fn;
  unsigned number, seq, parent, occ;
  bool take;
};
struct Recorder {
  std::unique_ptr<raw_fd_ostream> stream;
  std::string name, tmp, spec, source, inputHash;
  unsigned serial = 0;
  SHA256 hash;
  std::vector<Record> stack;
  std::map<std::tuple<std::string, unsigned, std::string, std::string>,
           unsigned>
      counts;
  void emit(json::Object O) {
    O["seq"] = ++serial;
    std::string data;
    raw_string_ostream OS(data);
    OS << json::Value(std::move(O));
    require(data.size() <= 64 * 1024 * 1024 &&
                stream->tell() + 4 + data.size() <= 512 * 1024 * 1024,
            "MIR capture size exceeded");
    char b[4];
    support::endian::write32be(b, data.size());
    stream->write(b, 4);
    *stream << data;
    hash.update(StringRef(b, 4));
    hash.update(data);
  }
  void begin(StringRef path, int argc, char **argv) {
    auto *output = std::getenv("MIR_CAPTURE");
    if (!output)
      return;
    auto *filter = std::getenv("MIR_PASSES");
    require(filter && *filter && path != "-" && !path.empty(),
            "capture needs MIR_PASSES and a file input");
    spec = filter;
    name = output;
    source = path.str();
    require(!sys::fs::exists(name), "capture output already exists");
    auto B = MemoryBuffer::getFile(path);
    require(bool(B), "cannot read MIR input");
    inputHash = digest((*B)->getBuffer());
    SmallString<256> temp;
    int fd;
    require(!sys::fs::createUniqueFile(name + ".tmp-%%%%%%", fd, temp),
            "cannot open MIR stream");
    tmp = temp.str().str();
    stream = std::make_unique<raw_fd_ostream>(fd, true);
    json::Array args;
    for (int i = 1; i < argc; ++i)
      args.push_back(argv[i]);
    auto exe = MemoryBuffer::getFile(
        sys::fs::getMainExecutable(argv[0], (void *)&digest));
    require(bool(exe), "cannot identify compiler");
    SmallString<256> cwd;
    require(!sys::fs::current_path(cwd), "missing cwd");
    emit(json::Object{{"phase", "begin"},
          {"format", "NativeRun/v1"},
          {"passes", spec},
          {"argv", std::move(args)},
          {"input", source},
          {"cwd", cwd.str()},
          {"inputHash", inputHash},
          {"compiler", digest((*exe)->getBuffer())},
          {"pin", MIR_LLVM_PIN},
          {"adapter", MIR_ADAPTER_HASH}});
  }
  bool selected(StringRef id, StringRef canon) const {
    SmallVector<StringRef> names;
    StringRef(spec).split(names, ',');
    return (!id.empty() && is_contained(names, id)) ||
           (!canon.empty() && is_contained(names, canon));
  }
  template <typename Manager>
  void event(Manager &M, const MachineFunction *MF, StringRef PM, StringRef ID,
             StringRef Canon, StringRef Phase,
             std::optional<json::Object> Snapshot = std::nullopt) {
    if (!stream)
      return;
    bool close = Phase == "exit" || Phase == "invalidated";
    Record R{PM.str(),
             ID.str(),
             Canon.str(),
             MF ? MF->getName().str() : "",
             MF ? MF->getFunctionNumber() : 0,
             serial + 1,
             stack.empty() ? 0 : stack.back().seq,
             0,
             MF && selected(ID, Canon)};
    if (close) {
      require(!stack.empty() && stack.back().pm == PM && stack.back().id == ID,
              "MIR callback mismatch");
      if (Phase == "exit")
        require(stack.back().number == R.number && stack.back().fn == R.fn,
                "MIR function changed");
      R = stack.back();
      stack.pop_back();
    } else if (Phase == "enter") {
      R.occ = counts[{R.pm, R.number, R.fn, R.id}]++;
      stack.push_back(R);
    }
    json::Object E{
        {"phase", Phase},      {"pm", R.pm},         {"id", R.id},
        {"canon", R.canon},    {"fn", R.fn},         {"number", R.number},
        {"invocation", R.seq}, {"parent", R.parent}, {"occurrence", R.occ}};
    if (MF && ((R.take && (Phase == "enter" || Phase == "exit")) ||
               Phase == "import")) {
      std::string mod, text;
      raw_string_ostream A(mod), B(text);
      printMIR(A, *MF->getFunction().getParent());
      printMIR(B, M, *MF);
      E["side"] = json::Object{{"format", "Side/v1"},
                               {"module", std::move(mod)},
                               {"mir", std::move(text)},
                               {"facts", machineFacts(*MF)}};
    }
    if (Snapshot)
      E["module"] = std::move(*Snapshot);
    emit(std::move(E));
  }
  void finish() {
    if (!stream)
      return;
    require(stack.empty(), "incomplete MIR invocation");
    auto B = MemoryBuffer::getFile(source);
    require(B && inputHash == digest((*B)->getBuffer()), "MIR input changed");
    emit(json::Object{{"phase", "end"},
          {"frames", serial},
          {"digest", toHex(hash.result(), true)}});
    stream->close();
    require(!stream->has_error(), "capture write error");
    require(!sys::fs::create_hard_link(tmp, name),
            "cannot publish MIR capture");
    sys::fs::remove(tmp);
  }
};
inline Recorder Capture;
} // namespace mircapture
