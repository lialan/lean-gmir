//===- LeanWorker.cpp - Exchange a framed Lean worker request -------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "LeanWorker.h"
#include "Driver.h"
#include "LLVMPin.h"
#include "llvm/Support/Endian.h"

namespace mir {
// Use Lean's existing framed worker for decoding and evaluation. Certificates
// go through the separate kernel and library checks in the proof driver.
V askWorker(const Options &Opt, StringRef Method, A Items) {
  auto Request = bytes(O{{"protocol", 2},
                         {"llvm", LLVMPin},
                         {"profile", "pure-stable-scalar-v1"},
                         {"method", Method},
                         {"items", std::move(Items)}});
  require(Request.size() <= 262144, "oversized Lean worker request");
  auto In = Opt.tmp / (Method + ".in").str();
  auto Out = Opt.tmp / "worker.out";
  std::string Header(4, 0);
  support::endian::write32be(Header.data(), Request.size());
  fs::remove(In);
  save(In, Header + Request);
  require(!execute({(Opt.root / ".lake/build/bin/gmir").string()}, Out, In),
          "Lean worker failed");
  auto Reply = readFile(Out.native());
  require(Reply.size() >= 4 &&
              support::endian::read32be(Reply.data()) == Reply.size() - 4,
          "invalid Lean worker frame");
  return parse(StringRef(Reply).drop_front(4), false, 264);
}
} // namespace mir
