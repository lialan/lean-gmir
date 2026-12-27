//===- Total.cpp - Check termination certificates -------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Control.h"
#include "llvm/ADT/BitVector.h"

namespace mir {
EntryRegisters entryRegisters(const O &Binding, bool Total) {
  EntryRegisters Reads;
  if (auto *Blocks = Binding.getArray("blocks")) {
    for (const auto &Input : array(obj((*Blocks)[0]), "inputs"))
      Reads.emplace(integer(arr(Input)[0]), integer(arr(Input)[1]));
  } else if (Total) {
    // The complete ABI includes inputs which only one side still copies.
    unsigned Index = 1u << 20;
    for (const auto &Width : array(object(Binding, "dag"), "inputs"))
      Reads.emplace(integer(Width), Index++);
  } else {
    for (const auto &Inst : array(obj(array(Binding, "programs")[0]), "insts"))
      for (const auto &Arg : arr(arr(Inst)[4]))
        if (arr(Arg)[0] == "read" && integer(arr(Arg)[2]) >= (1u << 20))
          Reads.emplace(integer(arr(Arg)[1]), integer(arr(Arg)[2]));
  }
  return Reads;
}

using Reachability = std::vector<BitVector>;

// Control bindings are bounded to 16 blocks. The number of reachable blocks
// decreases on every edge leaving an SCC. Inside an SCC, count reachability
// again after cutting the edges which update the proposed counter.
static void closePaths(Reachability &Paths) {
  for (unsigned I = 0; I < Paths.size(); ++I)
    for (auto &Row : Paths)
      if (Row.test(I))
        Row |= Paths[I];
}

namespace {
struct Transition {
  unsigned From, To;
  std::set<unsigned> Steps;
  std::optional<unsigned> Nonzero;
};

} // namespace

using Constants = std::map<unsigned, unsigned>;
static Transition describeEdge(const O &Block, unsigned From, const A &Edge,
                               bool Taken, const Constants &Known) {
  Transition T{From, integer(Edge[0]), {}, {}};
  for (const auto &Value : array(Block, "old")) {
    const auto &Inst = arr(Value);
    const auto &Args = arr(Inst[4]);
    unsigned Dst = integer(Inst[2]);
    if (Args.size() != 2)
      continue;
    unsigned Src = integer(arr(Args[0])[2]);
    auto It = Known.find(integer(arr(Args[1])[2]));
    if (It == Known.end())
      continue;
    if (Dst == num(Block, "oldCondition") && !It->second &&
        Inst[3] == (Taken ? "G_ICMP:ne" : "G_ICMP:eq"))
      T.Nonzero = Src;
    if (!(Inst[3] == "G_SUB" && It->second == 1) &&
        !(Inst[3] == "G_ADD" && It->second == UINT32_MAX))
      continue;
    for (const auto &Copy : arr(Edge[1])) {
      const auto &Phi = arr(Copy);
      if (Phi[2] == Src && arr(arr(Phi[4])[0])[2] == Dst)
        T.Steps.insert(Src);
    }
  }
  return T;
}

// Infer candidates only. In particular the kernel must prove that the
// arithmetic step is exactly -1, its guard excludes zero, and every PHI
// transfer preserves all the destination facts on that particular edge.
static void emitRanks(raw_ostream &OS, const A &Blocks) {
  unsigned N = Blocks.size();
  Reachability Paths(N, BitVector(N));
  std::vector<Transition> Edges;
  Constants Known;
  for (const auto &Block : Blocks)
    for (const auto &Value : array(obj(Block), "old")) {
      const auto &Inst = arr(Value);
      if (Inst[3] != "G_CONSTANT")
        continue;
      unsigned Bits;
      require(!arr(arr(Inst[4])[0])[2].getAsString()->getAsInteger(16, Bits),
              "invalid countdown constant");
      Known[integer(Inst[2])] = Bits;
    }
  for (unsigned I = 0; I < N; ++I) {
    Paths[I].set(I);
    const auto &B = obj(Blocks[I]);
    const auto &Out = array(B, "oldEdges");
    for (unsigned J = 0; J < Out.size(); ++J) {
      Edges.push_back(describeEdge(B, I, arr(Out[J]), J == 0, Known));
      Paths[I].set(Edges.back().To);
    }
  }
  closePaths(Paths);
  std::vector<std::optional<unsigned>> Counters(N);
  for (const auto &Guard : Edges) {
    if (!Guard.Nonzero || !Paths[Guard.To].test(Guard.From))
      continue;
    const auto &Component = Paths[Guard.From];
    if (llvm::none_of(Edges, [&](const Transition &T) {
          return Paths[T.From] == Component && Paths[T.To] == Component &&
                 T.Steps.count(*Guard.Nonzero);
        }))
      continue;
    for (unsigned I = 0; I < N; ++I)
      if (Paths[I] == Component && !Counters[I])
        Counters[I] = Guard.Nonzero;
  }
  Reachability Keep(N, BitVector(N));
  for (const auto &T : Edges)
    if (Counters[T.From] && Paths[T.From] == Paths[T.To] &&
        !T.Steps.count(*Counters[T.From]))
      Keep[T.From].set(T.To);
  closePaths(Keep);
  OS << "def terminationFacts : Nat → TermFacts\n";
  for (unsigned I = 0; I < N; ++I) {
    OS << "  | " << I << " => { stage := " << Paths[I].count() << ", defs := B"
       << I << ".ins.map (fun x => (x.1,x.2.1))";
    if (I)
      OS << ", consts := ca";
    if (auto Counter = Counters[I]) {
      OS << ", pos := " << Keep[I].count() << ", ctr := some (32," << *Counter
         << ")";
      if (I && llvm::all_of(Edges, [&](const Transition &T) {
            return T.To != I || T.Nonzero == Counter;
          }))
        OS << ", nz := [(32," << *Counter << ")]";
    }
    OS << " }\n";
  }
  OS << "  | _ => {}\n";
}

std::string totalClaim(const O &Binding, bool Negative, bool Cycles) {
  std::string Source;
  raw_string_ostream OS(Source);
  auto Inputs = entryRegisters(Binding, true);
  OS << "\ndef admissibleInputs : List (Nat × Nat) := [";
  interleaveComma(Inputs, OS, [&](auto R) {
    OS << "(" << R.first << "," << R.second << ")";
  });
  OS << "]\n";
  if (Negative) {
    OS << "def witnessRegs : List (Nat × Nat × Nat) := [";
    unsigned Index = 0;
    interleaveComma(Inputs, OS, [&](auto R) {
      OS << "(" << R.first << "," << R.second << ",inputs[" << Index++
         << "]?.getD 0)";
    });
    OS << "]\ntheorem totalVerified : ¬beforeP.Total afterP (DefinedOn "
          "admissibleInputs) :=\n"
       << "  Program.not_total_of_endings (xs:=witnessRegs) "
       << (Cycles ? "(eo:=oldEnd) (en:=newEnd)" : "(eo:=ending) (en:=ending)")
       << " (by decide +kernel) (by decide +kernel)\n";
  } else {
    if (const auto *Blocks = Binding.getArray("blocks"))
      emitRanks(OS, *Blocks);
    else
      OS << "def terminationFacts : Nat → TermFacts := fun _ => {}\n";
    OS << R"(theorem totalVerified : beforeP.Total afterP (DefinedOn admissibleInputs) :=
  Program.total_of_certificate (Γ:=terminationFacts) programVerified
    (by decide +kernel) (by decide +kernel)
)";
  }
  unsigned Expansions = 0;
  if (Negative && Binding.getArray("programs"))
    Expansions = emitExpansions(OS, Binding, array(Binding, "programs"));
  OS << "open Lean\nrun_cmd do\n  for name in [``totalVerified";
  for (unsigned I = 0; I < Expansions; ++I)
    OS << ", ``expansion" << I;
  OS << R"(] do
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
  IO.println "TOTAL_KERNEL_CHECKED"
)";
  return Source;
}
} // namespace mir
