#!/usr/bin/env python3
"""Inspect paths or audit the checkout and built CLI. --stale lists static changes with current statements.

The Lean check follows executable commands and definitions. A theorem or
example using decide on a literal table is not itself an execution root.
"""
import ast
import hashlib
from collections import Counter, defaultdict
from copy import copy
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[1]
ENTRIES = set("sample samples sampled trials sample_rows boundary_rows differential entry_states find_refutation sweep poison_witness fusion_entries trial_values sample_inputs random_inputs trial_rows random_rows sampled_inputs probe_inputs related_inputs".split())
GENERATORS = set("random _random secrets urandom getrandom rand randbits randbytes randbelow randrange randint "
                 "getrandbits Random SystemRandom RandomState default_rng token_bytes token_hex token_urlsafe "
                 "xorshift splitmix64 lcg uuid4 prng PCG64 MT19937 Philox randn randperm manual_seed random_bytes random_device".split())
# One normalized statement per entry. Only the concrete site (or a data
# field with a forbidden spelling) can match, never an import or generator.
EXCEPTIONS = {
    ("GMIR/Separate/Float.lean", "normalize", "e193d47069530b2a73ed36f6"): "docs/zero-fuzzing.md, C++ driver: one circuit step for each bit of the shift distance",
    ("GMIR/Separate/Float.lean", "remainder", "49461c7d4edd936d3bfcbf3a"): "docs/zero-fuzzing.md, C++ driver: one circuit step for each quotient bit",
    ("GMIR/Separate/Float.lean", "squareRootOf", "7153bb73da145389a9124233"): "docs/zero-fuzzing.md, C++ driver: one circuit step for each result bit",
    ("GMIR/Separate/Path.lean", "runLine", "ac19e943fed7854c04642890"): "docs/zero-fuzzing.md, C++ driver: execute the instructions of one block in the circuit",
    ("GMIR/Separate/Path.lean", "siteBits", "c2a734f726bfed25ebf4dcab"): "docs/zero-fuzzing.md, C++ driver: the positions of the choice bits of one instruction",
    ("GMIR/Separate/Path.lean", "step", "6dcffcad9b011a5dccae35fc"): "docs/zero-fuzzing.md, C++ driver: the terms of one instruction in the circuit",
    ("GMIR/Separate/Scalar.lean", "quotients", "498942a4d4a27a7c4ef6faff"): "docs/zero-fuzzing.md, C++ driver: one circuit step for each quotient bit",
    ("GMIR/Separate/Scalar.lean", "traps", "1483c177365d45d00bcfdf77"): "docs/zero-fuzzing.md, C++ driver: the trap condition of each expression in the circuit",
    ("GMIR/Separate/Scalar.lean", "zeros", "53030bc4891ea54a1f4868a9"): "docs/zero-fuzzing.md, C++ driver: select the position of the first one bit in the circuit",
    ("GMIR/Separate/Search.lean", "coinKeys", "017264b8736e2d363942be18"): "docs/zero-fuzzing.md, C++ driver: order the choice bits for the least model",
    ("GMIR/Separate/Search.lean", "coinsOf", "796fbd251e5d28c6fb31b0f1"): "docs/zero-fuzzing.md, C++ driver: read the choices from the model",
    ("GMIR/Separate/Search.lean", "endsClash", "c0395a9ee22d1d43dfd9df38"): "docs/zero-fuzzing.md, C++ driver: state the difference of the two endings",
    ("GMIR/Separate/Search.lean", "program", "d774c19b7a5e2adc2de9cc7b"): "docs/zero-fuzzing.md, C++ driver: read the repeated state from the model",
    ("GMIR/Separate/Search.lean", "rewrite", "3a24f356d227ce87c7a40f1e"): "docs/zero-fuzzing.md, C++ driver: read the poison inputs from the model",
    ("GMIR/Separate/Search.lean", "walk", "5e469e9e4cfb0ad47ce2a00a"): "docs/zero-fuzzing.md, C++ driver: one symbolic state for each step within the bound of the query",
    ("mir-infra/gmir/Canonicalize.cpp", "emitCanonicalization", "0946706efe1dc2d8cd8e2435"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the bit of one source sign in the complete split of matchingSigns",
    ("mir-infra/gmir/Canonicalize.cpp", "emitCanonicalization", "113dde7d6f19b632f2d9f63f"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the source choice for a known NaN result, from a list that is complete by FPOp.fixed_choices",
    ("mir-infra/gmir/Canonicalize.cpp", "emitCanonicalization", "19c897704f657489c4cb4b13"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the recorded assignment of a certificate",
    ("mir-infra/gmir/Canonicalize.cpp", "emitCanonicalization", "43baf70ca3ec6b08a5bd3144"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the entry contract of the claim",
    ("mir-infra/gmir/Canonicalize.cpp", "emitCanonicalization", "688d5d96a457a174038a39c7"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the source choice for a known NaN result, from a list that is complete by FPOp.fixed_choices",
    ("mir-infra/gmir/Canonicalize.cpp", "emitCanonicalization", "7ce7a9543f0dbed94886e419"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the source choice for a known NaN result, from a list that is complete by nanFixed_choices",
    ("mir-infra/gmir/Canonicalize.cpp", "emitCanonicalization", "f4e252d234fb6ff5a74931a0"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the source choice for a known NaN result, from a list that is complete by FPWide.fixed_choices",
    ("mir-infra/gmir/ClosedRewrite.cpp", "packedMaskTerm", "fb49c7bb4b3b0b76c23bbc0b"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: program templates for the immediate operand, compared with the complete DAG",
    ("mir-infra/gmir/ClosedRewrite.cpp", "rotateTerm", "419bbd9f2dd5c8131e70dffb"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: one theorem for each registered width and direction",
    ("mir-infra/gmir/ClosedRewrite.cpp", "rotateTerm", "a01775fd28856a6e32f0df67"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the mask literal of the program template",
    ("mir-infra/gmir/Conditions.cpp", "bindConditions", "405d02237435ea1a0431c2a8"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: read one entry register from the model of the solver",
    ("mir-infra/gmir/Conditions.cpp", "bindConditions", "408caa3b2a0e0d4074ff94b0"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the answer of the solver query",
    ("mir-infra/gmir/Conditions.cpp", "emitConditions", "2813660193ddcb8c8b629de6"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the recorded assignment of a certificate",
    ("mir-infra/gmir/Conditions.cpp", "emitConditions", "4f9e4a70e60503740cbaaf9c"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the entry registers of the solver query",
    ("mir-infra/gmir/Effects.cpp", "emitFinalBytes", "a0bc5daf466cf5f9048eabd4"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: print the bytes that the programs of the checked witness write",
    ("mir-infra/gmir/Effects.cpp", "emitFixedProof", "706d0f42ae05a53833ce0ed2"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the answer of the query as registers",
    ("mir-infra/gmir/Effects.cpp", "emitFixedProof", "85d3867222dbe91d0ae29f80"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the entry registers of the query",
    ("mir-infra/gmir/Effects.cpp", "emitReadProof", "104b34a1590f622a71363089"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the reply from the answer of the query",
    ("mir-infra/gmir/Effects.cpp", "emitReadProof", "b56e807f6bf64d352cbffdd0"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: a legal address of the volatile request, from its alignment",
    ("mir-infra/gmir/Lanes.cpp", "emitLanes", "7a92ad4d36cfa8ead73fab50"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the answer of the query for one lane as an assignment of the complete rule",
    ("mir-infra/gmir/Lanes.cpp", "emitLanes", "2574838411783900599ed802"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: print the inputs of the checked assignment",
    ("mir-infra/gmir/Policies.cpp", "volatileHalfwords", "7650710927185703d5a6445c"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the alignments of the three loads in the expected LLVM text",
    ("mir-infra/gmir/Projection.h", "", "c113d0795f0a5fecf00ab469"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the set of freeze numbers that one output uses",
    ("mir-infra/gmir/Proof.cpp", "emitSignBits", "60795abf88423de645627c19"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: one equation of the sign mask for each lane width",
    ("mir-infra/gmir/Proof.cpp", "leanSource", "0c769a1ad303c3c9dcb2c691"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the recorded assignment of a certificate",
    ("mir-infra/gmir/Proof.cpp", "leanSource", "0ef67eaa4d29a6cf92059b9b"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the answer of the query or of the certificate as an assignment",
    ("mir-infra/gmir/Proof.cpp", "leanSource", "3502a5d92c08ec8d8cab08fa"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: print the lanes of the checked assignment",
    ("mir-infra/gmir/Proof.cpp", "leanSource", "95da7310d58f7dab0d6375d6"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the answer of the query or of the certificate as an assignment",
    ("mir-infra/gmir/Proof.cpp", "leanSource", "be75725ecefff1119677dc64"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the answer of the query or of the certificate as an assignment",
    ("mir-infra/gmir/RegisterBytes.cpp", "firstFPRWidth", "4d5b4de50d6c10e29798406b"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the byte sizes of the AArch64 register classes",
    ("mir-infra/gmir/RegisterBytes.cpp", "firstFPRWidth", "9e9befa8947ccf46c4256c07"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the byte sizes in the AArch64 instruction names",
    ("mir-infra/gmir/RunOptions.cpp", "supportsReferenceLayout", "a910afce46a123ab9ed51cbd"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the integer types whose alignment the layout must limit",
    ("mir-infra/gmir/Total.cpp", "totalClaim", "89d3509a325076f227328b85"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the answer of the query as registers",
    ("mir-infra/llvm/Tracking.h", "inferIndexTarget", "4cc77f2538af5273dffc181b"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the set of LLVM targets that know a register name",
    ("mir-infra/llvm/Tracking.h", "inferIndexTarget", "c01f97662539dc4b1741a494"): "docs/zero-fuzzing.md, Permitted sites in the C++ driver: the set of LLVM targets that know an opcode name",
    ("GMIR/Opaque.lean", "slots", "37fd8f4d6b1375bcb2fc501a"): "list the consecutive result slots of each operation in the supplied program",
    ("GMIR/Opaque.lean", "slots", "96133a9fb516eb883836b9e2"): "list the consecutive result slots of one supplied site",
    ("GMIR/Opaque.lean", "operand", "fcb8df5857d230e0d8b2f11a"): "read each operand of the supplied site from the registers",
    ("GMIR/FPMemoryRefute.lean", "Results", "81b93ce29ed250da6a41f39a"): "state the behavior of a program at the end of a symbolic run",
    ("tests/machine/IsaBridge.lean", "operands", "be22bfd56b3f22b80a9159c9"): "list the operand slots of one instruction for every register number",
    ("GMIR/MemoryReads.lean", "resume", "d6bddb2a10f5c44810ab6f8e"): "write each reply lane of a supplied volatile read",
    ("GMIR/MemoryReads.lean", "RefinesWith", "9b155a1c99afa56ed97d01f8"): "quantify both continuations over matching volatile read requests",
    ("GMIR/PickedRead.lean", "Refines", "5aaa9d373e05368679b9e0bc"): "quantify over target and source choices of the supplied read",
    ("GMIR/WaveRead.lean", "source", "4478cfe14bab028e6d27fc1a"): "select the requested active lane from EXEC",
    ("GMIR/WaveRead.lean", "observe", "e15383b356d74cce5fdcedaf"): "execute the continuation of the supplied lane read",
    ("mir-infra/build.sh", "", "6c574e63f1049f25bde67db0"): "fingerprint the LLVM adapter sources for capture provenance",
    ("mir-infra/tests/capture.sh", "", "b01f9d8e389cb43526682062"): "capture the pinned AArch64 shuffle-to-insert MIR file",
    ("mir-infra/tests/census.py", "main", "b88bbeea7bab2f578f6ebed7"): "run the compiler pass on a frozen census file",
    ("mir-infra/tests/census.py", "main", "29a345ed17d3fcad10bf1060"): "strictly replay the evidence for that census file",
    ("mir-infra/tests/census.py", "main", "bb19ef37a209bd609d90a325"): "serialize coverage and diagnostics for the frozen function names",
    ("mir-infra/tests/file-diff.py", "", "1bbe018e1b4c0775e2f25455"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/file-diff.py", "", "7e14b978164dc0ef7f15839a"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/file-diff.py", "", "2af5b1e5d8ffc08c2100f2ea"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/file-diff.py", "", "f79a63c7f0e9987305532639"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/file-diff.py", "", "97e11b8dad175b535ca7803b"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/file-diff.py", "", "7e84b527ae7e30c07974ee9c"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/file-diff.py", "", "85637ea5b9d4d98844f8095b"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/file-diff.py", "", "52c8592b855c8c0bebdca01b"): "strict replay of recorded file differences and verdicts",
    ("mir-infra/tests/float-flags.py", "", "048944747eddcbf4a35ec7b2"): "strict replay of the recorded floating flag proofs",
    ("mir-infra/tests/float-subtract.py", "check_pairs", "33b8145bff09ffa284006fa6"): "construct a typed MIR instruction list for a subtraction regression",
    ("mir-infra/tests/float-subtract.py", "check_pairs", "c34d59e510b5d62a320b37b8"): "construct a typed MIR instruction list for a subtraction regression",
    ("mir-infra/tests/float-subtract.py", "check_pairs", "17b9f8fb35755ae75656ae72"): "construct a typed MIR instruction list for a subtraction regression",
    ("mir-infra/tests/replay-claims.py", "", "7d4049d0efe989c9ea919943"): "strict replay of a fixed long-chain claim or its malformed variant",
    ("mir-infra/tests/replay-claims.py", "", "8213ae40e6d8d7416daf430c"): "strict replay of a fixed long-chain claim or its malformed variant",
    ("mir-infra/tests/replay-claims.py", "", "7a9578aa69a158bc3087ed90"): "strict replay of a fixed long-chain claim or its malformed variant",
    ("mir-infra/tests/review.py", "", "048944747eddcbf4a35ec7b2"): "strict replay of recorded review evidence",
    ("mir-infra/tests/rewrite-witness.py", "", "aed725c136369191635c6c26"): "evaluate the recorded certificate counterexample",
    ("mir-infra/tests/rewrite.py", "json_inputs", "ac22562d0216509b36028469"): "explicit carry and sum regression",
    ("mir-infra/tests/rewrite.py", "lane_inputs", "99b1dc324a5678de69b12a5f"): "explicit vector lane and extension regressions",
    ("mir-infra/tests/rewrite.py", "widening_inputs", "4b44e786e821954aa11dd6bc"): "explicit widening product regression",
    ("mir-infra/tests/rewrite.py", "check_inputs", "8e44fe6dc768682b740b6fb9"): "explicit input decoding and malformed input regressions",
    ("mir-infra/tests/rewrite.py", "check_inputs", "be1aaf2744b7ec26153524b5"): "explicit input decoding and malformed input regressions",
    ("mir-infra/tests/rewrite.py", "pointer_inputs", "aa336c023aee8b903c5e9e82"): "evaluate the checked-in pointer input file",
    ("mir-infra/tests/rewrite.py", "buffer_inputs", "b74ac8bfaffd166e5a641e12"): "explicit masked buffer index regression",
    ("mir-infra/tests/rewrite.py", "median_inputs", "0fae1e1f62c6479a01553c93"): "explicit median NaN and poison expectations",
    ("mir-infra/tests/rewrite.py", "scale_inputs", "209a0f81d73c90589c79e368"): "explicit frexp and ldexp bit pattern expectations",
    ("mir-infra/tests/rewrite.py", "scale_inputs", "ef50a6f8d12325e44bf223dc"): "explicit frexp and ldexp bit pattern expectations",
    ("mir-infra/tests/rewrite.py", "vector_inputs", "3104fe2aed02cbccfef3c75a"): "explicit vector guard, index and packing expectations",
    ("mir-infra/tests/rewrite.py", "vector_inputs", "8c20ab54ef24e827ba08b0ee"): "explicit vector guard, index and packing expectations",
    ("mir-infra/tests/rewrite.py", "vector_inputs", "86cbf9d397f9b21f74fc211a"): "explicit vector guard, index and packing expectations",
    ("mir-infra/tests/rewrite.py", "vector_inputs", "5c99c5aa83c0c73685a3e024"): "explicit vector guard, index and packing expectations",
    ("mir-infra/tests/rewrite.py", "scalable_inputs", "3e4273c6fbed0d3b2a85b369"): "scalable vector layout and invalid vscale regressions",
    ("mir-infra/tests/rewrite.py", "scalable_inputs", "b850127345a6d4f7e728b214"): "scalable vector layout and invalid vscale regressions",
    ("mir-infra/tests/rewrite.py", "scalable_inputs", "a124252edf6581f62cc8d86f"): "scalable vector layout and invalid vscale regressions",
    ("mir-infra/tests/rewrite.py", "scalable_inputs", "7a0ca67457e39f7311000d17"): "scalable vector layout and invalid vscale regressions",
    ("mir-infra/tests/rewrite.py", "flag_inputs", "be66b5f3c272f665ab0b2fc6"): "explicit signed, unsigned and nonnegative poison expectations",
    ("mir-infra/tests/rewrite.py", "check_case", "5bb9a6de720ade0c9c1d5ab7"): "evaluate the counterexample returned by proof or replay",
    ("mir-infra/tests/standalone.sh", "", "a100bd96ad767d0599ccfed2"): "FileCheck the pinned AArch64 shuffle-to-insert MIR file",
    ("mir-infra/tests/translation.py", "", "048944747eddcbf4a35ec7b2"): "strict replay of recorded translation evidence",
    ("mir-infra/tests/wordsym.py", "", "93843f8541a65f0541a01ddd"): "evaluate the recorded guarded word counterexample",
    ("tests/test_region_compose.py", "Composition.test_past_the_budget_the_kernel_mode_reports_unknown", "e4c34b097da7b1e2bf4bbd02"): "strict replay of the kernel budget regression and modified claims",
    ("tests/test_region_compose.py", "Composition.test_past_the_budget_the_kernel_mode_reports_unknown", "c6252b16914633e390b8552c"): "strict replay of the kernel budget regression and modified claims",
    ("tests/test_region_compose.py", "Composition.test_past_the_budget_the_kernel_mode_reports_unknown", "54c761b6653e812c2173752a"): "strict replay of the kernel budget regression and modified claims",
    ("GMIR/BankLegalize.lean", "writes", "37a2ba52ecc7826fd54909b3"): "assign one byte offset to each supplied 64-bit word in order",
    ("integration/reduction_slice.py", "summary", "b70bd375e7284e04ee7c1fa7"): "track the lane indices and width of the supplied reduction instruction",
    ("tests/test_pr_boundaries.py", "Boundaries.test_undefined_mask_and_index", "44684d0e1b1d04ea07e1d670"): "check the fixed out-of-range index and undefined shuffle lane for poison",
    ("GMIR/Region.lean", "maskedBits", "fc926cbb433feed5981e3ef0"): "visit each bit of the supplied PEXT or PDEP mask in rank order",
    ("tests/test_pr_replay.py", "Slices.test_bit_permutation_lean", "a80735a13ba30090734e2bde"): "set one operand of a fixed bit permutation test row to poison",
    ("tests/test_pr_replay.py", "Slices.test_bit_permutation_lean", "15e9b0cf0e32bfd5368619bc"): "append the explicit poison regression row",
    ("tests/test_pr_replay.py", "Slices.test_bit_permutation_lean", "996a470da9ca331edac26dce"): "compare Lean with the interpreter on fixed bit patterns and poison operands",
    ("tests/test_region_float.py", "Semantics.test_the_expected_verdicts", "21e7d4e615d473c02629fa59"): "fixed vector signaling NaN regression of the independent interpreter",
    ("integration/symbolic_memory.py", "query", "b1edc7a182f2835faf2b30a4"): "check the submitted joint solver model with its registers, coins and bytes",
    ("GMIR/FPWide.lean", "run", "cb61a702bee81622239a7a66"): "the semantics of one instruction with its supplied operands and choice",
    ("GMIR/FPMemoryRefute.lean", "symLoad", "844364c150edb152d7d3e243"): "read the bytes of the submitted load",
    ("GMIR/FPMemoryRefute.lean", "symMemory", "00660e764af00571ab76798e"): "the bytes of one submitted memory access",
    ("AMDGCN.lean", "supports", "cc428342c7c4ae2f654fd221"): "type signature of the supplied intrinsic",
    ("AMDGCN.lean", "request", "d99ad2f830b2248241a3f8e6"): "dispatch user-supplied protocol operands or certificate rows",
    ("GMIR.lean", "checkedRules", "c45def559d896b261e38be47"): "registered theorem certificate schemas for checkedRules at their declared widths",
    ("GMIR/BitOps.lean", "fits", "ae60dc0b14630ac10756f2a6"): "count predicate on a supplied user operand",
    ("GMIR/BitOps.lean", "swapBytes", "f05690b5df0bec1d9af74a62"): "reverse bytes of the user operand",
    ("GMIR/BitShift.lean", "bitAdds", "012832efd8c0849f11c27fe0"): "registered theorem certificate schemas for bitAdds at their declared widths",
    ("GMIR/BitShift.lean", "bitXors", "4ca7c9270f481b7d5c31ec09"): "registered theorem certificate schemas for bitXors at their declared widths",
    ("GMIR/Catalog.lean", "catalog", "6dbc050322c16a68c2229db5"): "registered theorem certificate schemas for catalog at their declared widths",
    ("GMIR/AllDone.lean", "AllDone", "be244e770091636a2768130b"): "proposition quantifying over every machine step at the certificate bound",
    ("GMIR/Choice.lean", "choiceMachine", "7aa0fe9bd83bc469f959bb5c"): "package the supplied user transition relation and totality proof",
    ("GMIR/Choice.lean", "next", "6eb7a9c8b2e59d5281689d4f"): "one transition using certificate choices and state",
    ("GMIR/Choice.lean", "outcomes", "ab2cc79bdbdbe238b72b90e1"): "all semantic outcomes of the supplied instruction at the certificate state",
    ("GMIR/Choice.lean", "refutes", "e665173acd21bcc600ba145d"): "exact solver model or certificate witness checked against both original programs",
    ("GMIR/Choice.lean", "siteValue", "85bd505cb7ef134292635115"): "apply the user operation to certificate operands and the recorded choice",
    ("GMIR/Choice.lean", "siteValue\u2082", "bd3a088a688605932ae5f1b3"): "apply the user operation to certificate operands and the recorded choice",
    ("GMIR/Choice.lean", "siteValue\u2083", "1aa37c92805c445660ee98d6"): "apply the user operation to certificate operands and the recorded choice",
    ("GMIR/Choice.lean", "run", "198faf2b7148f6176b60b031"): "execute the supplied instruction with certificate registers and choice",
    ("GMIR/Choice.lean", "after", "b7183670708fbcf95fc24bf6"): "apply the user terminator to the certificate register state",
    ("GMIR/Choice.lean", "runWith", "0945d5dcd6e1c556d11fca03"): "follow the certificate instruction or block choices from the recorded entry",
    ("GMIR/Choice.lean", "follow", "e29167d88218d1bb2fd2b7a9"): "follow the certificate instruction or block choices from the recorded entry",
    ("GMIR/Choice.lean", "numbers", "9987a5a277cb8051292dec0a"): "all choices for a certificate state, coverage by ChoiceInst.run_mem",
    ("GMIR/Choice.lean", "allRuns", "ae2432c353cca13972426e84"): "all outcomes from certificate registers, coverage by Runs.mem_allRuns",
    ("GMIR/Choice.lean", "allDoneB", "9458d9888b2fa7c7ae03671f"): "check all outcomes at the certificate bound via allDoneB_sound",
    ("GMIR/ChoiceReorder.lean", "value", "b10d359ac8c53aaddd2155a4"): "instruction result for certificate registers and choice",
    ("GMIR/Combine.lean", "combined", "0a55bd94ec55b66abe65877f"): "registered theorem certificate schemas for combined at their declared widths",
    ("GMIR/Compare.lean", "comparisons", "a945bdc4eac53ce8a307567f"): "registered theorem certificate schemas for comparisons at their declared widths",
    ("GMIR/Conversion.lean", "fromInteger", "2417da66a4aef7b079db3331"): "convert the supplied integer operand in the identity monad",
    ("GMIR/Decode.lean", "trapNeed", "4749629850e29aed9bf98874"): "extract the trap condition of the supplied user expression",
    ("GMIR/Decode.lean", "usedNodes", "965f501984d56a3732dec768"): "mark dependencies of outputs in the supplied user DAG",
    ("GMIR/Decode.lean", "coversTraps", "f65b9c511a974b6bcfdb7972"): "compare trap requirements of the supplied user rule",
    ("GMIR/Decode.lean", "instructionBounded", "0b546c734333e8e61d9b2438"): "validate opcode and type widths from the user DAG",
    ("GMIR/Decode.lean", "decodeBounded", "61a326588fdc3a170206ed74"): "compute dependencies of outputs in the user DAG",
    ("GMIR/Extended.lean", "extended", "f03ab0f26d9adc3cc6bf01a2"): "registered theorem certificate schemas at their declared width pairs",
    ("GMIR/FPArithSite.lean", "siteRegs\u2082", "5c16252b282ddb7885dd7ce8"): "apply floating semantics to the certificate registers and choice",
    ("GMIR/FPBits.lean", "supported", "2620c8b6574224a00c27544f"): "supported type widths of a user operation",
    ("GMIR/FPFold.lean", "", "e7c6099b60bd76a89a05b6a3"): "reduce the literal in the goal and prove its computed class by kernel equality",
    ("GMIR/FPFusedSite.lean", "siteRegs\u2083", "f38fb6503baa6d463ec15ea4"): "apply floating semantics to the certificate registers and choice",
    ("GMIR/FPGuard.lean", "", "b3083371c4b481638c61dc20"): "tactic on the supplied proof goal using fpGuardSplit",
    ("GMIR/FPMemory.lean", "step", "b12c091697f0b6d2b3b83649"): "apply a user instruction to the certificate world and choice",
    ("GMIR/FPSelect.lean", "eval", "e4df649bd73fa31e37da4766"): "evaluate the supplied binary32 lane and its choice",
    ("GMIR/FPSelect.lean", "Refines", "3f9bf37978246fdcef427802"): "quantified lane refinement over all inputs and choices",
    ("GMIR/FPProgram.lean", "step", "69c30cca9e580ecca47e35d3"): "apply a user floating instruction to the certificate registers and choice",
    ("GMIR/FPProgram.lean", "Holds", "82a3c81004f946a5dcf3dee9"): "predicate on certificate register facts and quantified choices",
    ("GMIR/FPProgram.lean", "compile", "f2907f350ecb00107b7831b6"): "compile user floating instruction and mode into a choice operation",
    ("GMIR/FPRefute.lean", "symEval", "2d8b791f2655b5b8aeff6493"): "symbolic evaluation on the supplied certificate register facts",
    ("GMIR/FPRefute.lean", "symTraps", "751a9a95da51f88d1bc57f9b"): "trap condition on supplied certificate register facts",
    ("GMIR/FPRefute.lean", "selected", "cc744b147ee7716ab3db9df1"): "floating outcomes for a supplied certificate choice or all choices",
    ("GMIR/FPRefute.lean", "pattern", "879cc8fec0563324e4c46fe4"): "wire symbolic variables for unknown bits of a certificate NaN",
    ("GMIR/FPRefute.lean", "constBits", "7ee2e0d05f566c2b29b2c3f5"): "encode bits of a certificate constant as literals",
    ("GMIR/FPSite.lean", "siteRegs", "50e3fc1f4b0890e257624db2"): "apply floating semantics to the certificate registers and choice",
    ("GMIR/FPWide.lean", "outcomes", "908e70983f47e395319ba1a1"): "all semantic outcomes of the supplied instruction at the certificate state",
    ("GMIR/FPWideRules.lean", "fixed", "6d92a66423a9dc2fd10c4a4a"): "common floating result at the supplied certificate choice via fixed_run",
    ("GMIR/FPWideRules.lean", "exact", "5b7657ff9a5aaac4355656b0"): "exact floating result for the supplied user operands",
    ("GMIR/FieldRules.lean", "fieldRules", "49e05736ac57fc1cd7bdbd13"): "registered theorem certificate schemas for fieldRules at their declared widths",
    ("GMIR/Fixed.lean", "fixedCasts", "ba2c30491666f75309f5e500"): "registered theorem certificate schemas for fixedCasts at their declared widths",
    ("GMIR/Fixed.lean", "fixedSelects", "2f9a0b21cf832ca70e1f11c6"): "registered theorem certificate schemas for fixedSelects at their declared widths",
    ("GMIR/Flagged.lean", "flagless", "d00945b985699cb51c639e59"): "registered theorem certificate schemas for flagless at their declared widths",
    ("GMIR/Float.lean", "intToFloat", "59355cd5e01bfd3c049a4b0e"): "registered theorem certificate schemas for intToFloat at their declared widths",
    ("GMIR/FloatingFold.lean", "pinnedMinmax", "3fc000620b7e763b8c19e9cb"): "minimum or maximum of supplied user operands",
    ("GMIR/FoldRequest.lean", "request", "87fbfc5a5569621ffc15d995"): "dispatch user-supplied protocol operands or certificate rows",
    ("GMIR/Folds.lean", "selectSwap", "797d4966ae6645c41dcad643"): "registered theorem certificate schemas for selectSwap at their declared widths",
    ("GMIR/Folds.lean", "folds", "cfbb0ddc402e75db32672a77"): "registered theorem certificate schemas for folds at their declared widths",
    ("GMIR/GuardedSelect.lean", "guardedSelect", "287eea5b046a6bb128127c09"): "registered theorem certificate schemas for guardedSelect at their declared widths",
    ("GMIR/GuardedSelect.lean", "selectRules", "3c699a8a9f89e28965ce9dc4"): "registered theorem certificate schemas for selectRules at their declared widths",
    ("GMIR/InRange.lean", "EachRun", "5f225b8c0942ac2bc144e942"): "quantify over each run of the user instruction list",
    ("GMIR/InRange.lean", "inRange", "3c848a75b9676a03abd904c5"): "operand range predicate in the certificate environment",
    ("GMIR/Integer.lean", "integers", "36c529411ee73ef9e4f0e911"): "registered theorem certificate schemas for integers at their declared widths",
    ("GMIR/IntegerFold.lean", "request", "91c59b743e6859bb472471b7"): "dispatch user-supplied protocol operands or certificate rows",
    ("GMIR/Legalizer.lean", "bytes", "d4c4db8374cb49950aa0d694"): "byte offsets of memory events in the user program",
    ("GMIR/LoadFacts.lean", "make", "c51fcf1167feea36406347bb"): "construct or check individual bits of a load certificate fact",
    ("GMIR/LoadFacts.lean", "fits", "c2f7d885b9d5385e0ae9d11f"): "construct or check individual bits of a load certificate fact",
    ("GMIR/LoadFacts.lean", "known", "2a6fcafa406de63781d101f3"): "construct or check individual bits of a load certificate fact",
    ("GMIR/LoadFacts.lean", "same", "923d1e1e74743bdbf2840338"): "construct or check individual bits of a load certificate fact",
    ("GMIR/LowBits.lean", "lowRules", "48c7fc53125b4be12c0efda6"): "registered theorem certificate schemas for lowRules at their declared widths",
    ("GMIR/MaskFolds.lean", "booleanFolds", "72aca6ce8c3cec14b827a89c"): "registered theorem certificate schemas for booleanFolds at their declared widths",
    ("GMIR/MaskFolds.lean", "maskFolds", "efc6ae8d619449145e1cede8"): "registered theorem certificate schemas for maskFolds at their declared widths",
    ("GMIR/MemoryAlias.lean", "joined", "25bda970f27850c199132cd5"): "join certificate byte facts at the requested span",
    ("GMIR/MemoryBulkSpec.lean", "defined", "e0019468948bfd27fa3582b5"): "definedness of every byte in the certificate memory span",
    ("GMIR/MemoryEffect.lean", "supported", "22f2b228caf2e037733139fd"): "supported address spaces of a memory operation",
    ("GMIR/MemoryEffect.lean", "load", "ba79a472b1225a1243a6c5d5"): "read bytes or permissions from the certificate memory state",
    ("GMIR/MemoryEffect.lean", "allows", "939639a3b036ef39a9bdc682"): "read bytes or permissions from the certificate memory state",
    ("GMIR/MemoryForms.lean", "sum", "10d88f6aa8719bd58ba6d7e8"): "address addition in the supplied memory certificate state",
    ("GMIR/MemoryForms.lean", "runFixed", "8cf708455835a3d3415a5a41"): "deterministic execution from the certificate world under runFixed_spec",
    ("GMIR/MemoryProgram.lean", "machine", "a6f2497212b9449d2f529489"): "package the supplied user rule or program with its transition relation",
    ("GMIR/MemoryProgram.lean", "run", "342158fda0cee38cfdb90f7d"): "one instruction on the certificate world and choice",
    ("GMIR/MemoryProgram.lean", "close", "90ed951a2cd0ebe4696f7ae1"): "execute the user terminator on the certificate world",
    ("GMIR/MemoryReading.lean", "EachMemoryRun", "3adf2f9572aaa9ff92a5393b"): "quantify over each run of the user memory program",
    ("GMIR/MemoryRefute.lean", "refutes", "9eea4b6f36343f0d1a2cae24"): "exact solver model or certificate witness checked against both original programs",
    ("GMIR/MemoryRefute.lean", "outcomes", "739e4372b3978b270ca8603d"): "all instruction outcomes from a certificate world via MemoryInst.run_mem",
    ("GMIR/MemoryRefute.lean", "allMemoryRuns", "1aae3c75104f13590410c0f5"): "all outcomes from a certificate world via MemoryRuns.mem_all",
    ("GMIR/MemoryRefute.lean", "allDoneB", "5a55e4d36228a87570ee37cc"): "all outcomes at the certificate bound via MemoryProgram.allDoneB_sound",
    ("GMIR/MemoryRefute.lean", "readsDefined", "a3bf2c7f7ca9fbeb35675692"): "check defined reads in certificate memory along recorded choices",
    ("GMIR/MemoryRefute.lean", "readsDefinedIn", "c13668b3c181fd717751b1fe"): "check defined reads in certificate memory along recorded choices",
    ("GMIR/MemoryRefute.lean", "memoryRun", "1cabfc0bbf907a3563a9868d"): "follow the certificate choices and world through the user program",
    ("GMIR/MemoryRefute.lean", "follow", "aace96e5535e384de07eb4f3"): "follow the certificate choices and world through the user program",
    ("GMIR/MemorySim.lean", "fold", "20e66b0f8fc26cc5f5be9bc5"): "constant folding from register facts of a certificate row",
    ("GMIR/MemoryVector.lean", "runAll", "621aa73546e57fdbd7af9284"): "deterministic lane execution from the certificate world under runs_det",
    ("GMIR/MemoryWeave.lean", "number", "bf2bcfd88229f7aa69983b9c"): "construct or compare bits of the supplied certificate weave",
    ("GMIR/MemoryWeave.lean", "known", "9c9c31c9f52051e11f0cfec5"): "construct or compare bits of the supplied certificate weave",
    ("GMIR/MemoryWeave.lean", "agree", "659a610eefd36f70f0365100"): "construct or compare bits of the supplied certificate weave",
    ("GMIR/MemoryWeave.lean", "make", "bf8c035de61cf7e98e5d04aa"): "construct or compare bits of the supplied certificate weave",
    ("GMIR/Mono.lean", "env", "703a8a0fc310c489574b340d"): "symbolic substitution in the user program environment",
    ("GMIR/Narrow.lean", "narrowFolds", "fa298856d9ae9b450400a999"): "registered theorem certificate schemas for narrowFolds at their declared widths",
    ("GMIR/Narrow.lean", "narrow", "9d5589c4e601489b1f75940c"): "registered theorem certificate schemas for narrow at their declared widths",
    ("GMIR/Overflow.lean", "polynomialProduct", "da93478a71fc6d684f995441"): "polynomial product on the user operands",
    ("GMIR/Parts.lean", "replaceLow", "06368926bced9782623cf65d"): "construct certificate outputs that preserve all higher parts of a user expression",
    ("GMIR/Program.lean", "exec", "89005bfbdb1402ac3b34d89c"): "instruction or block semantics in the supplied certificate state",
    ("GMIR/Program.lean", "transfer", "405e61215671fb5a9211c3b2"): "transfer the register state supplied by the certificate",
    ("GMIR/Program.lean", "exec", "7528f1425084943b60223c88"): "instruction or block semantics in the supplied certificate state",
    ("GMIR/Program.lean", "step", "69b6482287fc7bbafc619b5d"): "one transition from the user program and supplied configuration",
    ("GMIR/Program.lean", "machine", "26d08473ab026c7ea598d581"): "package the supplied user rule or program with its transition relation",
    ("GMIR/Program.lean", "machine", "f1e4a7898b91fa1da362dd4e"): "package the supplied user rule or program with its transition relation",
    ("GMIR/Program.lean", "json", "dcc26c024b367b46496fd789"): "serialize the supplied instruction or rule in the state monad",
    ("GMIR/Program.lean", "traps", "e941bb9e40d94e43d6d5fda9"): "trap predicate in the certificate environment",
    ("GMIR/Program.lean", "execInsts", "335e1e6e5e652e63d11954f5"): "execute a user block on supplied certificate registers",
    ("GMIR/Quote.lean", "observations", "2e6ea98d834b08f04eea53fc"): "outputs of the assignment supplied by a certificate or user",
    ("GMIR/Refute.lean", "cycles", "d947ffc9246c513ecff92d04"): "check the period and retained registers supplied by the certificate",
    ("GMIR/Refute.lean", "refutes", "82f00cadf543e7d2c41d1ece"): "exact solver model or certificate witness checked against both original programs",
    ("GMIR/Refute.lean", "sliceRun", "b0b8b101ec5d8b019d581cb1"): "follow the certificate slice and step bound",
    ("GMIR/Refute.lean", "fate", "5a2dc89c3979205c4c9c1775"): "validate the certificate ending at its entry registers and period",
    ("GMIR/Region.lean", "splitFP", "6ae07ab15d640daecb418b90"): "decompose the supplied floating operand in the identity monad",
    ("GMIR/Region.lean", "mulLow24", "ad116bee07c75b4f11476e13"): "low-bit operation on the supplied user operands",
    ("GMIR/Region.lean", "eval", "46efca7f64e62a0c6b0b9b96"): "expression semantics in the user or certificate environment",
    ("GMIR/Region.lean", "json", "a3a2984f91b3cd444b432d86"): "serialize the supplied instruction or rule in the state monad",
    ("GMIR/Region.lean", "Valid", "7c0fd22a762582c5e28f5c23"): "quantified refinement of the supplied rule over all sound environments",
    ("GMIR/Region.lean", "eval", "e8dadc9088c2c3f345950a36"): "evaluate expression pieces in the certificate environment",
    ("GMIR/Region.lean", "top", "c3322d9445bf078159049c20"): "inspect high or low bits of the supplied user operand",
    ("GMIR/Region.lean", "bottom", "0a2632ba2212b1a42430cb4d"): "inspect high or low bits of the supplied user operand",
    ("GMIR/Region.lean", "fits", "7f9fef73368162b10ab88c78"): "test exact representability from certificate known bits",
    ("GMIR/Region.lean", "orcWord", "b5945a54a7a23d653080363c"): "test each byte of the supplied user operand for nonzero bits",
    ("GMIR/ScalarFolds.lean", "", "122f5869cd2ef82fec3133dd"): "tactic on the supplied proof goal using scalarSplit",
    ("GMIR/Shifts.lean", "shifts", "590f208b717d86c27a68ea95"): "registered theorem certificate schemas for shifts at their declared widths",
    ("GMIR/Simulation.lean", "flip", "1a1446788a3ca191135dd4be"): "negate the branch bit from the supplied user program",
    ("GMIR/Trailing.lean", "trailingFolds", "d0da1790e82bdae7fe5eb4ff"): "registered theorem certificate schemas for trailingFolds at their declared widths",
    ("GMIR/Traps.lean", "runs", "2255d23427a7973adf1f1a94"): "build the trap guard of the supplied user expression",
    ("GMIR/Tuples.lean", "products", "481441dadcf41bb570b881c8"): "registered theorem certificate schemas for products at their declared widths",
    ("GMIR/Tuples.lean", "booleanRules", "7f79eacd1e7ae39d2c8e4a22"): "registered theorem certificate schemas for booleanRules at their declared widths",
    ("GMIR/Vector.lean", "upFrom", "328e2af14137826cb5b0147a"): "allocate result registers by lane of the user vector",
    ("GMIR/Vector.lean", "results", "fcc8bd9998d1610574c593a7"): "allocate result registers by lane of the user vector",
    ("GMIR/VectorCast.lean", "split", "175e4fa4b18f5e054a7ccde2"): "build lane operations from user vector shape and source registers",
    ("GMIR/VectorCast.lean", "join", "782786cdc865a6a69e23d075"): "build lane operations from user vector shape and source registers",
    ("GMIR/VectorLanes.lean", "eval", "95608f510d14eebb7f814e99"): "expression semantics in the user or certificate environment",
    ("GMIR/VectorLanes.lean", "reduce", "c58790a054c428d33a332cbc"): "reduce the user lanes with their declared operation",
    ("GMIR/VectorLanes.lean", "lower", "bd1343bd1b128ee7a3f7f4dd"): "substitute the user lane registers in the vector rule",
    ("GMIR/VectorPairs.lean", "lower", "1a2013d6f0af41955b1fad37"): "lower each lane of the supplied user vector pair",
    ("GMIR/WordFolds.lean", "", "d381834ecbfffb29ed2ab14e"): "tactic on the supplied proof goal using wordFacts",
    ("GMIR/WordSym.lean", "mkBin", "c24d202f0b5bb6e8456632d7"): "reduce literals from the supplied user expression",
    ("GMIR/WordSym.lean", "eval", "c1af8e9159ac8958c9f71a43"): "evaluate normalized expressions in the certificate environment",
    ("GMIR/Worker.lean", "Hardware", "01db843fd000ded59fd7f0fc"): "interface for user-supplied intrinsic requests",
    ("GMIR/Worker.lean", "evaluate", "c5dcf03f050d495ae0f80b81"): "decode one user input, solver model or certificate witness",
    ("GMIR/Worker.lean", "resultOf", "29ffdb2b155f04143aa87ddd"): "dispatch a user query, certificate row or solver witness",
    ("GMIR/Worker.lean", "request", "96e277a01d5d43f8ae01269f"): "dispatch user-supplied protocol operands or certificate rows",
    ("GMIR/Worker.lean", "parse", "0ec03f5aadae1be8b8336cf3"): "decode a user-supplied protocol frame",
    ("GMIR/X86.lean", "lane", "9fdad89bafeb2d964ec1dc80"): "single lane arithmetic on the supplied user operands",
    ("Main.lean", "main", "d85413e268d2a02cff75f1a0"): "dispatch user-supplied worker commands",
    ("docs/google-reuse/CountMaskB.lean", "run", "ebc5559bf082b83349429832"): "bounded transition relation on the supplied state in the example",
    ("docs/phase26/measure.py", "corpus.pair", "ba45b862c50d3af7625fa655"): "timing command dispatch and replay option",
    ("docs/phase26/measure.py", "main", "9c1a971758362c8051a4050c"): "timing command dispatch and replay option",
    ("docs/phase26/report.py", "main", "ce12d964e9e947d0f964840f"): "report command dispatch",
    ("docs/phase27/workloads.py", "main", "c501bd64fe9e383bfe25a47b"): "command line workload selection",
    ("integration/Batch.lean", "proveCandidate", "b8582da3c9468dfa5e8b884f"): "elaborate the proof obligation for the supplied rule",
    ("integration/Context.lean", "bind", "18d07850427a024fe41d2c8a"): "bind the supplied user definition in the expression environment",
    ("integration/EGraphFold.lean", "ExactFold", "a68edde6ea98efc0dcf57459"): "quantified fold condition on the supplied rule",
    ("integration/EGraphRoundTrip.lean", "width", "fffe7bca988afa9997efa3a7"): "Fin 3 indexes three type widths for round-trip certificates, see Guard.requests",
    ("integration/FactImplication.lean", "atLeast", "32e680b13e4b5fe1e1d277ff"): "construct bit constraints for the user guard and declared precision",
    ("integration/FactImplication.lean", "fits", "a05be67ed0ed4b62769d4634"): "construct bit constraints for the user guard and declared precision",
    ("integration/FactImplication.lean", "inverse", "22455e842c64bbdd841eff21"): "construct bit constraints for the user guard and declared precision",
    ("integration/FactImplication.lean", "formula", "eb989e27158189a521d35635"): "construct bit constraints for the user guard and declared precision",
    ("integration/borrow.py", "check_borrow", "8a22cc9ab91c85fc2017f65d"): "archive roots extracted from the supplied MIR alongside the borrow certificates",
    ("integration/borrow.py", "check_borrow", "8fb381c460abeec05fd497d7"): "SAT model of equal wrapped words and different flags or replay of its certificate",
    ("integration/borrow.py", "check_borrow", "011fb9d8ed0fd7ced85b0aeb"): "SAT model of equal wrapped words and different flags or replay of its certificate",
    ("integration/borrow.py", "check_vector_borrow", "6b875de72e3313a0eb82eb70"): "SAT model of equal wrapped words and different flags or replay of its certificate",
    ("integration/borrow.py", "check_vector_borrow", "77b63dc1592ceddaa1bebe64"): "SAT model of equal wrapped words and different flags or replay of its certificate",
    ("integration/cli.py", "dispatch", "7f7bbe5046fe9d9576aa40c7"): "user-supplied eval --inputs binding",
    ("integration/codegen.py", "compare", "9495844e1069e4ed13b7aa6a"): "paired compiler timings of pinned source fixtures, see Guard.requests",
    ("integration/codegen.py", "compare", "01319a8fdb0a3c5e08f75136"): "paired compiler timings of pinned source fixtures, see Guard.requests",
    ("integration/codegen.py", "run", "83bfe1825cf566f7f9c69686"): "paired compiler timings of pinned source fixtures, see Guard.requests",
    ("integration/codegen.py", "run", "6ad066947c777c5bcea9fdbc"): "paired compiler timings of pinned source fixtures, see Guard.requests",
    ("integration/coverage_report.py", "qualify", "14f8b9733d3ec5321d6e3eed"): "registry certificate row for the qualified DAG, no assignments",
    ("integration/coverage_report.py", "qualify", "96d10db547407094cdccdc56"): "registry certificate row for the qualified DAG, no assignments",
    ("integration/discover.py", "search", "c93806f04a437c7f588612e7"): "mask implication solver model or x=1 y=0 solving the wrong XOR projection, certificate replay",
    ("integration/discover.py", "search", "9ffe82832199176c3d497154"): "mask implication solver model or x=1 y=0 solving the wrong XOR projection, certificate replay",
    ("integration/discover.py", "check_joint_variants", "35623368daa010dd6b7b44ab"): "mask solver model with one set bit inside and outside the mask, certificate replay",
    ("integration/discover.py", "check_joint_variants", "4e72f3216a7120a0b116339d"): "mask solver model with one set bit inside and outside the mask, certificate replay",
    ("integration/egraph.py", "check_roundtrip", "2a875de263b44c0903ebb5fe"): "fixed signaling NaN conversion control, see Guard.requests",
    ("integration/egraph.py", "report", "2dff4b4be780b67b3dcb0268"): "fixed signaling NaN conversion control, see Guard.requests",
    ("integration/families/assertions.py", "assertion", "40ba0ef3d1ee4ea94cf7fb0a"): "instruction semantics on user input, solver model or certificate operands",
    ("integration/families/division.py", "operations.trap", "71f4a04cbd0acd01873f3bfd"): "instruction semantics on user input, solver model or certificate operands",
    ("integration/families/fixedpoint.py", "operation.traps", "6764f108138bc3ae3d7125ef"): "instruction semantics on user input, solver model or certificate operands",
    ("integration/families/floats.py", "call.run", "b82c5094e9574fd222079279"): "instruction semantics on user input, solver model or certificate operands",
    ("integration/families/floats.py", "wide_run", "b966eaaa6dd80ca31acd04c1"): "instruction semantics on user input, solver model or certificate operands",
    ("integration/family.py", "Operation.__post_init__", "4bef7eee790c188f93117a3f"): "register the evaluator that consumes a user input, solver model or certificate row",
    ("integration/family.py", "Operation.__post_init__", "705cfdc5d0d3ead570a79203"): "register the evaluator that consumes a user input, solver model or certificate row",
    ("integration/family.py", "Operation.__post_init__.scoped", "de788b1b5b10779beff32bf3"): "register the evaluator that consumes a user input, solver model or certificate row",
    ("integration/family.py", "check", "2de6d85afa468190c3446f29"): "register the evaluator that consumes a user input, solver model or certificate row",
    ("integration/gisel.py", "review", "2cf6089663c7b69c85e3569c"): "user-supplied --run pass pipeline",
    ("integration/gisel.py", "review", "004fb72b0fa522ba1197d3c8"): "user-supplied --run pass pipeline",
    ("integration/historical.py", "main", "f4b3ffb458759d8a1c040854"): "replay the archived certificate row against its regenerated constraint",
    ("integration/history.py", "attempt", "eb4ed00e8bffef4c903449b4"): "registry certificate rows and explicit XOR or mask model certificates, legacy jobs in Guard.requests",
    ("integration/history.py", "attempt", "885466c17e971f16e76872f4"): "registry certificate rows and explicit XOR or mask model certificates, legacy jobs in Guard.requests",
    ("integration/history.py", "run", "59bec6cee6f5ca99613e3ea5"): "registry certificate rows and explicit XOR or mask model certificates, legacy jobs in Guard.requests",
    ("integration/history_timing.py", "measure", "ef479e48db23e6677fafabba"): "registry certificate rows and explicit XOR or mask model certificates, legacy jobs in Guard.requests",
    ("integration/history_timing.py", "measure", "c9a0268f1f3ce172be1a2469"): "registry certificate rows and explicit XOR or mask model certificates, legacy jobs in Guard.requests",
    ("integration/history_timing.py", "main", "7007cd920b08e99a51d7a7e1"): "registry certificate rows and explicit XOR or mask model certificates, legacy jobs in Guard.requests",
    ("integration/history_timing.py", "main", "42f5e46b5e1bb3fee4f6f401"): "registry certificate rows and explicit XOR or mask model certificates, legacy jobs in Guard.requests",
    ("integration/history_timing.py", "measure", "2b4720ff8a3ca9821b320c33"): "elapsed times of registry and witness certificate replay",
    ("integration/history_timing.py", "measure", "24160d40d40a9176a43e8bed"): "elapsed times of registry and witness certificate replay",
    ("integration/history_timing.py", "validate", "c1d61be4c8c8dbeb49a39ab7"): "elapsed times of registry and witness certificate replay",
    ("integration/history_timing.py", "validate", "be6dc23aabd474aa5f53d2c5"): "elapsed times of registry and witness certificate replay",
    ("integration/history_timing.py", "validate", "e25325665308815aa7858f72"): "elapsed times of registry and witness certificate replay",
    ("integration/lanes.py", "verify", "2c11e21102a4fae256f757ea"): "scalar certificate row for the projected lane DAG",
    ("integration/lanes.py", "verify", "47e353746f653ab43d9b317c"): "scalar certificate row for the projected lane DAG",
    ("integration/mibench.py", "summarize", "ea85e0509a367344a0c84060"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "summarize", "783b68dbb2bbc534df1675d9"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "summarize", "15cc9f2686c3f4044c36c357"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "summarize", "1f3527f4367afd9b01111167"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "timing", "f6031e534abb89fd6e4df580"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "53652ec2f3d2c21993fe622d"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "ffe08f6e427b1858ef09ebb6"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "6bbb0fd41e64505293714205"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "48b0b8d65a43785455ec353c"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "74a5e04bfae950ed0aec6d8d"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "ccfec8f3fb43afc16971a324"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "11a1fb7b42d84c4d07066a7e"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mibench.py", "run", "3b944c8430ccf4a38e97665a"): "compiler timing and output metrics on pinned MiBench files, see Guard.requests",
    ("integration/mir.py", "evaluate", "8aa943d67f8faa42b5000b2b"): "encode the bound user input, solver model or certificate row including its vector lanes",
    ("integration/mir.py", "evaluate_inputs", "f990ec7f5c19bc18f76008e4"): "encode the bound user input, solver model or certificate row including its vector lanes",
    ("integration/mir.py", "evaluate_inputs.lanes", "9c05d2c9da5898aee809304a"): "encode the bound user input, solver model or certificate row including its vector lanes",
    ("integration/paired.py", "lean", "419453577b197a34b5d5f904"): "paired registry certificate rows with no assignments",
    ("integration/paired.py", "lean", "9eed7f40700c41aebaad5a6a"): "paired registry certificate rows with no assignments",
    ("integration/paired.py", "run", "6ca5df66fb213e442fc3c78e"): "record paired timings for registry certificate rows",
    ("integration/parallel.py", "main", "d108b881d442b7fed54e21a8"): "record timings and proof digests for archived certificate windows",
    ("integration/parallel.py", "main", "eaa069407508d220783f4e21"): "record timings and proof digests for archived certificate windows",
    ("integration/parallel.py", "main", "21aa8fdc4a4f1292c92b0230"): "record timings and proof digests for archived certificate windows",
    ("integration/proof.py", "model_witness", "38ae814c23e1466f21260f79"): "refute_dag solver model or unique empty assignment of a closed user rule",
    ("integration/proof.py", "decode_certificate.restore", "3dd9bf276b609094c0815141"): "digest-bound certificate witness row restored by the decoder",
    ("integration/region_bulk_search.py", "between", "6b10bce5239de742c2e5e95d"): "inspect trap metadata of the user instruction between memory operations",
    ("integration/region_choice.py", "evaluate", "3ea377c335b7706c7397ac04"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "evaluate", "b151b8c34feebde4b45435c1"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "run_one", "7189b65f6983a9c4f1df8ca3"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "run_one", "d9bafabd1765fb6377ce5945"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "jump", "c0a1289bd8674981f12cd6ed"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "execute", "64d2f718e89a3e7e606dc6ce"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "execute", "6faeb32ea20be27a9810b22a"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "behaviors.successors", "0a61ffbc6cdebbec1e246573"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "behaviors.successors", "02cbe7832620d29062e03b30"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "paths", "6c76d279995860f5c8308e1f"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_choice.py", "paths", "0029d6b7ad5c8d0ce6e119db"): "one solver model or certificate entry and its explicit choices, including per-path state transitions",
    ("integration/region_cycle.py", "refute_integer", "4e8363ef805c4878071f9669"): "integer cycle solver model from refute_choices checked against the original graphs",
    ("integration/region_float.py", "ExtremeIn.__call__", "897a7ad0b28631de9021c601"): "floating operation on bound user input, solver model or certificate operands",
    ("integration/region_graph.py", "Builder.operation", "b3e457a258df85e3158c051f"): "inspect trap metadata on the user-supplied instruction",
    ("integration/region_load_search.py", "chunk", "0e156dc0dc16999459c8af93"): "inspect trap metadata on the user-supplied instruction",
    ("integration/region_memory_search.py", "World.witness", "352aedf534a67941ffb90955"): "memory solver model with register rows and address cells checked on the original graphs",
    ("integration/region_memory_search.py", "refute_memory", "22128e85e8101f2fa130c5a2"): "memory solver model with register rows and address cells checked on the original graphs",
    ("integration/region_memory_search.py", "Planner.document.chain_of", "0a790ecc8ca40070f7727561"): "carry a memory certificate step and its relation indices",
    ("integration/region_memory_search.py", "Planner.document", "cc78ff65f25013fc88b7d88e"): "carry a memory certificate step and its relation indices",
    ("integration/region_partial.py", "follow", "5f6f97bb1f323bf270ec4429"): "follow the supplied solver model or certificate row to check lane poison and definedness",
    ("integration/region_partial.py", "follow", "6faeb32ea20be27a9810b22a"): "follow the supplied solver model or certificate row to check lane poison and definedness",
    ("integration/region_partial.py", "require_whole_lanes", "d9ebe6cdcb7775fbc523c40d"): "follow the supplied solver model or certificate row to check lane poison and definedness",
    ("integration/region_partial.py", "require_decided", "e3df023af9ee71f0e3a965fa"): "follow the supplied solver model or certificate row to check lane poison and definedness",
    ("integration/region_program.py", "can_trap", "462cc5a36f3603a0dc91075c"): "read trap metadata from the parsed user program",
    ("integration/region_program.py", "Program.instructions", "aebf151c0035e401d9f5d30f"): "read trap metadata from the parsed user program",
    ("integration/region_replay.py", "Adapter.recorded_refutation", "f511962e06325bda8867020e"): "recorded refutation inputs or proof jobs from the replay certificate",
    ("integration/region_replay.py", "Adapter.refutation_check", "213d2750032732f97837e88c"): "recorded refutation inputs or proof jobs from the replay certificate",
    ("integration/region_replay.py", "Adapter.refutation_check", "4ee5163f41d0c4dcf2e2a5c0"): "recorded refutation inputs or proof jobs from the replay certificate",
    ("integration/region_replay.py", "replay_directory", "3bbbac27311acba46053437f"): "recorded refutation inputs or proof jobs from the replay certificate",
    ("integration/region_semantics.py", "function", "1fc10de787d32e2dda7ec9c1"): "compile instruction semantics for the bound user input, solver model or certificate row",
    ("integration/region_semantics.py", "compile_operation", "d71c17ce8c0f88cf273947d9"): "compile instruction semantics for the bound user input, solver model or certificate row",
    ("integration/region_semantics.py", "compile_operation", "075452bc1b4b307b37b8c433"): "compile instruction semantics for the bound user input, solver model or certificate row",
    ("integration/region_semantics.py", "compile_operation", "d2d5c77c0b5b39a1f6c0bcd5"): "compile instruction semantics for the bound user input, solver model or certificate row",
    ("integration/region_semantics.py", "compile_operation", "1fc10de787d32e2dda7ec9c1"): "compile instruction semantics for the bound user input, solver model or certificate row",
    ("integration/region_semantics.py", "traps", "ab95a5e67b2b37c85d69196b"): "trap semantics for a bound user input, solver model or certificate row",
    ("integration/region_semantics.py", "Semantics", "54909032ee67feb6bab27a65"): "trap semantics for a bound user input, solver model or certificate row",
    ("integration/region_weave_search.py", "choose", "66a86bac6c278cdc361f8b05"): "trap predicate for a user-supplied instruction signature",
    ("integration/region_weave_search.py", "steps", "a753535eb3b01a501d22e20b"): "trap predicate for a user-supplied instruction signature",
    ("integration/regions.py", "Case.refute", "cca106e532217f44c1af93b3"): "check one returned solver model on the two original programs under evaluate_for",
    ("integration/regions.py", "Case.refute", "65218abda31ab8881ff9cba0"): "check one returned solver model on the two original programs under evaluate_for",
    ("integration/regions.py", "Case.refute", "1cec4281e07c5a5a8234efdc"): "check one returned solver model on the two original programs under evaluate_for",
    ("integration/replay.py", "run", "1ac736cb268c2c6de6853641"): "catalog certificate rows including the three solved XOR and mask witnesses",
    ("integration/replay.py", "run", "c907aba59542763bab5c8b5b"): "catalog certificate rows including the three solved XOR and mask witnesses",
    ("integration/results.py", "measurements", "d0fb4c490968c19531cc51cb"): "validate compiler timings in the supplied measurement report",
    ("integration/results.py", "measurements", "a777878794e70c9bfa4015cc"): "validate compiler timings in the supplied measurement report",
    ("integration/roundtrips.py", "collect", "e1c6a4a01afc7117029d85c5"): "fixed negative zero and inexact integer conversion controls, legacy jobs in Guard.requests",
    ("integration/roundtrips.py", "collect", "4e72f3216a7120a0b116339d"): "fixed negative zero and inexact integer conversion controls, legacy jobs in Guard.requests",
    ("integration/symbolic_memory.py", "query", "7cf4e6d111b2ad22946cbaa7"): "bind the solved register assignment to the memory witness for the Lean check",
    ("integration/symbolic_memory.py", "Entry.witness", "ca287f05f0cd55d0817aabd5"): "memory solver model with the solved byte and register rows",
    ("integration/symbolic_program.py", "query", "42d72239397859904943909e"): "program solver model checked on the original path",
    ("integration/synthesis.py", "report", "a18dc527cbc4b62d895a474b"): "registry certificate rows without concrete assignments",
    ("integration/traps.py", "", "ad5f2289b95a04decab66471"): "division opcode metadata for user program trap checks, no operand evaluation",
    ("integration/vectors.py", "feedback", "4dfe9674941bc226c60fe402"): "user-supplied lane feedback witness for the DAG, legacy jobs in Guard.requests",
    ("integration/vectors.py", "feedback", "011fb9d8ed0fd7ced85b0aeb"): "user-supplied lane feedback witness for the DAG, legacy jobs in Guard.requests",
    ("integration/worker.py", "issue", "ce6dca61867882f71a1173d7"): "worker certificate row or submitted solver witness checked on the bound DAG",
    ("integration/worker.py", "replay", "0a838a92eb7341f530c77603"): "worker certificate row or submitted solver witness checked on the bound DAG",
    ("integration/worker.py", "replay", "6303e7eae6963b73e155ee82"): "worker certificate row or submitted solver witness checked on the bound DAG",
    ("region-core/lean/RegionCore/Behavior.lean", "Returns", "01082571cd68db6e2d5dbc37"): "return behavior of the supplied machine as a proposition",
    ("region-core/lean/RegionCore/Behavior.lean", "Undefined", "d668bad39947200fd832d508"): "undefined behavior of the supplied machine as a proposition",
    ("region-core/lean/RegionCore/Behavior.lean", "Path", "9a218f9e56c0c084da4792f4"): "quantified path relation for the submitted machine",
    ("region-core/lean/RegionCore/Behavior.lean", "BehaviorRefines", "d5b820cb3f9b1a6b0477bad6"): "quantified behavior refinement for the submitted machines",
    ("region-core/lean/RegionCore/Behavior.lean", "nondet", "194d3b31f9fd1f6117964097"): "embed the supplied machine using its transition relation",
    ("region-core/lean/RegionCore/Relation.lean", "eval", "9b929fdd04bf09a65f720375"): "interpret certificate relations with supplied old and new readers",
    ("region-core/lean/RegionCore/Relation.lean", "holds", "5468b09518e6a2ca6cc6645f"): "interpret certificate relations with supplied old and new readers",
    ("region-core/lean/RegionCore/Relation.lean", "test", "f1812d75f2e0362c3cf9d3da"): "interpret certificate relations with supplied old and new readers",
    ("region-core/lean/RegionCore/Simulation.lean", "run", "ebc5559bf082b83349429832"): "bounded transition relation on the supplied certificate state",
    ("region-core/python/region_core/check.py", "check", "a83c954a989dfc33b922b42e"): "adapter replays certificate rows for the recorded region jobs",
    ("region-core/python/region_core/discovery/modular.py", "add", "9dbbff22a7f68274272a7f9c"): "affine coefficients of the user program modulo 2^32",
    ("region-core/python/region_core/exec/__init__.py", "trap_test", "07d7f9fe6e1e1511745ff0fd"): "execute the supplied entry and memory from a user input, solver model or certificate row",
    ("region-core/python/region_core/exec/__init__.py", "run", "8f9bbcce1f4b28fbadbc6846"): "execute the supplied entry and memory from a user input, solver model or certificate row",
    ("region-core/python/region_core/exec/__init__.py", "run", "a08821fbbc0d14fa7567a920"): "execute the supplied entry and memory from a user input, solver model or certificate row",
    ("region-core/python/region_core/exec/__init__.py", "run", "85baa7954f2b105dffedba96"): "execute the supplied entry and memory from a user input, solver model or certificate row",
    ("region-core/scripts/bench_chunks.py", "main", "ea0dd1df23a9987fe27009a3"): "time strict evidence replay",
    ("region-core/scripts/transport_probe.py", "main", "a2489b4aa8f52686969e115a"): "Lean module build timing",
    ("region-core/tests/support.py", "execute", "c88a45c364bac4a531e34b84"): "one explicit graph fixture",
    ("region-core/tests/support.py", "observe", "925a8c26d2eaccbe5ec0b4e7"): "one explicit graph fixture",
    ("region-core/tests/test_hardening.py", "SharedDestinations.test_same_block", "7fa53730976e4c6a32b92543"): "explicit partial register regression",
    ("region-core/tests/test_phases.py", "PhaseSteps.test_two_to_one", "29a15507370f2b8fe23543ca"): "explicit phase transition regression",
    ("region-core/tests/test_relfind.py", "Symbolic.test_memory_difference_needs_an_observed_address", "83ebc938d0fd53df1a35c2a7"): "replay of the recorded certificate",
    ("region-core/tests/test_relfind.py", "Symbolic.test_memory_difference_needs_an_observed_address", "118ba0a7b9458ba00139004f"): "replay of the recorded certificate",
    ("region-core/tests/test_relfind.py", "RD02.test_wrong_accumulator_refuted", "556bc834e859a04c5c0479cb"): "replay of the recorded certificate",
    ("region-core/tests/test_relfind.py", "RD02.test_wrong_accumulator_refuted", "8c0899ea948581f9ea826b81"): "replay of the recorded certificate",
    ("region-core/tests/test_relfind.py", "RD08.test_replay_saved_solution_and_strict_failures", "e4d6a353451a140f20d006a5"): "replay of the recorded certificate",
    ("region-core/tests/test_relfind.py", "RD08.test_replay_saved_solution_and_strict_failures", "b8af7ab456f9acef5c6fdbf6"): "replay of the recorded certificate",
    ("region-core/tests/test_relfind.py", "RD08.test_replay_saved_solution_and_strict_failures", "1957c4905a02ce019f766854"): "replay of the recorded certificate",
    ("tests/Reflection.lean", "steps", "e2e0fd2a1c4ae7137aa198ea"): "reflection proof steps",
    ("tests/RegionBehavior.lean", "", "98e5fc7ccf792f5984d365a2"): "print the behavior theorem indices",
    ("tests/RegionBehavior.lean", "Lat", "23d685a61522f09301f6f97d"): "nondeterministic behavior set fixture for poison refinement",
    ("tests/RegionBehavior.lean", "menu", "c1f130daeb242684e1a06d8a"): "nondeterministic behavior set fixture for poison refinement",
    ("tests/RegionBulk.lean", "after", "c0de3d78b58c0778a68ec03d"): "typed RegionBulk fixture for after",
    ("tests/RegionConvert.lean", "library", "d2255d0c144a489394f8b36c"): "conversion proof inventory",
    ("tests/RegionFastMath.lean", "zeros", "1331b10436b4df814d8220da"): "opposite signs of zero in the fast math fixture",
    ("tests/RegionFastMath.lean", "numbers", "811b99ba81e40a6d23628392"): "one and two in the fast math arithmetic fixture",
    ("tests/RegionFloat.lean", "shared", "f1bab28268420115426f8b87"): "duplicate output register in the shared conversion fixture",
    ("tests/RegionFloatMatrix.lean", "h2", "2ba123380319aa5809dae739"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "w3", "15281a83c20402a55668bb01"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "h4", "3fcb27f521290e404209a759"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "s2", "de7a68c7a62ebaff27b70288"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "s4", "b957b7d31f934390201f408f"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "h2'", "114f583576b8af16803be435"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "w3'", "06852183865c976c29f0fa6a"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "h4'", "c6656aee550a8683403f8986"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "s2'", "ae44ec3dd90d54034403056c"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "s4'", "2ddf5bff0950a330cf8374fc"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "cases", "8df18eaf8ff654869354e165"): "register identifiers in typed vector programs",
    ("tests/RegionFloatMatrix.lean", "up", "17e65cceec92bc0d4238531f"): "lane and register identifiers of the floating instruction fixture",
    ("tests/RegionFloatMatrix.lean", "ops", "ba19ce676276c4249daad64e"): "lane and register identifiers of the floating instruction fixture",
    ("tests/RegionFloatMatrix.lean", "casts", "faf30e820c38358eb895a3e2"): "lane and register identifiers of the floating instruction fixture",
    ("tests/RegionFloatMatrix.lean", "byLanes", "643abdcebf29b1fd3f11c513"): "lane and register identifiers of the floating instruction fixture",
    ("tests/RegionFloatVector.lean", "splatTurned", "b32d8fb071c70214cc2e3a8a"): "register copies of the floating vector fixture",
    ("tests/RegionForms.lean", "indexed", "8e39913765095c10f40328dd"): "typed RegionForms fixture for indexed",
    ("tests/RegionForms.lean", "lanes", "d641f1761377a56e976190ed"): "typed RegionForms fixture for lanes",
    ("tests/RegionForms.lean", "low", "898afdc223c3fa103bcdd14c"): "low byte source with zero high bits in the load fact fixture",
    ("tests/RegionFused.lean", "witness", "f6c6b22773da31372158ac4c"): "single fused rounding witness",
    ("tests/RegionFused.lean", "signaling", "abb9f79cc041174c7cff1d27"): "signaling NaN and unit operand fixture",
    ("tests/RegionFused.lean", "zeros", "1331b10436b4df814d8220da"): "opposite signs of zero in the fused fixture",
    ("tests/RegionMutableSlots.lean", "Hdr", "1fdff33afae5bea0cbb7b0d3"): "typed RegionMutableSlots fixture for Hdr",
    ("tests/RegionReading.lean", "ins", "793fb806c5bfb5ca4940287b"): "two input register bindings in the reading fixture",
    ("tests/RegionResize.lean", "word", "ae99bede72a218fe7d94f3a8"): "typed RegionResize fixture for word",
    ("tests/RegionResize.lean", "vector", "da89f1228fa371bb93273cbf"): "store lane register bindings of the resize fixture",
    ("tests/RegionStores.lean", "after", "8870eb0e3cde3cc6e4f792c9"): "typed RegionStores fixture for after",
    ("tests/RegionStores.lean", "first", "f69e0ee6a96d3bb2c551ff6f"): "read the first n bytes of the store result",
    ("tests/RegionTotal.lean", "H", "100143df64d23266dbb5c2a7"): "typed RegionTotal fixture for H",
    ("tests/RegionTotal.lean", "c1", "5873f8f8b3b7ba00d8b04d69"): "initial register bindings for the totality fixture",
    ("tests/RegionTotal.lean", "c1n", "e9e1ab2a8b9c5a3fdca9e1c8"): "initial register bindings for the totality fixture",
    ("tests/RegionTotal.lean", "enter", "3ee7b0026614879dfc43eff5"): "initial register bindings for the totality fixture",
    ("tests/Trust.lean", "", "88caa6b392b1192211a5a52d"): "explicit alignment fold result regression",
    ("tests/Trust.lean", "", "8b2a084a429eff6e58ad58e1"): "explicit alignment fold result regression",
    ("tests/WordSym.lean", "pair", "92e7c7b6d598c0be6719ca10"): "typed WordSym fixture for pair",
    ("tests/batch_a.py", "counterexample", "e34eead74487b8f93e88fa2d"): "control flow regression oracle",
    ("tests/bench_wordsym.py", "profile", "8840a8546d9bc940091fa0e1"): "symbolic word query timing",
    ("tests/explicit_semantics.py", "Semantics.function", "5cca34cbd0e88b38cdb10a94"): "one bound test assignment per semantic operation",
    ("tests/explicit_semantics.py", "Semantics.traps", "051de3f50cdeec786ec1b932"): "one bound test assignment per semantic operation",
    ("tests/explicit_semantics.py", "behaviors", "00fd73fbd912d55f5dafaf66"): "one bound test assignment per semantic operation",
    ("tests/explicit_semantics.py", "paths", "0bd2b56cc174bb770f10ef7e"): "one bound test assignment per semantic operation",
    ("tests/explicit_semantics.py", "execute", "38da55ab7f9023611fed24bb"): "one bound test assignment per semantic operation",
    ("tests/fastmath_model.py", "Function.results.twice", "2346356bc50847b733281135"): "possible results of the specified rounding relation",
    ("tests/fastmath_model.py", "Function.results.twice", "45a3e37f25a9fdbfbcac22e4"): "possible results of the specified rounding relation",
    ("tests/float_pairs.py", "Model.test_the_expected_results", "5e83bdfe1c633044158ecc71"): "compare the two specified sets of observations",
    ("tests/float_text_model.py", "Run.run", "368031216a2b4faea4330edf"): "textual FP semantics on a supplied entry",
    ("tests/float_text_model.py", "Run.run", "02e4d3a423ef922dc45141ac"): "textual FP semantics on a supplied entry",
    ("tests/float_text_model.py", "Run.run", "27a93e36db4ce411981d563d"): "textual FP semantics on a supplied entry",
    ("tests/float_text_model.py", "outcomes", "6d622e2f4b44690bd42b202a"): "textual FP semantics on a supplied entry",
    ("tests/form_evidence.py", "main", "3099b68864d1d4de17a01f50"): "evidence command option",
    ("tests/form_probes.py", "accepted", "810a0a372334c0453969b95b"): "worker shape diagnostics",
    ("tests/generic_cases.py", "report", "320564dd97ef60cc1a5b8e9d"): "named opcode operands and poison expectations in the scalar regression",
    ("tests/generic_cases.py", "operation", "274abf3c533005654a8a3c8f"): "named opcode operands and poison expectations in the scalar regression",
    ("tests/gmir/corpus_functions.py", "summarize", "088ed57ac199517f0a85c8b7"): "aggregate function report records",
    ("tests/memory_cases.py", "word_witness", "f4701db6dbd4682db3399179"): "byte permissions for the word witness",
    ("tests/no_fuzzing.py", "runtime", "2ba05cd190fc45c2e80a7c25"): "runtime audit of user eval on examples/xor.mir with examples/inputs.json",
    ("tests/production_requests.py", "main", "ce12d964e9e947d0f964840f"): "test runner dispatch",
    ("tests/run_groups.py", "Runner.run", "3869b6c1af4d2ad93f11ad3a"): "test group dispatch",
    ("tests/test_amdgcn.py", "Intrinsics.test_dag_signatures", "f4c0e07639a2a7107f5280fe"): "intrinsic signature rejection for the wrong result width",
    ("tests/test_amdgcn.py", "Intrinsics.test_dag_signatures", "1f5ca4019d238a1947898cde"): "intrinsic signature rejection for the wrong result width",
    ("tests/test_amdgcn.py", "Intrinsics.test_dag_signatures", "05e3bea16cf849b644e74823"): "intrinsic signature rejection for the wrong result width",
    ("tests/test_amdgcn.py", "Intrinsics.test_eval", "1a125b5eb2e004c74aec9707"): "intrinsic outputs for the fixed DAG cases",
    ("tests/test_amdgcn.py", "Intrinsics.test_high_word", "986b229b3e8b193d14358cdb"): "assert signed and unsigned high words",
    ("tests/test_amdgcn.py", "Intrinsics.test_gate", "90c52e55b342427790588045"): "reject unsupported profiles",
    ("tests/test_analysis.py", "Analysis.evaluate", "c0b366aa32583b985439ee23"): "explicit input file from the analysis test fixture",
    ("tests/test_analysis.py", "Analysis.test_memory", "ca26d92c360b4aa7ccda5626"): "kernel-certified byte domain for the parsed guard",
    ("tests/test_analysis.py", "Analysis.test_value_facts", "9f890d17cc9d9aa119bb5f76"): "parsed precondition and CLI guard regression",
    ("tests/test_analysis.py", "Analysis.test_vectors", "d5c512f69439335d5fd0f0cd"): "kernel-certified byte domain for the parsed guard",
    ("tests/test_analysis.py", "Analysis.test_fp_classes", "33e4bc75742369978a0e570c"): "parsed precondition and CLI guard regression",
    ("tests/test_analysis.py", "Analysis.test_fp_classes", "b1042487f81414cc70e2850b"): "parsed precondition and CLI guard regression",
    ("tests/test_analysis.py", "Analysis.test_fp_classes", "f6cbed8595db98924f1ff87c"): "parsed precondition and CLI guard regression",
    ("tests/test_analysis.py", "Analysis.test_fp_classes", "c0ee65a66534457b5003f221"): "parsed precondition and CLI guard regression",
    ("tests/test_analysis.py", "Analysis.test_local_poison", "b38897bfea0bbd8390aac33c"): "parsed precondition and CLI guard regression",
    ("tests/test_analysis.py", "Analysis.test_local_poison", "69deb9495b44b4bce2c78937"): "parsed precondition and CLI guard regression",
    ("tests/test_arith_sites.py", "Execution.test_cases", "9e46c0b80d1946cca8d30f9a"): "one declared arithmetic witness per instruction pair",
    ("tests/test_bits.py", "Semantics.test_the_executor_agrees_with_the_bit_strings", "8a36968227c3c4aae259a016"): "typed bit operation semantics",
    ("tests/test_bits.py", "Semantics.test_one_poison_operand_poisons_each_result", "b4e920a507a18cfb743a860b"): "typed bit operation semantics",
    ("tests/test_cli.py", "Commands.test_split_insert", "f1dff9233198d1c09506e47e"): "explicit --inputs for the wrapped split index",
    ("tests/test_cli.py", "Commands.test_dynamic_element_poison", "dfb86d9da172cc8d97026d2e"): "asserted lane results for fixed boundary indices and poison",
    ("tests/test_cli.py", "Commands.test_scalar_profile", "5925917cb9ad5b19b52c61b9"): "explicit --inputs fixture for scalar profile",
    ("tests/test_cli.py", "Commands.test_narrow_division", "74c3848fae256811df722564"): "explicit --inputs fixture for narrow division",
    ("tests/test_cli.py", "Commands.test_narrow_division", "c68da5ae1a65696c41288088"): "explicit --inputs fixture for narrow division",
    ("tests/test_cli.py", "Commands.test_poison_flags", "536393ea7acf47f6a459fecb"): "each opcode has one valid and one flag-violating operand with asserted poison and unflagged results",
    ("tests/test_cli.py", "Commands.test_known_eval", "0b0952021186dad854c82638"): "explicit --inputs fixture for known eval",
    ("tests/test_cli.py", "Commands.test_known_eval", "bd149bb8febc9cf71e52e7cb"): "explicit --inputs fixture for known eval",
    ("tests/test_cli.py", "Commands.test_known_eval", "da17d0fee229b599d2a0c934"): "explicit --inputs fixture for known eval",
    ("tests/test_cli.py", "Commands.test_eval", "1150ec24534686fe4bc91fd5"): "explicit --inputs fixture for eval",
    ("tests/test_cli.py", "Commands.test_eval", "09a8a7fc839f04c0e2f1808d"): "explicit --inputs fixture for eval",
    ("tests/test_cli.py", "Commands.test_eval", "cf7623021eeefc8bf403b731"): "explicit --inputs fixture for eval",
    ("tests/test_cli.py", "Commands.test_vector", "9f14a89cf2a41b0f5c93ec46"): "explicit --inputs fixture for vector",
    ("tests/test_cli.py", "Commands.test_vector", "0e464a836c1e70d619703ff4"): "explicit --inputs fixture for vector",
    ("tests/test_cli.py", "Commands.test_scalable", "be8cd65a4da6cfa8d1745ab0"): "explicit --inputs fixture for scalable",
    ("tests/test_cli.py", "Commands.test_scalable_witness", "2e082ded2754387727065343"): "explicit --inputs fixture for scalable witness",
    ("tests/test_cli.py", "Commands.test_scalable_shapes", "806e0929c1e346468d5d4ba2"): "explicit --inputs fixture for scalable shapes",
    ("tests/test_cli.py", "Commands.test_scalable_guard", "13a7056d468345b324442c8a"): "explicit --inputs fixture for scalable guard",
    ("tests/test_cli.py", "Commands.test_scalable_guard", "da1de92570e047d490426fd2"): "explicit --inputs fixture for scalable guard",
    ("tests/test_cli.py", "Commands.test_vector_routing", "a828e4f4da443edd3a0fc82d"): "explicit --inputs fixture for vector routing",
    ("tests/test_cli.py", "Commands.test_pointer_flags", "8bbe82308fc8fa8c7bf6091f"): "each pointer flag, base and offset has an expected poison bit and modular sum with specified bounds",
    ("tests/test_cli.py", "Commands.test_pointer_lanes", "70c977a07858c905f40565a7"): "explicit --inputs fixture for pointer lanes",
    ("tests/test_cli.py", "Commands.test_pointer_lanes", "360fc0cdd4ca92c00e5bc46e"): "explicit --inputs fixture for pointer lanes",
    ("tests/test_cli.py", "Commands.test_pointer_types", "c80a7a1aa18d567196fd8be0"): "explicit --inputs fixture for pointer types",
    ("tests/test_cli.py", "Commands.test_vector_results", "42073a0aae60d6336e74cc29"): "explicit --inputs fixture for vector results",
    ("tests/test_cli.py", "Commands.test_vector_index", "42c106dc4e519386dc5d6e4f"): "explicit --inputs for fixed lane, past-end and poison index assertions",
    ("tests/test_cli.py", "Commands.test_vector_guard", "e5fca124f9b6a016826a08ba"): "explicit --inputs fixture for vector guard",
    ("tests/test_cli.py", "Commands.test_sign_bits", "b51b233bb94e9fa3ead40314"): "explicit --inputs fixture for sign bits",
    ("tests/test_cli.py", "Commands.test_signaling_nan", "f022d702dd446afc8b147dbf"): "explicit --inputs fixture for signaling nan",
    ("tests/test_cli.py", "Commands.test_fp_profile", "bb7b5514ac5c59cd052ef73d"): "explicit --inputs fixture for fp profile",
    ("tests/test_cli.py", "Commands.test_target_bits", "cee7be529e1b198eaca24aad"): "explicit --inputs fixture for target bits",
    ("tests/test_cli.py", "Commands.test_wordsym_poison", "d2447ed86b7e409a012a0f16"): "explicit --inputs fixture for wordsym poison",
    ("tests/test_cli.py", "Commands.test_wordsym_refine", "5064696c9b38c0c2621364a0"): "explicit --inputs fixture for wordsym refine",
    ("tests/test_cli.py", "Commands.test_wordsym_guard_witnesses", "90de45bd8b6806d5a96c62f8"): "explicit --inputs fixture for wordsym guard witnesses",
    ("tests/test_cli.py", "Commands.test_wordsym_guard_witnesses", "3b3efc5b653f9ee553baa63c"): "explicit --inputs fixture for wordsym guard witnesses",
    ("tests/test_cli.py", "Commands.test_wordsym_guard_witnesses", "355fe00df96d1e9438be619b"): "explicit --inputs fixture for wordsym guard witnesses",
    ("tests/test_cli.py", "Commands.test_wordsym_diagnostics", "9e221e58d7f683c20da077e1"): "CLI and worker protocol comparison",
    ("tests/test_cli.py", "Commands.test_refutation", "f591df5569f954584056427a"): "explicit --inputs fixture for refutation",
    ("tests/test_compare.py", "Comparison.test_timing_identity", "ac0e5b8c0c91bfb13c0d82ac"): "timing identity regression",
    ("tests/test_cut.py", "Evaluation.test_unbound", "738397cd36b3c35a3e1cd3d8"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_unbound", "9054cafec6f24d9134065a0c"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_unbound", "700ca763431ad10ae0108f74"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_unbound", "befb57b9e96b078ea88d04f6"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_unbound", "bb3006506df1c8d0559e11a2"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_unbound", "d6f5534f1e343ccd576580f6"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_unbound", "3541d906093e4803118d1929"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_unbound", "1376fc1b1ff9772f8987372a"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_model_scope", "f1f68c2e8faac9013804decc"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_model_scope.inspect", "7401fe09aac765534e7a2d44"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_model_scope.inspect", "684ca42f1a0989bc70e66a01"): "execution boundary negative control",
    ("tests/test_cut.py", "Evaluation.test_model_scope.inspect", "3b1a792d9590e9ceba7cc2ed"): "execution boundary negative control",
    ("tests/test_deferred_27.py", "Graphs.refused", "5ff8d524c163a2cee3a7135e"): "deferred result validation",
    ("tests/test_discovery.py", "Search.test_joint_mask_replay", "d7f38e45e67739005c7d5028"): "derived joint mask witness replay",
    ("tests/test_divisions.py", "Statement.test_the_form", "9dbf5276f41b45e31ab62e8a"): "fixed regression for the form",
    ("tests/test_divisions.py", "Production.test_the_verdicts_agree_with_langref", "fa7d95c3572d8378f98a6c59"): "division trap and witness regression",
    ("tests/test_divisions.py", "Production.test_the_counterexamples_are_at_the_limit", "781d95ef3d531ad13384b010"): "division trap and witness regression",
    ("tests/test_divisions.py", "Production.test_the_counterexamples_are_at_the_limit", "bc311019fa302d76ee2f856c"): "division trap and witness regression",
    ("tests/test_egraph.py", "EGraph.test_extreme_comparisons", "39472295b1ed028b15f078b2"): "fixed regression for extreme comparisons",
    ("tests/test_egraph.py", "EGraph.test_extreme_comparisons", "86b76572e76d050fa11777a7"): "comparison bounds and poison expectations",
    ("tests/test_egraph.py", "EGraph.test_known_bits_hooks", "1c61e598a516d8b0536b7a15"): "fixed regression for known bits hooks",
    ("tests/test_egraph.py", "EGraph.test_known_bits_hooks", "86b76572e76d050fa11777a7"): "known-bit premises and their negative controls",
    ("tests/test_egraph.py", "EGraph.test_bitwise_roundtrip", "e1c6a4a01afc7117029d85c5"): "fixed bitwise roundtrip regression",
    ("tests/test_egraph.py", "EGraph.test_bitwise_roundtrip", "136c95ec1ae045460a4f370f"): "fixed bitwise roundtrip regression",
    ("tests/test_egraph.py", "EGraph.test_byte_casts", "0dbfbfc9913eb8942e17d80d"): "fixed regression for byte casts",
    ("tests/test_egraph.py", "EGraph.test_abs_and_carryless_products", "e54c5e27d3986788513d3e8a"): "fixed regression for abs and carryless products",
    ("tests/test_egraph.py", "EGraph.test_funnel_shifts", "9e367b97e2c4d7da7b89638c"): "fixed regression for funnel shifts",
    ("tests/test_egraph.py", "EGraph.test_pieces", "61f220792f7b40280998349c"): "fixed regression for pieces",
    ("tests/test_egraph.py", "EGraph.test_pieces", "86b76572e76d050fa11777a7"): "check a missing definedness premise",
    ("tests/test_egraph.py", "EGraph.test_permutations", "3bf7ad386e4458e8d5326c37"): "fixed regression for permutations",
    ("tests/test_egraph.py", "EGraph.test_permutations", "8642ca70b4d1629b6238cca1"): "fixed regression for permutations",
    ("tests/test_egraph.py", "EGraph.test_select_folds", "0d7f71ca7fc4fc3b3428e6e5"): "fixed regression for select folds",
    ("tests/test_egraph.py", "EGraph.test_select_folds", "0f231ef74610d13deefdfa68"): "fixed regression for select folds",
    ("tests/test_egraph.py", "EGraph.test_computed_operands", "2adfa489c920b7f8df4c53f7"): "fixed regression for computed operands",
    ("tests/test_egraph.py", "EGraph.test_computed_operands", "1f0f936b32b2cdd87a216784"): "fixed regression for computed operands",
    ("tests/test_egraph.py", "EGraph.test_remainder_from_division", "f840380c1c98fb390e09ebc6"): "fixed regression for remainder from division",
    ("tests/test_egraph.py", "EGraph.test_remainder_from_division", "86b76572e76d050fa11777a7"): "quotient and remainder projection assertions",
    ("tests/test_egraph.py", "EGraph.test_select_division", "c6038644fbb86754b0461c44"): "fixed regression for select division",
    ("tests/test_egraph.py", "EGraph.test_select_division", "86b76572e76d050fa11777a7"): "division branch order and poison",
    ("tests/test_egraph.py", "EGraph.test_divrem_projections", "b54ae4d1b01fbbfcde82691d"): "fixed regression for divrem projections",
    ("tests/test_egraph.py", "EGraph.test_divrem_projections", "86b76572e76d050fa11777a7"): "joint result slot and poison assertions",
    ("tests/test_egraph.py", "EGraph.test_division_by_one", "86b76572e76d050fa11777a7"): "fixed division by one regression",
    ("tests/test_egraph.py", "EGraph.test_ctpop_sign_extension", "0ca57553d11f589e59feb5d0"): "popcount width extension regression",
    ("tests/test_egraph.py", "EGraph.test_cast_values", "47e4072d43898fe9dcd6f87b"): "fixed regression for cast values",
    ("tests/test_egraph.py", "EGraph.test_report_coverage", "2350b16ad4a500c1ce420f22"): "fixed report coverage regression",
    ("tests/test_egraph.py", "EGraph.test_direction", "a3d3ff9bfd6e6072f4af2c38"): "fixed regression for direction",
    ("tests/test_egraph.py", "EGraph.test_direction", "4db5cef1f9f474a171c939ec"): "directional poison refinement regression",
    ("tests/test_egraph.py", "EGraph.test_compare_and_select_widths", "afcd1c8c83f09d01397aad3c"): "fixed regression for compare and select widths",
    ("tests/test_egraph.py", "EGraph.test_select_condition_guard", "a00f8d90b41ffefed09cfe46"): "fixed regression for select condition guard",
    ("tests/test_egraph.py", "EGraph.test_factor_select", "75d1fdfae8d0889e531947c1"): "fixed regression for factor select",
    ("tests/test_egraph.py", "EGraph.test_factor_signed_bound", "cfb7f8b9c8d6f614515a0cb5"): "fixed regression for factor signed bound",
    ("tests/test_egraph.py", "EGraph.test_usubsat_left_zero", "e2cf78f78c63c1c6f2576f58"): "fixed regression for usubsat left zero",
    ("tests/test_egraph.py", "EGraph.test_saturation_one_bit", "c06d0cad3499ecd77fc80c76"): "fixed regression for saturation one bit",
    ("tests/test_egraph.py", "EGraph.test_carry_saturation_and_high_product", "800a9fe77cfe12938ac3b3d0"): "fixed regression for carry saturation and high product",
    ("tests/test_egraph.py", "EGraph.test_carry_saturation_and_high_product", "4db5cef1f9f474a171c939ec"): "fixed carry saturation and high product regression",
    ("tests/test_egraph.py", "EGraph.test_overflow_flag_and_retained_word", "6d959f477858d8efec21eaeb"): "fixed regression for overflow flag and retained word",
    ("tests/test_egraph.py", "EGraph.test_overflow_flag_and_retained_word", "1ab91b0d33538e7e99059e6d"): "fixed regression for overflow flag and retained word",
    ("tests/test_egraph.py", "EGraph.test_zero_carry", "408a2af303307a7db49d08fa"): "fixed regression for zero carry",
    ("tests/test_egraph.py", "EGraph.test_zero_carry", "0ca57553d11f589e59feb5d0"): "zero carry and swapped output control",
    ("tests/test_egraph.py", "EGraph.test_signed_one_domain", "5f91acbdb40e8f70d204a50b"): "fixed signed one domain regression",
    ("tests/test_egraph.py", "EGraph.test_keep_overflow_slot", "2597f4682e90d645ccf65a27"): "fixed regression for keep overflow slot",
    ("tests/test_egraph.py", "Materialization.test_per_use_inputs", "16a7bbd6f0d2b09362b7fe95"): "fixed regression for per use inputs",
    ("tests/test_egraph.py", "Materialization.test_actual_mir", "ec0e4bb0697c9f6f48060a08"): "fixed actual mir regression",
    ("tests/test_egraph.py", "Materialization.test_reject_before_publish", "12bca77ac2df0db2f0a27f9d"): "reject publication before proof replay",
    ("tests/test_fact_directions.py", "Encoding.test_each_direction_is_its_meaning.check", "76b506f979513c27d27592fa"): "fixed regression for each direction is its meaning check",
    ("tests/test_fact_directions.py", "Certificate.decode", "3362b31ed15402f39c9cd4e4"): "fixed regression for Certificate decode",
    ("tests/test_facts.py", "Expectations.test_byte_increment_guard_excludes_wrap", "d1409ae62e1ba55061f3a270"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Expectations.test_byte_increment_guard_excludes_wrap", "f221277b06647132ffae4400"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Expectations.test_each_expectation_agrees_with_langref", "556576acc121178c396308f4"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Expectations.test_proved_pairs_preserve_a_defined_observation", "288bdf41e4d5d48e571ca0d4"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Expectations.test_proved_pairs_preserve_a_defined_observation", "81c1c211840ad550e965357a"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Expectations.test_the_named_witnesses", "4d84419389702e7b24642e4c"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Expectations.test_the_named_witnesses", "d0adcc91cf6bda083c0c251b"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Expectations.test_the_named_witnesses", "31c3f714a45b716f21bc3937"): "algebraic transfer or a recorded fact witness",
    ("tests/test_facts.py", "Production.test_the_verdicts_agree_with_langref", "83a7be84828adaf589ce54d6"): "algebraic transfer or a recorded fact witness",
    ("tests/test_fastmath.py", "Import", "a56843d88415f9ef5becec27"): "flag lowering and certificate replay",
    ("tests/test_fastmath.py", "Import", "139f12a24918daea9b02dfb5"): "flag lowering and certificate replay",
    ("tests/test_fastmath.py", "Import", "721facddd3440ea5d320e8fc"): "flag lowering and certificate replay",
    ("tests/test_fastmath.py", "Forgery.test_the_operand_of_a_rewrite.lines", "15784ef6a1f003de2bcc2943"): "flag lowering and certificate replay",
    ("tests/test_fastmath.py", "Regressions.test_a_chain_longer_than_the_limit.chain", "a3502af05b6af7baf0285334"): "flag lowering and certificate replay",
    ("tests/test_fields.py", "Meaning.agree", "6643b14f3e283eabd0945d8c"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.agree", "22acbb77a9c102a6200a22fd"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.test_fields_outside_the_range_have_no_value", "c77bbd6064041761d70e5109"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.test_fields_outside_the_range_have_no_value", "433f0a6ddfb1f5138e5c17f5"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.test_fields_outside_the_range_have_no_value", "a025fd01dd1bfab358630d1a"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.test_fields_outside_the_range_have_no_value", "7a67cdb24387f98c2c57336a"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.test_fields_outside_the_range_have_no_value", "4b2ce8fb6c749f8740ca19d2"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Cases.test_the_expectations_agree_with_the_reference", "35b7be8090ab51b6a22c41ea"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Production.test_the_verdicts_agree_with_langref", "36dc911fba06542dd4692d23"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.agree", "e9e45bb111cef35ae86e3abb"): "extract and insert semantics regression",
    ("tests/test_fields.py", "Meaning.test_fields_outside_the_range_have_no_value", "c9981af9b129a395fa0330b2"): "extract and insert semantics regression",
    ("tests/test_fixed_point.py", "Meaning.test_the_executor_and_the_oracle_agree", "51447bdd4f4c8e4f61d76ace"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Meaning.test_the_executor_and_the_oracle_agree", "ce3036879eea3c2acde58aea"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Meaning.test_the_executor_and_the_oracle_agree", "58e71be585f475185da35172"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "result", "61541d9059182fcdab4f038d"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Readings.permitted", "2d1251b5ef619403936358b5"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Meaning.test_the_executor_and_the_oracle_agree", "176b6aca13dface509248632"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Meaning.test_the_executor_and_the_oracle_agree", "0b5f0fa7132bead9cbcf1b93"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Meaning.test_a_quotient_that_does_not_fit_is_undefined_behavior", "e413a7a33f088fbec8dd1331"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Meaning.test_a_quotient_that_does_not_fit_is_undefined_behavior", "e548d7b8cd7af9fae4494491"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Meaning.test_a_quotient_that_does_not_fit_is_undefined_behavior", "a88380b853724334d2b135a2"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Choices.test_the_choice_programs_and_the_oracle_agree", "1ca01446158bbbe607057664"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Choices.test_the_legal_form_of_each_pair.observe", "f06f2d0058b04a4a799fd6d8"): "fixed point rounding and trap semantics",
    ("tests/test_fixed_point.py", "Lean.test_programs_and_executions_agree", "97efbbd7e24ebfaf90597ff4"): "fixed point rounding and trap semantics",
    ("tests/test_flags.py", "Comparison.agree.check", "7f3d63d2349e3677abcb039b"): "flag semantics and recorded certificate replay",
    ("tests/test_flags.py", "Comparison.agree", "05e119923df94b8c223f5c85"): "flag semantics and recorded certificate replay",
    ("tests/test_flags.py", "Comparison.agree.check", "c4a0cd87a9870ba0050f66fb"): "flag semantics and recorded certificate replay",
    ("tests/test_float_env.py", "Execution.test_cases", "60a41c42889f6ab260599dc2"): "declared floating mode and register state",
    ("tests/test_float_inventory.py", "Rejected.test_evidence_that_lost_a_flag", "ba7e550f3a9495bd9a9f88de"): "replay of the recorded certificate",
    ("tests/test_float_inventory.py", "Rejected.test_evidence_that_lost_a_flag", "9987bfabacfedb765867875a"): "replay of the recorded certificate",
    ("tests/test_float_matrix.py", "Import.test_the_executor_agrees_with_the_model", "6be30deb03e7eb1e4d86fea0"): "compare the two specified sets of observations",
    ("tests/test_float_matrix.py", "Import.test_the_executor_agrees_with_the_model", "62a27f2eab658427f8d3e74e"): "floating matrix fixture compared with the reference model",
    ("tests/test_float_joined.py", "Joined.test_i32", "0d4eb98d229822ba2a6b7b17"): "the specified ordered comparison of the two zeros",
    ("tests/test_float_vectors.py", "Model.test_mixed_add", "e5a13e755fe7f4f8e0378a86"): "identity on the named mixed vector",
    ("tests/test_float_vectors.py", "Model.test_mixed_add", "90a3d286b9a6f89c63e6e89f"): "lost zero sign on lane two of that vector",
    ("tests/test_float_joined.py", "Joined.test_flags", "1e963ee6b150fa71f0ca0611"): "the named nnan precondition at a quiet NaN",
    ("tests/test_float_joined.py", "Joined.test_flags_and_memory", "b3ba403a45da7cf6b382b496"): "the named nnan forwarding and wrong store at x = 1",
    ("tests/test_float_memory.py", "Model.test_access_modes", "5bac3cfa221a66850a061fa2"): "the designated exact one and negative subnormal access regressions",
    ("tests/test_float_memory.py", "Model.test_the_open_pairs_are_correct", "8ab3b07ae140783c4175d497"): "compare the two specified sets of observations",
    ("tests/test_float_minmax.py", "Semantics.test_each_result_in_each_reading", "0343a49053968cfa51fd013b"): "minimum and maximum instruction semantics",
    ("tests/test_float_modes.py", "Statements.test_replay_refuses_a_premise_with_a_choice", "6f340d4f359a1abd373778fa"): "partial instruction header or trap declaration",
    ("tests/test_float_modes.py", "Statements.test_replay_refuses_a_premise_with_a_choice", "07dddb8ee2dcfa3f93d10c4d"): "FP mode certificate and closed term semantics",
    ("tests/test_float_sites.py", "Execution.test_a_large_choice_number", "a9cd7ded1bbdefa202070a36"): "FP choice site semantics",
    ("tests/test_float_sites.py", "Execution.test_cases", "eb6f7ade1a946e7b1cde53c2"): "declared floating site operand",
    ("tests/test_float_sites.py", "Execution.test_one_difference_is_not_a_refutation", "f65e71a8b57b2750be9f109f"): "allowed results of the signaling half NaN",
    ("tests/test_float_sites.py", "Execution.test_which_bits_can_change.fields", "9bd4859ec1163a33fc59aa3a"): "allowed results of the signaling half NaN",
    ("tests/test_float_sites.py", "Execution.test_one_canonical_nan.seen", "8852e5fd3ad887d4c6c89067"): "canonical NaN sign and repeated use fixture",
    ("tests/test_float_vectors.py", "CheckedLanes.located", "977e7c8da6302cea2b98b654"): "inspect the verified function input for the wrong lane regression",
    ("tests/test_float_vectors.py", "Model.test_the_witnesses", "974197512285d5921ca58b0a"): "compare the two specified sets of observations",
    ("tests/test_float_vectors.py", "Model.test_a_poison_lane_decides_the_register_form", "c27e9bc225cf08821b5ab848"): "compare the two specified sets of observations",
    ("tests/test_float_vectors.py", "Model.test_a_poison_lane_decides_the_register_form", "50f7ea4412811af3d650809f"): "compare the two specified sets of observations",
    ("tests/test_float_vectors.py", "Import.test_pairs", "6be30deb03e7eb1e4d86fea0"): "compare the two specified sets of observations",
    ("tests/test_float_vectors.py", "Import.test_pairs", "28441d4c9aaca7d2fd65be4b"): "vector fixture compared with the reference model",
    ("tests/test_fold_regions.py", "FoldRegions.test_wrong_constant", "83e9f3ef5b669a6946b232ab"): "fixed regression for wrong constant",
    ("tests/test_fold_regions.py", "FoldRegions.test_carry_input", "12f3a55b728b3aff981457c6"): "fixed regression for carry input",
    ("tests/test_fold_regions.py", "FoldRegions.test_carry_input", "bcaf12ec6ef01768fa7f7d0b"): "fixed regression for carry input",
    ("tests/test_free.py", "Values.test_constant_memory_needs_the_rule_of_the_contract", "b4043f351fabd7b080af649f"): "memory permissions and free byte witness validation",
    ("tests/test_free.py", "Values.test_constant_memory_needs_the_rule_of_the_contract", "0a801fd7f009660b44f91a0f"): "memory permissions and free byte witness validation",
    ("tests/test_free.py", "Values.test_constant_memory_needs_the_rule_of_the_contract", "d85a43eb05f83931d6f1543b"): "memory permissions and free byte witness validation",
    ("tests/test_free.py", "Copies.test_a_known_overlap_is_undefined_in_the_model", "1ff397cfb0ab51b8483e8f83"): "memory permissions and free byte witness validation",
    ("tests/test_free.py", "Copies.test_a_known_overlap_is_undefined_in_the_model", "5302b46b7a92b008d9fdd469"): "memory permissions and free byte witness validation",
    ("tests/test_free.py", "Table.test_poison_gone_permits_the_old_bytes", "2128854276cb3608ab54f342"): "memory permissions and free byte witness validation",
    ("tests/test_free.py", "Copies.test_the_verdicts_agree_with_langref", "61b5c12eec9fd4e43ee55491"): "memory permissions and free byte witness validation",
    ("tests/test_generic.py", "evaluate", "e12f57d460759559c4e111bf"): "forward generic integer fixtures from checked evaluate callers to check_jobs",
    ("tests/test_generic.py", "GenericIntegers.test_fp_conversions", "036e4e54047cf9dfbec457d6"): "fixed regression for fp conversions",
    ("tests/test_generic.py", "GenericIntegers.test_fp_conversions", "1a4069c5e175497012347e0a"): "fixed regression for fp conversions",
    ("tests/test_generic.py", "GenericIntegers.test_fp_conversions", "3a09f96c49f953447f0836f5"): "fixed regression for fp conversions",
    ("tests/test_generic.py", "GenericIntegers.test_truncate_toward_zero", "70d0b4949ef83039f5bec060"): "fixed regression for truncate toward zero",
    ("tests/test_generic.py", "GenericIntegers.test_truncate_toward_zero", "e8ecd6ce4b6d7dd8bbf10555"): "fixed regression for truncate toward zero",
    ("tests/test_generic.py", "GenericIntegers.test_truncate_toward_zero", "7d733655e0583b9cc007a60e"): "fixed regression for truncate toward zero",
    ("tests/test_generic.py", "GenericIntegers.test_division", "a09cd02b38bec87ae21ce52d"): "fixed regression for division",
    ("tests/test_generic.py", "GenericIntegers.test_literal_division", "741a40e023ba0d116f073e74"): "fixed regression for literal division",
    ("tests/test_generic.py", "GenericIntegers.test_literal_division", "56f09f6e0599bc8fbac38b54"): "invalid literal division shape diagnostic",
    ("tests/test_generic.py", "GenericIntegers.test_literal_count", "e2768ccef336f16f871badca"): "fixed regression for literal count",
    ("tests/test_generic.py", "GenericIntegers.test_literal_count", "3a482f992558cd160131e445"): "invalid literal count shape diagnostic",
    ("tests/test_generic.py", "GenericIntegers.test_literal_count", "f392cb18acd08b97d78d0b30"): "count width diagnostics",
    ("tests/test_generic.py", "GenericIntegers.test_carry", "62b3014dd612082917dc62fb"): "fixed regression for carry",
    ("tests/test_generic.py", "GenericIntegers.test_zero_direction", "1dd7b8f4be1822ceb89b6226"): "zero poison direction and converse witness",
    ("tests/test_generic.py", "GenericIntegers.test_zero_direction", "4bd26943a2707e9964641593"): "zero poison direction and converse witness",
    ("tests/test_generic.py", "GenericIntegers.test_bit_order", "381863f58a77298f40099c70"): "fixed regression for bit order",
    ("tests/test_generic.py", "GenericIntegers.test_bit_order", "77d6555e73771f869a91912e"): "fixed regression for bit order",
    ("tests/test_generic.py", "GenericIntegers.test_mixed_binary", "e8e2deb08ad03d1cfaabd55f"): "fixed regression for mixed binary",
    ("tests/test_generic.py", "GenericIntegers.test_mixed_binary", "c9550f416776da63afc534b3"): "fixed regression for mixed binary",
    ("tests/test_generic.py", "GenericIntegers.test_mixed_binary", "1ecc4afa069c0a947f6e2dc1"): "fixed regression for mixed binary",
    ("tests/test_generic.py", "GenericIntegers.test_fields", "50cce938824d26bd785609a0"): "fixed regression for fields",
    ("tests/test_generic.py", "GenericIntegers.test_fields", "d415d9e6360ac2547450e223"): "fixed regression for fields",
    ("tests/test_generic.py", "GenericIntegers.test_fields", "05a7da72e1234788d265293c"): "fixed regression for fields",
    ("tests/test_generic.py", "GenericIntegers.test_fields", "62961c2a2b6b9be88bf048e8"): "fixed regression for fields",
    ("tests/test_generic.py", "GenericIntegers.test_wide_merge", "12b51fcb94d5b27975f4c7e4"): "wide bit merge and invalid merge shape fixtures",
    ("tests/test_generic.py", "GenericIntegers.test_wide_merge", "304ca273edad900e1c29a400"): "wide bit merge and invalid merge shape fixtures",
    ("tests/test_generic.py", "GenericIntegers.test_fields_from_registers", "bf002c8c411e0ccaea877348"): "fixed regression for fields from registers",
    ("tests/test_generic.py", "GenericIntegers.test_rejected_shapes", "518b12c55deeb541e5c25e64"): "rejection diagnostics for malformed integer signatures",
    ("tests/test_gisel_ops.py", "Operations.row", "c4ca5011856089d87b39fdb8"): "typed GlobalISel operation regression",
    ("tests/test_historical_loads.py", "Historical.test_the_operand_of_the_old_counterexample_is_impossible", "a82796feea4ddf3a657753f4"): "historical load witness and replay",
    ("tests/test_history.py", "History.setUp", "03bef3423d6570be3de21ae3"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_race_and_resume.execute", "ecde11ebadaaaa3476e324ed"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_race_and_resume", "dfba01f11f2e62ecc2107093"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_race_and_resume", "20dd51c42515569800e487b2"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_race_and_resume", "d06c24679c8e553eba33353d"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_no_partial_write", "20b28a267d3c23877780f804"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_no_partial_write", "c6d5f004edcfea81207fdf09"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_no_partial_write", "60bdfddbc2d1b76e76bd45e7"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_timeout_on_resume", "2a18e56f7505f5e0cb35e41e"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_timeout_on_resume", "cd94bef65d2d4c6f0dae3089"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_timeout_on_resume", "95b792e47c817768ca441932"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_slow_verification_requires_replay", "dee8d21fbd5955b677f19a10"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_slow_verification_requires_replay", "ca865bd87042fa9f80220459"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_large_batches", "3db98dccb68f8db97f220894"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_large_batches", "60686c48ff91fde389807000"): "registry cache and retry regression with empty assignments",
    ("tests/test_history.py", "History.test_benchmark_cache_state", "715b72fe7afa14a34d93e973"): "cache timing records",
    ("tests/test_inventory.py", "Inventory.test_vacuous_widths", "29a770c9203fbd91c318d653"): "fixed vacuous widths regression",
    ("tests/test_inventory.py", "Inventory.test_unmerge.check", "c29069e379b34611ad0d3177"): "fixed check regression",
    ("tests/test_inventory.py", "Inventory.test_unmerge", "e8e76d319e8909d4b0bc6af6"): "fixed unmerge regression",
    ("tests/test_inventory.py", "Inventory.test_unmerge", "512a90bf9b3bc23a039eb5ab"): "fixed unmerge regression",
    ("tests/test_inventory.py", "Inventory.test_retained_freeze", "7ef6c23f1c3e6f101b820ddc"): "fixed retained freeze regression",
    ("tests/test_inventory.py", "Inventory.test_conjunction", "eb1452677ffd7355fa17ac69"): "fixed conjunction regression",
    ("tests/test_inventory.py", "Inventory.test_conjunction", "e219b2652dcb705412c9c265"): "fixed conjunction regression",
    ("tests/test_inventory.py", "Inventory.test_conjunction", "65aea9a54b154ee3eac3c2e4"): "fixed conjunction regression",
    ("tests/test_inventory.py", "Inventory.test_vacuous_widths", "eed58ec9bc1a5efa664759a2"): "fixed vacuous widths regression",
    ("tests/test_joins.py", "Expectations.test_join_keeps_the_mask_of_the_selected_predecessor", "ac1a5635f189ac957970890a"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Expectations.test_join_keeps_the_mask_of_the_selected_predecessor", "ccbc906b72851a4ff7219c54"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Expectations.test_each_expectation_agrees_with_langref", "40b9623bb21c4786d55e3780"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Expectations.test_the_named_witnesses", "4d84419389702e7b24642e4c"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Expectations.test_the_named_witnesses", "83301d9c5a91e546d85d526a"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Expectations.test_the_named_witnesses", "e5d58c16195d2f97f80f8741"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Alignments.test_the_graph_and_the_statement_accept_the_same_immediates.valid", "dc3805e6d99a4d623b9db6a1"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Alignments.test_the_graph_and_the_statement_accept_the_same_immediates.valid", "9e9694c2b7f932be496ff4e8"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Alignments.test_the_graph_and_the_statement_accept_the_same_immediates.valid", "221943a8f285e6a481025459"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Alignments.test_the_graph_and_the_statement_accept_the_same_immediates.valid", "a30987416d1690b32083a251"): "branch condition and assertion semantics",
    ("tests/test_joins.py", "Production.test_the_verdicts_agree_with_langref", "9a3b85940e86f65ba9ef7c00"): "fixed regression for the verdicts agree with langref",
    ("tests/test_joins.py", "Production.test_the_verdicts_agree_with_langref", "6b68cf1af8329c933d9ac9bb"): "branch condition and assertion semantics",
    ("tests/test_lanes.py", "Lanes.test_paired", "a805ae8d11fdff3a7f1197cf"): "project the carry, poison and ordinary addition fixture into lanes",
    ("tests/test_loads.py", "HighBitRegression.test_independent_loads_can_subtract_to_minus_256", "e0ba04aea2756406ddcc67f8"): "fixed regression for independent loads can subtract to minus 256",
    ("tests/test_memory.py", "harmless", "3e1b85adf1b1cf98385c2c03"): "memory contract evidence and malformed permissions",
    ("tests/test_memory.py", "Kernel.test_a_shared_byte_cannot_return_one_and_store_two", "19f2a98ac6dcdde0b7ba55c1"): "fixed regression for a shared byte cannot return one and store two",
    ("tests/test_memory.py", "Kernel.test_a_caller_promise_blocks_a_refutation", "5d9e850bda227700074b8f1f"): "fixed regression for a caller promise blocks a refutation",
    ("tests/test_memory.py", "Kernel.test_a_refutation_has_limits", "19f2a98ac6dcdde0b7ba55c1"): "fixed regression for a refutation has limits",
    ("tests/test_memory.py", "Kernel.test_a_refutation_has_limits", "dab6c2a30ac2d34eb9399db5"): "memory contract evidence and malformed permissions",
    ("tests/test_memory_acceptance.py", "Table.test_result_register_has_distinct_entry_lanes", "ccdb95c6279edb3424053253"): "memory acceptance witness validation",
    ("tests/test_memory_contract.py", "Model.test_the_search_proposes_no_wrong_verdict", "4406c9240eaad2a14ed95f63"): "fixed regression for validation of the memory model",
    ("tests/test_memory_contract.py", "Model.test_only_the_store_changes_the_zero_word", "9161784d1043c952fa3ae287"): "fixed regression for only the store changes the zero word",
    ("tests/test_memory_contract.py", "Model.test_only_the_store_changes_the_zero_word", "5157815caffd41719bcbce42"): "fixed regression for only the store changes the zero word",
    ("tests/test_memory_kernel.py", "Kernel.test_a_choice_with_a_reader_is_not_removed", "cfbac2e4ab4f04c9d3414057"): "fixed regression for a choice with a reader is not removed",
    ("tests/test_multi_result.py", "Semantics.test_the_executor_agrees_with_the_exact_values", "a43064c8f05c9ead6daa049b"): "multiple result semantics and replay",
    ("tests/test_multi_result.py", "Semantics.test_the_executor_agrees_with_the_exact_values", "57417372d0783ccde581d342"): "multiple result semantics and replay",
    ("tests/test_multi_result.py", "Semantics.test_a_poison_operand_makes_both_results_poison", "27384534d5ba852c4220d420"): "multiple result semantics and replay",
    ("tests/test_multi_result.py", "Semantics.test_a_poison_operand_makes_both_results_poison", "451382bac7d9e949a9d85287"): "multiple result semantics and replay",
    ("tests/test_multi_result.py", "Semantics.test_poison_in_a_division_can_be_undefined", "c1b5f499f175c40e7ec6b10f"): "multiple result semantics and replay",
    ("tests/test_opcheck.py", "probe", "a7bce97b73b8ace4b25d19f3"): "compare pinned compiler observations on the identical typed operands",
    ("tests/test_opcheck.py", "division_jobs", "129e23ab6f23fb14fe9be502"): "compare pinned compiler observations on the identical typed operands",
    ("tests/test_opcheck.py", "compare", "e937346c0468832b6f0e871e"): "compare pinned compiler observations on the identical typed operands",
    ("tests/test_opcheck.py", "FoldSamples.test_paired_division", "d68e21da007ad8cab16152de"): "compare pinned compiler observations on the identical typed operands",
    ("tests/test_opcheck.py", "FoldSamples.test_closed_results", "986b6dddbe5318256fbc8c6c"): "fixed regression for closed results",
    ("tests/test_opcheck.py", "FoldSamples.test_all_conversion_results", "b83c34cf5a6e9f188f06e60d"): "fixed regression for all conversion results",
    ("tests/test_opcheck.py", "FoldSamples.test_overflow_pair", "7e7302de974ed86bbef4a840"): "fixed regression for overflow pair",
    ("tests/test_opcheck.py", "FoldSamples.test_strict_status", "1cd867658d6dc398e2742fad"): "fixed regression for strict status",
    ("tests/test_opcheck.py", "FoldSamples.test_rounding", "1d452788b05d92391ae86634"): "fixed regression for rounding",
    ("tests/test_opcheck.py", "FoldSamples.test_rounding", "5f64160d712dd9dc444de8ee"): "fixed regression for rounding",
    ("tests/test_opcheck.py", "FoldSamples.test_minmax_single_nan", "fb9c1cd406d118790264d87d"): "fixed regression for minmax single nan",
    ("tests/test_opcheck.py", "FoldSamples.test_integer_fold_widths", "f51ef05101d64866b1a7a86a"): "fixed regression for integer fold widths",
    ("tests/test_opcheck.py", "FoldSamples.test_bitfield_index_types", "90bb89d960fd335bfc36a1f2"): "fixed regression for bitfield index types",
    ("tests/test_phase26_fixes.py", "Samples.outcome", "9cc25d45033344765bba43ea"): "explicit trap or path regression",
    ("tests/test_phase26_fixes.py", "Samples.test_an_unreachable_shift", "c3a6453a3c77890136b553e1"): "explicit trap or path regression",
    ("tests/test_phase26_fixes.py", "DivisionStatements.test_the_conditions_of_the_other_direction.results", "428bd39ecefbd92a1f20b905"): "explicit trap or path regression",
    ("tests/test_pilot.py", "Pilot.test_measurement_requires_replay", "fa205299f1e209ce450ca16c"): "require proof replay before compiler timing",
    ("tests/test_predicates.py", "GuardBridge.test_mapped_clauses", "f6e56c533757c5c1618a886b"): "registered clauses with empty assignments",
    ("tests/test_projections.py", "Projections.test_independent_edges", "793eb1d8c1610768c9d70f6e"): "fixed regression for independent edges",
    ("tests/test_projections.py", "Projections.test_poison_other_edge", "76d590fe1f9a846751e1c811"): "fixed regression for poison other edge",
    ("tests/test_range_facts.py", "Refusals.test_no_claim_without_a_proof_of_the_range", "7f56eb950e5f86c62a9e4ce1"): "range certificate check",
    ("tests/test_refinement.py", "Refinement.test_a_proof_and_a_refutation_name_the_same_programs", "cba4ed82beadfbe76249dd2b"): "kernel check of a supplied refinement witness",
    ("tests/test_refinement.py", "Refinement.test_a_long_run_is_not_a_divergence", "11e2e06fc033b9ed500261c7"): "kernel check of a supplied refinement witness",
    ("tests/test_refinement.py", "Refinement.test_both_sides_diverge_is_no_refutation", "626296bf9ce392d64d12a2a3"): "kernel check of a supplied refinement witness",
    ("tests/test_refinement.py", "Refinement.test_source_ub_refutes_nothing", "b15209da1b76fe33bc2fa3e6"): "kernel check of a supplied refinement witness",
    ("tests/test_region_alignment.py", "Evaluator.test_operand_semantics", "57db17f2fbd5f8fceb233fd4"): "typed operand semantics cross check",
    ("tests/test_region_alignment.py", "Evaluator.test_operand_semantics", "dd67c83498fc8846ba478063"): "fixed regression for operand semantics",
    ("tests/test_region_choice.py", "Execution.test_every_behavior_matches_the_reference", "ff3b74206ddc688ee5d59baf"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_legal_inputs", "79e52ed83cc729a46ed46735"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_acceptance_cases", "9984cf419e10b0088fe82dbf"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_refutation_search", "075a76c28ae064c6b4de708e"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_refutation_search", "22db00e56794711ba8762455"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_one_execution_is_one_of_the_behaviors", "2a7851ff7470decef6d49e46"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_one_execution_is_one_of_the_behaviors", "d7b8360afe2d3f14b0f4fe5c"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_one_execution_is_one_of_the_behaviors", "85eedc6ff051f56e57716bef"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Lean.test_programs_and_executions_agree", "0cb20e05bf05e1d120fea448"): "finite entry domain checked by complete_domain.complete with decide +kernel",
    ("tests/test_region_choice.py", "Execution.test_output_by_output_matching_is_not_enough", "857ec83d1dbbfef0e78956f1"): "joint output semantics with no input registers",
    ("tests/test_region_choice.py", "Execution.test_a_loop_makes_a_new_choice_each_time", "a5a382146d728df0cf9cc7a6"): "loop choice sharing with no input registers",
    ("tests/test_region_choice.py", "Execution.test_a_loop_makes_a_new_choice_each_time", "4bee4a0211311cb6f0f86ec7"): "loop choice sharing with no input registers",
    ("tests/test_region_choice.py", "Execution.test_implicit_def_gives_each_use_a_value", "aa3fe01c935364524fc790f6"): "implicit definition sharing with no input registers",
    ("tests/test_region_choice.py", "Execution.test_a_loop_without_instructions_reaches_the_limit", "cb9f330378de3f4b703cec4e"): "empty entry for divergence and resource limit assertions",
    ("tests/test_region_choice.py", "Execution.test_a_loop_without_instructions_reaches_the_limit", "b646b645daa7546aee9c4ca7"): "empty entry for divergence and resource limit assertions",
    ("tests/test_region_choice.py", "Execution.test_divergence_and_undefined_behavior", "94adcd327c54d99f9409be98"): "empty entry for divergence and resource limit assertions",
    ("tests/test_region_choice.py", "Execution.test_divergence_and_undefined_behavior", "3fd1114c45fdc6cf55f78a69"): "empty entry for divergence and resource limit assertions",
    ("tests/test_region_choice.py", "Execution.test_divergence_and_undefined_behavior", "6642365890873af49b140daa"): "division by an undefined register with numerator one",
    ("tests/test_region_choice.py", "Lean.test_the_numbers_and_the_block_order_of_a_composition", "d68fb92762c28206663253e6"): "register renaming fixture with each live input set to one",
    ("tests/test_region_convert.py", "Execution.test_pairs", "9b274d23b2dda1927f6f88cf"): "closed conversion pair or declared conversion witness",
    ("tests/test_region_convert.py", "Execution.test_witnesses", "2a951f21ff69b56987761b14"): "closed conversion pair or declared conversion witness",
    ("tests/test_region_convert.py", "Search.test_the_bf16_sequences", "2572667878c614f3126b7c8b"): "named bfloat conversion operand and expected result",
    ("tests/test_region_fastmath.py", "outcomes", "3d883fe986c0db1b90b970e7"): "single supplied flag fixture with one result register",
    ("tests/test_region_fastmath.py", "Execution.test_choices", "d9b384a6904508be2244d5b7"): "declared flag or conversion overflow fixture",
    ("tests/test_region_fastmath.py", "Execution.test_pairs", "8235b2e79d3e61affb16f23e"): "declared flag or conversion overflow fixture",
    ("tests/test_region_float.py", "Lean.test_the_python_results_are_the_lean_results", "34247b0a62757bec3862677a"): "FP instruction or NaN result semantics",
    ("tests/test_region_fused.py", "Semantics.test_each_result_in_each_reading", "cbd000518c144d64bee11220"): "fused operation semantics and result relation",
    ("tests/test_region_fused.py", "Execution.check.allows", "d5991c868e87d6bedeed1409"): "fused operation fixture and joint use of the product",
    ("tests/test_region_fused.py", "Execution.test_the_second_use", "17dde94a46fcadc381dcd218"): "fused operation fixture and joint use of the product",
    ("tests/test_region_hardening.py", "outputs", "bb23fdf8df26e4215c3700b1"): "bound graph observation regression",
    ("tests/test_region_loop_mutants.py", "observed_output", "3acb3887d3eca63e0bf1953c"): "explicit loop mutation witness validation",
    ("tests/test_region_search.py", "Symbolic.test_unsupported_is_not_a_witness", "48b1cf2ceab9d369edb5e4d1"): "term refinement or kernel validation of a derived witness",
    ("tests/test_region_search.py", "Kernel.test_sat_requires_the_function_range.checked", "6d164a0055ae654940dce4ed"): "fixed regression for sat requires the function range checked",
    ("tests/test_region_search.py", "Kernel.test_repeated_control_slice", "aadff2720b9508750a2b089b"): "term refinement or kernel validation of a derived witness",
    ("tests/test_region_search.py", "Kernel.test_symbolic_nan_provenance", "48b1cf2ceab9d369edb5e4d1"): "term refinement or kernel validation of a derived witness",
    ("tests/test_region_search.py", "Kernel.test_shared_nan_choice", "48b1cf2ceab9d369edb5e4d1"): "term refinement or kernel validation of a derived witness",
    ("tests/test_region_search.py", "Kernel.test_open_fp_rounding_and_choices", "57cfd416939f97ba424d1ca9"): "term refinement or kernel validation of a derived witness",
    ("tests/test_region_search.py", "Kernel.test_overlapping_wide_accesses", "4d2a1e7750bd5df7d5eb0088"): "fixed regression for overlapping wide accesses",
    ("tests/test_region_search.py", "Kernel.test_alias_and_permission_models", "4d2a1e7750bd5df7d5eb0088"): "fixed regression for alias and permission models",
    ("tests/test_resize.py", "Merged.test_the_reasons_of_the_counterexamples", "dfd8990bc322da7e43b64db0"): "compare final bytes of the checked memory witness",
    ("tests/test_resize.py", "Table.test_part_load_poison_in_the_other_byte", "0902c8b572b46d67da3b373e"): "resized memory operation witness",
    ("tests/test_resize.py", "Table.test_part_load_poison_in_the_other_byte", "58cdc0e2ef5b8242c3a48b72"): "resized memory operation witness",
    ("tests/test_resize.py", "Table.test_part_word_byte_order", "8f16ef9c2076f0cc89199d0e"): "resized memory operation witness",
    ("tests/test_results.py", "Measurements.test_parallel_runs", "6d2bf22b49d3528a3a52ae0d"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_paired_codegen", "ecfb9e44925c34c7dea19f5d"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_paired_codegen", "82274c2f74d9aae0e491afec"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_paired_codegen", "ba7e2536e02c2cc148c8e7bc"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_parallel_runs", "5bd4b2c9c674b41164c9d715"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_parallel_runs", "b4316384358913e63919219d"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_parallel_runs", "fc49a471165b2cc72c55b128"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_parallel_runs", "72433fe8b0418c4850fc3cca"): "compiler timing record validation",
    ("tests/test_results.py", "Measurements.test_parallel_runs", "76f75161a98b41b3ac16ce8f"): "compiler timing record validation",
    ("tests/test_roundtrips.py", "RoundTrips.test_guard", "6064c3128f54fa65885b12ae"): "fixed conversion guard witness",
    ("tests/test_roundtrips.py", "RoundTrips.test_guard", "daa484264120e3e3d47057ba"): "fixed conversion guard witness",
    ("tests/test_scalar_domains.py", "compare", "dde1d0a6edbf596b57338d70"): "typed scalar semantics regression",
    ("tests/test_scalar_domains.py", "compare", "898daf20dd8c46b459738d1b"): "compare named scalar scenarios with the executor and Lean",
    ("tests/test_scalar_domains.py", "Domains.test_the_examples_of_the_assignment", "25b4b78eef8a43be3b365660"): "explicit examples for the scalar assignment encoding",
    ("tests/test_scalar_domains.py", "compare", "ad6f0a1564107d7c053b240d"): "typed scalar semantics regression",
    ("tests/test_scalar_domains.py", "compare", "cd2af6fdb1294afddebdfb58"): "typed scalar semantics regression",
    ("tests/test_scalar_domains.py", "Domains.test_lean_the_executor_and_the_reference_agree", "6bbb398fcb367eef33b9ce04"): "typed scalar semantics regression",
    ("tests/test_scalar_domains.py", "Domains.test_the_examples_of_the_assignment", "14f705b0786b8bd54bb97b54"): "typed scalar semantics regression",
    ("tests/test_scalar_pairs.py", "Production.test_a_choice_of_the_source_gives_each_result_of_the_target", "f99946b94b67db787f89e14f"): "scalar rewrite reference semantics",
    ("tests/test_scalar_pairs.py", "Production.test_a_choice_of_the_source_gives_each_result_of_the_target", "2afe7e1c90543fecb1e68f64"): "scalar rewrite reference semantics",
    ("tests/test_siblings.py", "Siblings.test_wrong_flag", "ec0e4bb0697c9f6f48060a08"): "fixed sibling flag mismatch",
    ("tests/test_summary.py", "Table.test_read_after_write_on_alias", "efca29e92953c79cd6f6e9fd"): "memory summary regression witness",
    ("tests/test_symbolic_float.py", "FloatSearch.test_search_hook", "45bd88a6d549f9988a098981"): "kernel check of an FP solver model",
    ("tests/test_synthesis.py", "ScalarSearch.setUpClass", "76f0dd036095067fe21bfcef"): "pinned registry fixture",
    ("tests/test_preisel_vectors.py", "Production.test_counterexamples", "e00fd3e883c750375e19a7d3"): "interpret only the unmodified registers in the strictly replayed function counterexample",
    ("tests/test_vector.py", "Choices.check_trace", "2ebf6acaba9cc1b34cf92ab7"): "explicit vector choice semantics",
    ("tests/test_vector.py", "Choices.test_each_iteration_reads_a_new_undefined_value", "d0e09ba791217724aa478e90"): "explicit vector choice semantics",
    ("tests/test_vector_flow.py", "Scalar.test_a_scalar_change_reaches_the_vector.results", "5305fbebfe6a2ea805f9d6f8"): "lane operation declaration and semantics",
    ("tests/test_vector_flow.py", "Scalar.test_a_scalar_change_reaches_the_vector", "aebcffd7f7558067f81a0b46"): "lane operation declaration and semantics",
    ("tests/test_vector_flow.py", "Scalar.test_a_scalar_change_reaches_the_vector", "85e0d1e516542e3d2cdf88d9"): "lane operation declaration and semantics",
    ("tests/test_vector_flow.py", "Scalar.test_a_scalar_change_reaches_the_vector.results", "faa9ba6c9a1388af2ce37459"): "lane operation declaration and semantics",
    ("tests/test_vector_ops.py", "Import.test_the_reference_agrees_with_the_executor", "b1c819ecd49421018db3ca56"): "vector operation reference semantics",
    ("tests/test_vector_ops.py", "Import.test_the_reference_agrees_with_the_executor", "9264c11e227faf225a1eafd5"): "vector operation reference semantics",
    ("tests/test_vector_ops.py", "Import.test_the_reference_agrees_with_the_executor", "682768c7d8d674121b07a977"): "vector operation reference semantics",
    ("tests/test_vector_stores.py", "Layout.test_only_the_next_bytes_are_different", "d351f5fb298988298bfaa4ff"): "compare final bytes of the checked vector store witness",
    ("tests/test_vector_stores.py", "Effects.test_the_new_bytes_are_the_reason", "93ef2d01e3960e739235a051"): "compare final bytes of the checked vector store witness",
    ("tests/test_vectors.py", "Vectors.test_target_width_indices", "cd33953a080e6ea9ad15609d"): "target index width assertions",
    ("tests/test_vectors.py", "Vectors.test_select_conditions", "51ccc20397589210c26907ce"): "assert lane select semantics",
    ("tests/test_vectors.py", "Vectors.test_remainder_indices", "8678d779f23d58cce55630b2"): "remainder index expectations",
    ("tests/test_vectors.py", "Vectors.test_regroup", "3c46f09dcf0238ab376becad"): "fixed regroup regression",
    ("tests/test_vectors.py", "Vectors.test_permutation", "2ca7b0d39a02c029cded8872"): "assert lane permutation",
    ("tests/test_vectors.py", "Vectors.test_overflow_lanes", "d46ded94e5474525d7f6bb49"): "overflow lane and flag expectations",
    ("tests/test_vectors.py", "Vectors.test_narrow_indices", "9f6d981fb7302c3259050d65"): "narrow index encoding assertions",
    ("tests/test_vectors.py", "Vectors.test_integer_lanes", "e4253acc89fde9288fc2cb45"): "integer lane semantics",
    ("tests/test_vectors.py", "Vectors.test_integer_lanes", "e2a878a0eb3fed9cf26f37b7"): "integer lane semantics",
    ("tests/test_vectors.py", "Vectors.test_integer_lanes", "c2e143c2117c4e1f52b93327"): "integer lane semantics",
    ("tests/test_vectors.py", "Vectors.test_four_lane_guard", "9c7612f331076c22834f667f"): "check missing lane guard",
    ("tests/test_vectors.py", "Vectors.test_dynamic_indices", "7df0ccfea709cb2a184f5ee5"): "dynamic lane index expectations",
    ("tests/test_vectors.py", "Vectors.test_division_lanes", "534f58be639145d5eecfbec8"): "division lane and poison expectations",
    ("tests/test_vectors.py", "Vectors.test_compress", "ec414a0f82fa479a53fa4b27"): "compress lane order assertions",
    ("tests/test_vectors.py", "Vectors.test_build_trunc", "12f669a05456e6bcc18b7010"): "fixed build trunc regression",
    ("tests/test_vectors.py", "Vectors.test_checked_feedback", "4c2a2ad042a534873f637ed6"): "explicit lane feedback witness and tamper controls",
    ("tests/test_vectors.py", "Vectors.test_checked_feedback", "b8a5f89015aeb55d0c495f7b"): "explicit lane feedback witness and tamper controls",
    ("tests/test_vectors.py", "Vectors.test_checked_feedback", "522e78626189f529c2f717c4"): "explicit lane feedback witness and tamper controls",
    ("tests/test_vectors.py", "Vectors.test_checked_feedback", "992ad5a5c3c7640ff054589e"): "explicit lane feedback witness and tamper controls",
    ("tests/test_vectors.py", "Vectors.test_checked_feedback", "88b3f5a2fc03bfd67e0e6198"): "explicit lane feedback witness and tamper controls",
    ("tests/test_vectors.py", "Vectors.test_checked_feedback", "7e5a7a221cf762315536dfe9"): "explicit lane feedback witness and tamper controls",
    ("tests/test_vectors.py", "Vectors.test_checked_feedback", "665ba6b7642fe29df10f3ab8"): "explicit lane feedback witness and tamper controls",
    ("tests/test_vectors.py", "Vectors.test_synthesis", "c846b46784bdfbecffef54e9"): "fixed counterexample to the unguarded vector rule",
    ("tests/test_vectors.py", "Vectors.test_synthesis", "0bb6b261ca9882c95539f088"): "fixed counterexample to the unguarded vector rule",
    ("tests/test_vectors.py", "Vectors.test_four_lane_synthesis", "fb5b1a41642fa01dc56d5490"): "four lane missing guard counterexample",
    ("tests/test_vectors.py", "Vectors.test_compress", "f16c09dfaef16420beb40193"): "compress lane order assertions",
    ("tests/test_vectors.py", "Vectors.test_regroup", "3da457bb6a76cdea714b77b1"): "fixed regroup regression",
    ("tests/test_vectors.py", "Vectors.test_regroup", "f10ceeba75c21a5d9bb58d15"): "fixed regroup regression",
    ("tests/test_vectors.py", "Vectors.test_compare_lanes", "c846b46784bdfbecffef54e9"): "fixed compare lanes regression",
    ("tests/test_vectors.py", "Vectors.test_swapped_overflow_flag", "ec0e4bb0697c9f6f48060a08"): "swapped flag negative control",
    ("tests/test_widths.py", "", "84fb464382f20134737ffd26"): "byte semantics of the width contract",
    ("tests/test_widths.py", "Widths.test_the_verdicts_agree_with_langref", "6fc69050890e31b146d7f9bb"): "byte semantics of the width contract",
    ("tests/test_worker.py", "check_jobs", "5936b2b76f8e4fd97d4a6358"): "decode check_jobs fixtures from separately checked callers into individual assignments",
    ("tests/test_worker.py", "check_jobs", "8b6c7207f932525081e228ae"): "decode check_jobs fixtures from separately checked callers into individual assignments",
    ("tests/test_worker.py", "exchange", "f977d9379235afc95ed6dc67"): "forward checked test requests and bind each explicit eval row in the framed exchange",
    ("tests/test_worker.py", "exchange", "4f34935b6d0377a3d36400fa"): "forward checked test requests and bind each explicit eval row in the framed exchange",
    ("tests/test_worker.py", "call", "1f29547fcb3677f52657cfe5"): "frame the method and items from separately checked call sites",
    ("tests/test_worker.py", "evaluate", "369815f288ccba203bac2ba3"): "one explicit test_worker.evaluate row from a checked caller",
    ("tests/test_worker.py", "evaluations", "5178ac7c506bd1dd95755426"): "frame assignments from separately checked evaluations callers",
    ("tests/test_worker.py", "Protocol.test_catalog", "73d978347e2bc8cd26888649"): "worker protocol fixture for catalog",
    ("tests/test_worker.py", "Protocol.test_known_bits", "3b5dcd8e2283354e8830df06"): "worker protocol fixture for known bits",
    ("tests/test_worker.py", "Protocol.test_weak", "71b979422ab852a2775ddcec"): "worker protocol fixture for weak",
    ("tests/test_worker.py", "Protocol.test_weak", "9eb9eecdb23acdc7fa3b15dd"): "worker protocol fixture for weak",
    ("tests/test_worker.py", "Protocol.test_replay_checks_the_recorded_witness", "068bfe1561731a7c15a53b40"): "worker protocol fixture for replay checks the recorded witness",
    ("tests/test_worker.py", "Protocol.test_replay_checks_the_recorded_witness", "6e19efba88870a89859f0868"): "worker protocol fixture for replay checks the recorded witness",
    ("tests/test_worker.py", "Protocol.test_replay_checks_the_recorded_witness", "c0dc54a66d002d79a5e81bc6"): "worker protocol fixture for replay checks the recorded witness",
    ("tests/test_worker.py", "Protocol.test_replay_checks_the_recorded_witness", "99d08755e393d776309a27e3"): "worker protocol fixture for replay checks the recorded witness",
    ("tests/test_worker.py", "Protocol.test_replay_checks_the_recorded_witness", "eb986e41ba6fb7e971871c39"): "worker protocol fixture for replay checks the recorded witness",
    ("tests/test_worker.py", "Protocol.test_kernel_rejects_false_feedback_even_if_worker_agrees", "1015aeb265bbfccb1c1a1750"): "worker protocol fixture for kernel rejects false feedback even if worker agrees",
    ("tests/test_worker.py", "Protocol.test_kernel_rejects_false_feedback_even_if_worker_agrees", "7cc5b97f786bb6c0965f45bb"): "worker protocol fixture for kernel rejects false feedback even if worker agrees",
    ("tests/test_worker.py", "Protocol.test_kernel_rejects_false_feedback_even_if_worker_agrees", "b45e92bf0dd8e876ae844dde"): "worker protocol fixture for kernel rejects false feedback even if worker agrees",
    ("tests/test_worker.py", "Protocol.test_kernel_checks_every_reported_output", "9a56e8b963acf7f59628d2f4"): "worker protocol fixture for kernel checks every reported output",
    ("tests/test_worker.py", "Protocol.test_kernel_checks_every_reported_output", "885f7d716ac54cb4f14639e0"): "worker protocol fixture for kernel checks every reported output",
    ("tests/test_worker.py", "Protocol.test_poison_and_masks", "9d44e94d7a59de945bd5d8e5"): "worker protocol fixture for poison and masks",
    ("tests/test_worker.py", "Protocol.test_poison_and_masks", "fa01f6c88db3454c1ef054c0"): "worker protocol fixture for poison and masks",
    ("tests/test_worker.py", "Protocol.test_malformed", "aea7ea3492e821b256d41d5c"): "worker protocol fixture for malformed",
    ("tests/test_worker.py", "Protocol.test_malformed", "bb9981b9df360f5ac9cc2f3e"): "worker protocol fixture for malformed",
    ("tests/test_worker.py", "Protocol.test_sext_inreg", "5687c21597cfae372c6ff180"): "worker protocol fixture for sext inreg",
    ("tests/test_worker.py", "Protocol.test_shift_amount_and_abs", "b20a36f7050eb5b9183c8d0e"): "worker protocol fixture for shift amount and abs",
    ("tests/test_worker.py", "Protocol.test_shift_amount_and_abs", "e1548c230ed698b15cf24dbc"): "worker protocol fixture for shift amount and abs",
    ("tests/test_worker.py", "Protocol.test_shift_guards", "d6a9ab09732848b8f86ea71b"): "worker protocol fixture for shift guards",
    ("tests/test_worker.py", "Protocol.test_shift_guards", "ba71ee04e9cdd01c17c7fd41"): "worker protocol fixture for shift guards",
    ("tests/test_worker.py", "Protocol.test_unsigned_minmax", "9efc19cae251a7da77335760"): "worker protocol fixture for unsigned minmax",
    ("tests/test_worker.py", "Protocol.test_float_conversions", "71f7232f9945d7578afc6eba"): "worker protocol fixture for float conversions",
    ("tests/test_worker.py", "Protocol.test_round_trips", "e61271754be104628fcd5ac9"): "worker protocol fixture for round trips",
    ("tests/test_worker.py", "Protocol.test_rounding", "bb1fe2c5407cb5200f16dcaa"): "worker protocol fixture for rounding",
    ("tests/test_worker.py", "Protocol.test_tamper", "f40fb7395a082ae852c685e6"): "worker protocol fixture for tamper",
    ("tests/test_worker.py", "Protocol.test_tamper", "b9f99bf9170b1710d6e1b3f3"): "worker protocol fixture for tamper",
    ("tests/test_worker.py", "Protocol.test_tamper", "4391843375b709c5d61e2676"): "worker protocol fixture for tamper",
    ("tests/test_worker.py", "Protocol.test_evaluation_response.evaluate", "87b3aa4a7be3823d2aa0da83"): "worker protocol fixture for evaluation response evaluate",
    ("tests/test_worker.py", "Protocol.test_evaluation_response", "9ea5cb9b3c6c63c2b1140800"): "worker protocol fixture for evaluation response",
    ("tests/test_worker.py", "Protocol.test_evaluation_response", "1f9a9206af003bdce3cff325"): "worker protocol fixture for evaluation response",
    ("tests/test_worker.py", "Protocol.test_evaluation_response", "04439110f1440d657cda4e4f"): "worker protocol fixture for evaluation response",
    ("tests/test_worker.py", "Protocol.test_frames", "a6ccebfbb385f479d0a8435b"): "worker protocol fixture for frames",
    ("tests/test_worker.py", "Protocol.test_frames", "c530a26cf27c6ca202d7085f"): "worker protocol fixture for frames",
    ("tests/vector_passes.py", "lanes", "223f0b8b21c95249e4b4511c"): "vector pass reference observation",
    ("tests/verdicts.py", "commands", "7f48a27cc9a6ec27fcdbadb3"): "replay of the recorded certificate",
    ("tests/verdicts.py", "read", "0a5d22edf55d1de19f02f8a4"): "replay of the recorded certificate",
    ("tests/verdicts.py", "read", "a048bf5fab33850c2ca2868e"): "replay of the recorded certificate",
    ("tests/verdicts.py", "read", "5ff26c2fc08a154e43a3b32a"): "replay of the recorded certificate",
    ("tests/verdicts.py", "record", "80a7849f69e082c3c5a7453a"): "args.replay selects strict replay of fixed product commands, with no search",
    ("tests/verdicts.py", "main", "ce12d964e9e947d0f964840f"): "test command and replay dispatch",
}


class Sites:
    def __init__(self, filename, report, details=False, launchers=None):
        self.launchers = launchers
        self.filename = filename
        self.report = report
        self.matched = {}
        self.details = details
        self.current = defaultdict(set)

    def check(self, scope, statement, line, reason, column=0):
        digest = hashlib.sha256(statement.encode()).hexdigest()[:24]
        key = self.filename, scope, digest
        if self.details:
            self.current[scope].add(statement)
        if not EXCEPTIONS.get(key):
            detail = f"\n{statement}" if self.details else ""
            self.report(line, f"{reason} in {scope or '<module>'} [{digest}]{detail}")
        elif self.matched.setdefault(key, (line, column)) != (line, column):
            self.report(line, f"ambiguous exception {key}")

    def finish(self):
        for key in EXCEPTIONS:
            if key[0] == self.filename and key not in self.matched:
                detail = ""
                if self.details:
                    current = self.current[key[1]]
                    detail = " " + EXCEPTIONS[key] + "\n"
                    detail += "\n".join(sorted(current)) if current else "<no remaining site in scope>"
                self.report(0, f"stale exception {key}{detail}")


# These worker queries have no execution path. Dynamic method names and
# references to the transport itself must still pass the sink check.
QUERIES = {"validate", "capabilities", "implies", "feasible", "wordSym", "wordSymKind"}
TRANSPORTS = {"call", "exchange", "issue", "replay", "check_refutations", "evaluate_for"}
DIRECT = {"eval", "evaluate", "evaluate_inputs", "execute", "simulate", "refines", "probe"}
ROW_FIELDS = {"rows", "samples"}
PARAMETERS = {
    "test_worker.check_jobs": "jobs", "test_worker.evaluations": "assignments",
    "test_worker.exchange": "requests", "test_worker.call": "items", "test_worker.evaluate": "row",
    "worker.call": "items", "worker.exchange": "requests", "worker.issue": "items",
    "worker.replay": "items", "worker.evaluate_for": "inputs",
    "mir.evaluate": "row", "proof.observe": "row", "proof.evaluate": "rows", "mir.evaluate_inputs": "bindings",
    "region_core.exec.run": "inputs", "region_program.check_refutation": "inputs",
    "region_choice.execute": "entry", "region_memory_search.executions": "entry",
}


def forbidden(name):
    if name.endswith(("region_memory_search.entries", "region_plan.draw", "region_float_search.special")):
        return True
    return bool(set(name.split(".")) & GENERATORS) or name.split(".")[-1] in ENTRIES


BATCH_METHODS = {"evalBatch", "verifyBatch", "evalFold", "evalPinnedFold", "evalIntrinsic"}
HASH_SOURCES = {"digest", "hexdigest", "hash", "time", "time_ns", "monotonic_ns", "perf_counter_ns"}


PROCESSES = {"subprocess.run", "subprocess.Popen", "subprocess.check_output", "subprocess.call",
             "subprocess.check_call", "os.system", "os.popen", "subprocess.getoutput", "subprocess.getstatusoutput",
             "asyncio.create_subprocess_exec", "asyncio.create_subprocess_shell", "os.posix_spawn", "os.posix_spawnp"}
PROCESSES.update("os." + family + suffix for family in ("exec", "spawn")
                 for suffix in ("l", "le", "lp", "lpe", "v", "ve", "vp", "vpe"))


# Resolved declarations that build instructions, formulas and certificates,
# or dispatch commands without accepting operand assignments. An unqualified
# spelling, an unrelated receiver or a shadowed import is still a sink.
STRUCTURAL = {
    "sqlite3.Connection.execute", "sqlite3.Cursor.execute",
    "float_flags.Expansion.step", "tests.float_verdicts.Forged.step", "tests.pointer_cases.step",
    "region_context.Facts.step", "region_convert.bfloat_steps.step", "region_memory.frame_values.step",
    "region_memory_search.Planner.block.proposals.step", "region_plan.Window.search.step",
    "region_facts.Expressions.run", "region_weave_search.Chunk.run", "region_plan.Terms.refines",
    "region_core.relations.refines", "region_choice.refines", "symbolic_ops.traps", "symbolic_float.execute",
    "region_core.discovery.relfind.Discovery.run", "region_core.binding.audit.Audit.run",
    "fact_implication.check.replay", "families.floats.call",
    "live_pr.run", "offline.run", "dominance.run", "archive_replay.run", "discover.run", "replay.run",
    "region-core.tests.test_conformance.Alignment.test_poison_is_local_to_a_loop_iteration.refines",
    "tests.test_families.Production.test_strict_replay_and_the_identity.replay",
    "tests.test_float_inventory.Rejected.test_evidence_that_lost_a_flag.replay",
    "tests.test_region_discovery.replay",
    "tests.test_region_report.replay", "tests.test_flags.replay", "tests.test_memory.replay",
    "tests.test_region_realign.run", "tests.run_groups.Runner.run", "unittest.TextTestRunner.run",
    "tests.test_library_cache.Fake.replay", "tests.test_forms.Production.replay",
    "tests.test_divisions.Production.test_evidence_about_another_division_is_rejected.step",
    "tests.test_fastmath.Import.test_the_checker_has_no_partner_for_an_undescribed_expression.step",
}


class Launchers:
    """Follow local and imported wrappers, regardless of definition order."""

    def __init__(self):
        self.callers = defaultdict(set)
        self.commands = []

    def check(self):
        seen = set(PROCESSES)
        pending = list(seen)
        while pending:
            for caller in self.callers[pending.pop()] - seen:
                seen.add(caller)
                pending.append(caller)
        methods = {name.rpartition(".")[2] for name in seen - PROCESSES}
        for target, unresolved, emit in self.commands:
            method = target.rpartition(".")[2]
            if target in seen or method in {"cli", "gmir"} or unresolved and method in methods:
                emit()


class Python(ast.NodeVisitor):
    def __init__(self, report, path, sites):
        self.report = report
        # Only the actual transports can forward their parameters.
        self.module = ""
        if path == "region-core/python/region_core/exec/__init__.py":
            self.module = "region_core.exec"
        elif path and Path(path).parent == Path("integration"):
            self.module = Path(path).stem
        elif path == "tests/test_worker.py":
            self.module = "test_worker"
        self.owner = ""
        if path and "/" in path:
            module = path.removeprefix("integration/").removeprefix("region-core/python/")
            self.owner = module.removesuffix(".py").removesuffix("/__init__").replace("/", ".")
        self.objects = {}
        self.parameters = {}
        self.scope = []
        self.sites = sites
        self.parent = self.statement = self.context = None
        self.function = ""
        self.origins = {}
        self.loops = 0
        self.evaluators = set().union(*EVALUATORS.values())
        self.names = {}
        self.locals = set()
        self.commands = set()
        self.tables = set()
        self.hashes = set()
        self.launchers = sites.launchers or Launchers()
        self.unit = Path(path).stem if path else ""

    def name(self, node):
        if isinstance(node, ast.Name):
            return self.names.get(node.id, node.id)
        if isinstance(node, ast.Attribute):
            return self.name(node.value) + "." + node.attr
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            return node.value
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            return self.name(node.left) + self.name(node.right)
        if isinstance(node, ast.Call):
            f = self.name(node.func).split(".")[-1]
            if f in ("globals", "vars") and not node.args:
                return "globals"
            if f == "getattr" and len(node.args) >= 2:
                return self.name(node.args[0]) + "." + self.name(node.args[1])
            if f in ("import_module", "__import__", "find_spec", "import_object"):
                if node.args:
                    return self.name(node.args[0])
                return next((self.name(k.value) for k in node.keywords if k.arg == "name"), "")
        if isinstance(node, ast.Subscript) and self.name(node.value) in ("sys.modules", "globals", "builtins"):
            return self.name(node.slice)
        return ""

    def object_type(self, node):
        if isinstance(node, ast.IfExp) and isinstance(node.orelse, ast.Constant) and node.orelse.value is None:
            return self.object_type(node.body)
        if isinstance(node, ast.Call):
            target = self.name(node.func)
            if target == "contextlib.closing" and node.args:
                return self.object_type(node.args[0])
            if (target == "sqlite3.connect" and self.external_name(node.func) == target and
                    any(v in {"sqlite3", target} for v in self.names.values())):
                return "sqlite3.Connection"
            if target.endswith(".cursor") and self.objects.get(target[:-7]) == "sqlite3.Connection":
                return "sqlite3.Cursor"
            if target and target.rpartition(".")[2][:1].isupper():
                if target in self.objects:
                    return self.objects[target]
                if self.external_name(node.func) and self.imported(target):
                    return target.removeprefix("integration.")
        return self.objects.get(self.name(node))

    def imported(self, name):
        return any(name == v or name.startswith(v + ".") for v in self.names.values())

    def structural(self, name, expr):
        method = name.rpartition(".")[2]
        if name in self.objects:
            return self.objects[name] in STRUCTURAL
        if isinstance(expr, ast.Attribute):
            owner = self.object_type(expr.value)
            if owner:
                return owner + "." + method in STRUCTURAL
        root = name.partition(".")[0]
        if root in self.locals or not self.imported(name):
            return False
        if self.owner.startswith("tests.") and (ROOT / "tests" / (root + ".py")).is_file():
            return "tests." + name in STRUCTURAL and not (ROOT / "integration" / (root + ".py")).exists()
        return name.removeprefix("integration.") in STRUCTURAL

    def sink(self, name, expr=None):
        module, _, last = name.rpartition(".")
        if last in {"run", "step", "replay", "refines", "execute", "call", "traps"} and self.structural(name, expr):
            return None
        if last in TRANSPORTS | DIRECT | BATCH_METHODS | {"check_jobs", "evaluations", "step", "traps"}:
            return last
        if module.rpartition(".")[2] == "explicit_semantics" and last in {"behaviors", "paths"}:
            return last
        if "." not in name:
            if last in self.evaluators and (last not in self.locals or last in EVALUATORS.get(self.module, ())):
                return last
        elif any((module == m or module.endswith("." + m)) and last in functions
                 for m, functions in EVALUATORS.items()):
            return last
        if (name in {"semantics.function", "Semantics.function"}
                or name.endswith(".Semantics.function")):
            return last
        if last == "run" and "." in name and module != "subprocess":
            return last
        if name.removeprefix("integration.") in {"region_memory.check_refutation", "opcheck.compare", "history.attempt", "history.run",
                                                 "vectors.feedback", "region_semantics.function"}:
            return last

    def external_name(self, func):
        # A parameter or local object can shadow a solver or evaluator.
        root = func
        while isinstance(root, ast.Attribute):
            root = root.value
        if not isinstance(root, ast.Name):
            return ""
        if root.id in self.locals:
            if root is func and (root.id in EVALUATORS.get(self.module, ()) or
                                 self.module == "worker" and root.id in TRANSPORTS):
                return self.module + "." + root.id
            return ""
        return self.name(func).removeprefix("integration.")

    def unstable_names(self, scope):
        # Check the whole scope before accepting even the first use. A later
        # write can reach an earlier call through a loop backedge. A binding
        # in a handler or another branch can supply a fallback on that path.
        bindings = Counter()
        unsafe = set()
        aliases = defaultdict(set)

        def evaluator(call):
            # A method spelling alone (e.g. mut.run) is enough to require
            # a sink check, but cannot guarantee read-only arguments.
            name = self.external_name(call.func)
            module, _, method = name.rpartition(".")
            if not module:
                return bool(self.sink(name))
            return (method in EVALUATORS.get(module, ()) or
                    module == "worker" and method in TRANSPORTS | BATCH_METHODS)

        def references(expr):
            # Observations returned by an evaluator do not alias its inputs.
            if isinstance(expr, ast.Call) and evaluator(expr):
                if self.external_name(expr.func).endswith("evaluate_for"):
                    for action in [*expr.args[2:], *(k.value for k in expr.keywords if k.arg == "action")]:
                        yield from references(action)
                return
            if isinstance(expr, ast.Name):
                yield expr.id
            for child in ast.iter_child_nodes(expr):
                yield from references(child)

        def assignment(targets, value):
            # A direct projection need not load any local name. Link all
            # bindings of the same value, including assignment expressions.
            bound = {part.target.id for part in ast.walk(value) if isinstance(part, ast.NamedExpr)}
            escapes = False
            for target in targets:
                for part in ast.walk(target):
                    if isinstance(part, ast.Name) and isinstance(part.ctx, ast.Store):
                        bound.add(part.id)
                    elif isinstance(part, (ast.Subscript, ast.Attribute)) and isinstance(part.ctx, ast.Store):
                        escapes = True
            sources = bound.union(references(value))
            for name in bound:
                aliases[name].update(sources - {name})
            if escapes:
                unsafe.update(sources)

        for node in ast.walk(scope):
            if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
                bindings[node.id] += 1
            elif isinstance(node, ast.arg):
                bindings[node.arg] += 1
            elif isinstance(node, ast.alias):
                bindings[node.asname or node.name.split(".")[0]] += 1
            elif isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar, ast.FunctionDef,
                                   ast.AsyncFunctionDef, ast.ClassDef)) and node.name:
                bindings[node.name] += 1
                if isinstance(node, ast.ClassDef):
                    unsafe.update(references(node))
                if node is not scope and isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    # A closure can hand the row to a mutator in this scope.
                    for part in ast.walk(node):
                        if isinstance(part, ast.Return) and part.value:
                            unsafe.update(references(part.value))
            elif isinstance(node, ast.MatchMapping) and node.rest:
                bindings[node.rest] += 1
            elif isinstance(node, (ast.Global, ast.Nonlocal)):
                unsafe.update(node.names)
            elif isinstance(node, ast.arguments):
                for default in [*node.defaults, *node.kw_defaults]:
                    if default is not None:
                        unsafe.update(references(default))
            elif isinstance(node, (ast.Yield, ast.YieldFrom, ast.AugAssign)) and node.value:
                unsafe.update(references(node.value))
            elif isinstance(node, (ast.Attribute, ast.Subscript)) and not isinstance(node.ctx, ast.Load):
                unsafe.update(references(node.value))
            elif isinstance(node, ast.Call):
                if not isinstance(node.func, ast.Attribute) or node.func.attr not in {"get", "keys", "items", "values"}:
                    unsafe.update(references(node.func))
                if not evaluator(node) and self.external_name(node.func) not in {"len", "type", "isinstance", "dict"}:
                    for arg in [*node.args, *node.keywords]:
                        unsafe.update(references(arg))
            elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)) and node.value:
                assignment(node.targets if isinstance(node, ast.Assign) else [node.target], node.value)
            elif isinstance(node, (ast.For, ast.AsyncFor, ast.comprehension)):
                assignment([node.target], node.iter)
            elif isinstance(node, ast.Match):
                for case in node.cases:
                    for part in ast.walk(case.pattern):
                        if isinstance(part, (ast.MatchAs, ast.MatchStar)) and part.name:
                            aliases[part.name].update(references(node.subject))
                        if isinstance(part, ast.MatchMapping) and part.rest:
                            aliases[part.rest].update(references(node.subject))

        # Mutation through a second name can also change the original row
        # or the reply from which it was projected.
        unsafe.update(name for name, count in bindings.items() if count != 1)
        pending = list(unsafe)
        while pending:
            for name in aliases.get(pending.pop(), ()):
                if name not in unsafe:
                    unsafe.add(name)
                    pending.append(name)
        return unsafe

    def origin(self, node):
        # Keep only direct, unmodified projections. A solver call elsewhere
        # in the function, a variable named model or a purpose label is not
        # provenance for an independently constructed value.
        if isinstance(node, ast.Name) and node.id in self.origins:
            # Wait until the first projection so local imports have been
            # resolved, and skip scopes that never forward a concrete input.
            if self.unstable is None:
                self.unstable = self.unstable_names(self.scope_node)
            if node.id not in self.unstable:
                return self.origins[node.id]
        if isinstance(node, ast.Call):
            name = self.external_name(node.func)
            if name in {"symbolic." + f for f in SOLVERS}:
                return "model"
            if name in {"worker.call", "call"} and node.args and self.literal(node.args[0]) == "implies":
                return "replies"
            if self.function == "proof.decode_certificate" and name == "parse" and (
                    ast.unparse(node) == "parse(data.decode())"):
                return "package"
        if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant):
            base = self.origin(node.value)
            key = node.slice.value
            if base == "replies" and type(key) is int:
                return "reply"
            return {("model", "inputs"): "input", ("model", "witness"): "input",
                    ("reply", "value"): "input", ("package", "body"): "body",
                    ("body", "proof"): "certificate", ("certificate", "witness"): "input"}.get((base, key))

    def rows_ok(self, node, *, executing=False):
        if isinstance(node, (ast.List, ast.Tuple)):
            return (not node.elts and not (executing and self.loops)) or len(node.elts) == 1 and self.origin(node.elts[0]) == "input"
        return self.origin(node) == "input"

    @staticmethod
    def literal(node):
        return node.value if isinstance(node, ast.Constant) else None

    def batch_ok(self, node):
        if self.rows_ok(node, executing=True):
            return True
        if not isinstance(node, (ast.List, ast.Tuple)):
            return False
        for item in node.elts:
            if isinstance(item, ast.Dict):
                fields = [(self.literal(k), v) for k, v in zip(item.keys, item.values)]
            elif isinstance(item, ast.Call) and self.name(item.func) == "dict" and not item.args:
                fields = [(kw.arg, kw.value) for kw in item.keywords]
            else:
                return False
            rows = [v for k, v in fields if k in ROW_FIELDS]
            if len(rows) != 1 or not self.rows_ok(rows[0], executing=True) or any(
                    not k or k == "witness" for k, _ in fields):
                return False
        return True

    def call_ok(self, name, node):
        args = node.args
        kw = {k.arg: k.value for k in node.keywords}
        if None in kw or any(isinstance(a, ast.Starred) for a in args):
            return False
        if name == "check_jobs":
            return self.batch_ok(args[0] if args else kw.get("jobs"))
        if name == "evaluations":
            return self.rows_ok(args[1] if len(args) > 1 else kw.get("assignments"), executing=True)
        if name == "call":
            method = self.literal(args[0] if args else kw.get("method"))
            if method == "eval":
                items = args[1] if len(args) > 1 else kw.get("items")
                if isinstance(items, ast.List) and len(items.elts) == 1:
                    item = items.elts[0]
                    if isinstance(item, ast.Call) and self.name(item.func) == "dict" and not item.args:
                        fields = {k.arg: k.value for k in item.keywords}
                        return fields.keys() <= {"dag", "inputs", "purpose"} and self.origin(fields.get("inputs")) == "input"
                return False
            return method in QUERIES or self.batch_ok(args[1] if len(args) > 1 else kw.get("items"))
        if name in {"issue", "replay"}:
            return self.batch_ok(args[0] if args else kw.get("items"))
        if name == "exchange":
            requests = args[0] if args else kw.get("requests")
            if isinstance(requests, (ast.Tuple, ast.List)):
                return all(isinstance(r, (ast.Tuple, ast.List)) and len(r.elts) == 2 and
                           (self.literal(r.elts[0]) in QUERIES or self.batch_ok(r.elts[1])) for r in requests.elts)
            return self.origin(requests) == "input"
        if name in BATCH_METHODS:
            return self.batch_ok(args[0] if args else kw.get("items"))
        if name in {"evaluate", "evaluate_for", "evaluate_inputs", "run", "check_refutation",
                    "execute", "executions", "behaviors", "paths", "refutation"}:
            position = {"evaluate_inputs": 3, "execute": 2, "refutation": 2}.get(name, 1)
            rows = [v for k, v in kw.items() if k in ROW_FIELDS | {"inputs", "bindings", "entry", "row"}]
            if len(args) > position:
                rows.append(args[position])
            return len(rows) == 1 and self.rows_ok(rows[0], executing=True)
        return False

    def site(self, reason):
        # Distinguish identical calls under different context managers
        # (for example, timeout and corrupt-certificate regressions).
        statement = ast.unparse(self.statement)
        if isinstance(self.context, (ast.With, ast.AsyncWith)):
            statement = "with " + ", ".join(map(ast.unparse, self.context.items)) + ": " + statement
        # A data field, certificate step or transport can get its input
        # earlier in the function. Pin that context for the whole statement.
        if (self.module and self.function and ("check_refutation(" in statement or "'check-model'" in statement)
                or self.scope and (reason == "CLI eval" or "test_worker." in reason or "explicit_semantics." in reason or
                                   reason == "evaluator reference step" or "rows=rows" in statement or
                                   self.module == "test_worker" or reason.startswith("unbound evaluator check_jobs") or
                                   any(isinstance(n, ast.Name) and (self.name(n).startswith("test_worker.") or
                                       isinstance(n.ctx, ast.Load) and n.id in {"sample", "samples"})
                                       for n in ast.walk(self.statement)) or
                                   self.owner == "tests.test_generic" and "evaluate(" in statement)):
            statement = ast.unparse(self.scope_node) + "\n" + statement
        self.sites.check(".".join(self.scope), statement, self.statement.lineno, reason, self.statement.col_offset)

    def visit(self, node):
        parent, statement, context = self.parent, self.statement, self.context
        self.parent = node
        if isinstance(node, ast.stmt):
            self.statement, self.context = node, parent
        if isinstance(node, (ast.Name, ast.Attribute, ast.Subscript, ast.Call)):
            if isinstance(node, ast.Call) or isinstance(node.ctx, ast.Load):
                name = self.name(node)
                if forbidden(name) or isinstance(node, ast.Name) and forbidden(node.id):
                    self.site("forbidden load " + name)
                callee = isinstance(parent, ast.Call) and parent.func is node
                local = (isinstance(node, ast.Name) and node.id in self.locals and node.id not in self.names
                         and node.id not in EVALUATORS.get(self.module, ())
                         and not (self.module == "worker" and node.id in TRANSPORTS))
                data = (isinstance(parent, ast.Attribute) and parent.value is node and
                        name in {"traps", "region_traps.traps", "self.run", "x.call"})
                if not callee and not local and not data and self.sink(name, node):
                    self.site("evaluator reference " + name)
        super().visit(node)
        self.parent, self.statement, self.context = parent, statement, context

    def visit_If(self, node):
        # An assignment on only one path cannot confer provenance on
        # another path. Retain just the origins common to both branches.
        self.visit(node.test)
        before = self.origins.copy()
        objects = self.objects.copy()
        for stmt in node.body:
            self.visit(stmt)
        yes, self.origins = self.origins, before
        branch, self.objects = self.objects, objects
        for stmt in node.orelse:
            self.visit(stmt)
        self.origins = {k: v for k, v in self.origins.items() if yes.get(k) == v}
        self.objects = {k: v for k, v in self.objects.items() if branch.get(k) == v}

    def collect_locals(self, scope):
        # A later assignment shadows the evaluator throughout the scope.
        pending = list(ast.iter_child_nodes(scope))
        while pending:
            node = pending.pop()
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
                if not isinstance(node, ast.Lambda):
                    self.locals.add(node.name)
                continue
            if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
                self.locals.add(node.id)
            elif isinstance(node, ast.arg):
                self.locals.add(node.arg)
            elif isinstance(node, ast.ExceptHandler) and node.name:
                self.locals.add(node.name)
            pending.extend(ast.iter_child_nodes(node))

    def visit_Lambda(self, node):
        nested = copy(self)
        nested.origins = self.origins.copy()
        nested.locals = self.locals.copy()
        nested.names = self.names.copy()
        nested.objects = self.objects.copy()
        nested.collect_locals(node)
        for arg in [*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs]:
            nested.origins.pop(arg.arg, None)
            nested.names.pop(arg.arg, None)
            nested.objects.pop(arg.arg, None)
            nested.locals.add(arg.arg)
        nested.generic_visit(node)

    def visit_withitem(self, node):
        self.generic_visit(node)
        if node.optional_vars:
            self.invalidate(node.optional_vars)
            if owner := self.object_type(node.context_expr):
                self.objects[self.name(node.optional_vars)] = owner

    def visit_Module(self, node):
        for stmt in node.body:
            if isinstance(stmt, (ast.ImportFrom, ast.Import)):
                self.visit(stmt)
        definitions = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
        self.locals.update(stmt.name for stmt in node.body if isinstance(stmt, definitions)
                           and stmt.name not in EVALUATORS.get(self.module, ()))
        self.collect_locals(node)
        for stmt in node.body:
            if isinstance(stmt, definitions):
                self.objects[stmt.name] = self.owner + "." + stmt.name
        self.parameters = self.first_parameters(node)
        self.scope_node, self.unstable = node, None
        for stmt in node.body:
            if not isinstance(stmt, (ast.ImportFrom, ast.Import, *definitions)):
                self.visit(stmt)
        for stmt in node.body:
            if isinstance(stmt, definitions):
                self.visit(stmt)

    def first_parameters(self, scope):
        """Resolve local callbacks and database handles forwarded by sibling functions."""
        functions = {n.name: n for n in scope.body if isinstance(n, ast.FunctionDef)}
        needed = {name for name, f in functions.items() if f.args.args and f.args.args[0].arg in {"db", "step"}}
        if not needed:
            return {}
        calls = defaultdict(list)
        for caller, f in functions.items():
            bindings = defaultdict(list)
            handles = set()
            for n in ast.walk(f):
                if isinstance(n, ast.FunctionDef) and n is not f:
                    bindings[n.name].append(self.function + "." + caller + "." + n.name)
                elif isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store) and n not in handles:
                    bindings[n.id].append(None)
                elif isinstance(n, ast.withitem) and isinstance(n.optional_vars, ast.Name):
                    bindings[n.optional_vars.id].append(self.object_type(n.context_expr))
                    handles.add(n.optional_vars)
            for n in ast.walk(f):
                if not isinstance(n, ast.Call) or self.name(n.func) not in needed:
                    continue
                arg = self.name(n.args[0]) if n.args else ""
                values = bindings[arg]
                if len(values) == 1:
                    value = values[0]
                elif not values and caller in needed and f.args.args[0].arg == arg:
                    value = caller
                else:
                    value = None
                calls[self.name(n.func)].append(value)
        resolved = {}
        while True:
            before = len(resolved)
            for name, actuals in calls.items():
                types = {resolved.get(a) if a in needed else a for a in actuals}
                if len(types) == 1 and None not in types:
                    resolved[name] = types.pop()
            if len(resolved) == before:
                return resolved

    def visit_FunctionDef(self, node):
        if node.name in ENTRIES:
            self.report(node.lineno, "forbidden definition " + node.name)
        nested = copy(self)
        for field, value in vars(self).items():
            if isinstance(value, (set, dict)):
                setattr(nested, field, value.copy())
        nested.scope = [*self.scope, node.name]
        nested.function = self.owner + "." + ".".join(nested.scope)
        for child in node.body:
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                nested.objects[child.name] = nested.function + "." + child.name
        if isinstance(node, ast.ClassDef):
            nested.objects["self"] = nested.function
            for init in node.body:
                if isinstance(init, ast.FunctionDef) and init.name in {"__init__", "setUp"}:
                    for stmt in init.body:
                        if not isinstance(stmt, ast.Assign):
                            continue
                        for target, value in self.pairs(stmt.targets[0], stmt.value):
                            field = self.name(target)
                            if field.startswith("self.") and (owner := self.object_type(value)):
                                nested.objects[field] = owner
            if self.owner.startswith("tests.") and "step" not in nested.objects and any(
                    self.name(base) == "float_verdicts.Forged" for base in node.bases):
                nested.objects["self.step"] = "tests.float_verdicts.Forged.step"
        nested.origins = {}
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for arg in [*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs]:
                nested.names.pop(arg.arg, None)
                if arg.arg != "self":
                    nested.objects.pop(arg.arg, None)
                nested.locals.add(arg.arg)
                if self.module and not self.scope and arg.arg == PARAMETERS.get(self.module + "." + node.name):
                    nested.origins[arg.arg] = "input"
        self.locals.add(node.name)
        nested.collect_locals(node)
        if isinstance(node, ast.FunctionDef) and node.name in self.parameters:
            nested.objects[node.args.args[0].arg] = self.parameters[node.name]
        nested.parameters = nested.first_parameters(node)
        nested.scope_node, nested.unstable = node, None
        nested.generic_visit(node)

    visit_ClassDef = visit_AsyncFunctionDef = visit_FunctionDef

    def visit_Import(self, node):
        prefix = node.module + "." if isinstance(node, ast.ImportFrom) and node.module else ""
        if isinstance(node, ast.ImportFrom) and node.level == 1 and self.sites.filename:
            package = self.owner if self.sites.filename.endswith("/__init__.py") else self.owner.rpartition(".")[0]
            prefix = package + "." + prefix
        for a in node.names:
            full = prefix + a.name
            self.names[a.asname or a.name] = full
            if forbidden(full):
                self.report(node.lineno, full)

    visit_ImportFrom = visit_Import

    def generic_visit(self, node):
        if isinstance(node, ast.keyword) and node.arg in ROW_FIELDS and not self.rows_ok(node.value):
            self.site("unbound " + node.arg)
        if isinstance(node, ast.Dict):
            for key, value in zip(node.keys, node.values):
                if self.name(key) in ROW_FIELDS and not self.rows_ok(value):
                    self.site("unbound " + self.name(key))
        super().generic_visit(node)

    def cli_eval(self, expr):
        return any(isinstance(part, ast.Name) and part.id in self.commands or
                   isinstance(part, ast.Constant) and isinstance(part.value, str) and
                   re.search(r"(?:^|\s)eval(?:$|\s)", part.value) for part in ast.walk(expr))

    def visit_Call(self, node):
        name = self.name(node.func)
        last = name.split(".")[-1]
        # Framed worker requests have their own method and row checks.
        worker = name.removeprefix("integration.").rpartition(".")[0] or self.module
        if name and not (worker in {"worker", "test_worker"} and last in TRANSPORTS):
            if name in PROCESSES:
                target = name
                args = node.args[:1] if name.startswith("subprocess.") else node.args
                commands = [*args, *(k.value for k in node.keywords if k.arg in {"args", "cmd", "argv", "command"})]
            else:
                parts = name.split(".")
                unit = parts[-2] if len(parts) > 1 and parts[-2] not in {"self", "cls"} else self.unit
                target = unit + "." + last
                commands = [*node.args, *(k.value for k in node.keywords)]
            if self.scope:
                self.launchers.callers[target].add(self.unit + "." + self.scope[-1])
            if any(self.cli_eval(command) for command in commands):
                # Save the enclosing statement before the visitor moves on.
                visitor = copy(self)
                # Follow aliases of an eval command through a launcher method.
                unresolved = (isinstance(node.func, ast.Attribute) and name.partition(".")[0] not in self.names and
                              any(isinstance(arg, ast.Name) and arg.id in self.commands or
                                  any(self.literal(part) == "eval" for part in ast.walk(arg)) for arg in commands))
                self.launchers.commands.append((target, unresolved, lambda: visitor.site("CLI eval")))
        if sink := self.sink(name, node.func):
            if not self.call_ok(sink, node):
                self.site("unbound evaluator " + name)
        if last in {"crc32", "adler32"} or last == "hash" and self.loops:
            self.report(node.lineno, name)
        if last in ("import_module", "__import__", "find_spec", "import_object", "getattr") and forbidden(self.name(node)):
            self.report(node.lineno, self.name(node))
        if last in ("open", "Path") and node.args and self.name(node.args[0]) in ("/dev/random", "/dev/urandom"):
            self.report(node.lineno, "entropy device")
        if last == "product" and any(self.table(x) or isinstance(x, ast.Call) and self.name(x.func) == "range"
                                     for x in node.args):
            self.report(node.lineno, "Cartesian input table")
        if last in ("int", "from_bytes", "unpack") and self.has_digest(node):
            self.site("hash-derived value")
        if last in ("exec", "eval") and node.args and isinstance(node.args[0], ast.Constant):
            source = node.args[0].value
            if isinstance(source, str):
                python_source(source, lambda _, reason: self.report(node.lineno, reason), None)
        self.generic_visit(node)

    def has_digest(self, node):
        return any(isinstance(x, ast.Name) and x.id in self.hashes or
                   isinstance(x, ast.Call) and self.name(x.func).split(".")[-1] in HASH_SOURCES
                   for x in ast.walk(node))

    def visit_Subscript(self, node):
        if forbidden(self.name(node)):
            self.report(node.lineno, self.name(node))
        if (isinstance(node.slice, (ast.Constant, ast.Name)) and
                not (isinstance(node.slice, ast.Constant) and type(node.slice.value) is str)
                and self.has_digest(node.value)):
            self.report(node.lineno, "hash-derived byte")
        self.generic_visit(node)

    def table(self, node):
        if isinstance(node, ast.Name):
            return node.id in self.tables
        if isinstance(node, ast.Call) and self.name(node.func) in ("tuple", "list", "set", "sorted", "iter") and node.args:
            return self.table(node.args[0])
        if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
            if len(node.elts) >= 2 and all(isinstance(x, (ast.List, ast.Tuple)) and
                    all(isinstance(v, ast.UnaryOp) or isinstance(v, ast.Constant) and type(v.value) is int for v in x.elts) for x in node.elts):
                return True
            terms = {ast.unparse(v) for v in node.elts}
            if any(x + " - 1" in terms and x + " + 1" in terms for x in terms):
                return True
        return (isinstance(node, (ast.List, ast.Tuple, ast.Set)) and len(node.elts) >= 2 and
                all(isinstance(v, (ast.UnaryOp, ast.BinOp)) or
                    isinstance(v, ast.Constant) and type(v.value) is int for v in node.elts))

    def invalidate(self, target):
        if isinstance(target, ast.Name):
            self.locals.add(target.id)
            self.origins.pop(target.id, None)
            self.names.pop(target.id, None)
            self.objects.pop(target.id, None)
            for key in list(self.objects):
                if key.startswith(target.id + "."):
                    del self.objects[key]
        elif isinstance(target, (ast.Subscript, ast.Attribute)):
            if self.origin(target.value):
                self.origins.clear()
            if isinstance(target, ast.Attribute):
                self.objects.pop(self.name(target), None)
            # Writing a field does not rebind the receiver.
            if not isinstance(target.value, ast.Name):
                self.invalidate(target.value)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for item in target.elts:
                self.invalidate(item)

    @staticmethod
    def pairs(target, value):
        if isinstance(target, ast.Tuple) and isinstance(value, ast.Tuple):
            return zip(target.elts, value.elts)
        return [(target, value)]

    def visit_Assign(self, node):
        self.generic_visit(node)
        if node.value is None:
            return
        origin = self.origin(node.value)
        name = self.name(node.value)
        for target in node.targets if isinstance(node, ast.Assign) else [node.target]:
            self.invalidate(target)
            for key, value in self.pairs(target, node.value):
                if isinstance(key, ast.Name) and (owner := self.object_type(value)):
                    self.objects[key.id] = owner
            if isinstance(target, ast.Subscript) and self.name(target.slice) in ROW_FIELDS and not self.rows_ok(node.value):
                self.site("unbound " + self.name(target.slice))
            if isinstance(target, ast.Name):
                key = target.id
                if self.cli_eval(node.value):
                    self.commands.add(key)
                if name:
                    self.names[key] = name
                if origin:
                    self.origins[key] = origin
                if isinstance(node.value, ast.BinOp) and isinstance(node.value.op, (ast.Mod, ast.BitAnd)):
                    step = node.value.left
                    if isinstance(step, ast.BinOp) and isinstance(step.op, (ast.Add, ast.Sub)) and any(
                            isinstance(x, ast.Name) and x.id == key for x in ast.walk(step)):
                        self.report(node.lineno, "modular recurrence")
                if self.table(node.value):
                    self.tables.add(key)
                    if re.search(r"trial|sample|corner|boundar|probe|edge_values|test_inputs|test_values|candidate_values|^(?:values|points|seeds|bank|edges|inputs)$", key, re.I):
                        self.report(node.lineno, "fixed trial table")
                if (isinstance(node.value, ast.Call) and self.name(node.value.func).split(".")[-1] in HASH_SOURCES
                        or isinstance(node.value, (ast.Name, ast.Subscript)) and self.has_digest(node.value)):
                    self.hashes.add(key)

    visit_AnnAssign = visit_NamedExpr = visit_Assign

    def digest_sequence(self, node):
        # A digest inside a record does not make iteration over its fields
        # a stream of digest bytes.
        return (isinstance(node, ast.Name) and node.id in self.hashes or
                isinstance(node, ast.Call) and self.name(node.func).split(".")[-1] in HASH_SOURCES)

    def visit_For(self, node):
        if self.digest_sequence(node.iter):
            self.report(node.iter.lineno, "hash-derived sequence")
        if self.table(node.iter):
            if isinstance(node.target, ast.Name) and node.target.id in (
                    "x", "value", "input", "point", "seed", "trial", "candidate"):
                self.report(node.iter.lineno, "fixed input loop")
            # A loop over type widths or lane counts is structural. Check the
            # data positions of concrete calls, not the enclosing loop alone.
            targets = {a.id for a in ast.walk(node.target) if isinstance(a, ast.Name)}
            for part in ast.walk(node):
                if not isinstance(part, ast.Call):
                    continue
                args = [*part.args, *(kw.value for kw in part.keywords)]
                if not isinstance(node.target, ast.Name):
                    args = [value for arg in args for value in ast.walk(arg)]
                if not any(isinstance(a, ast.Name) and a.id in targets for a in args):
                    continue
                if re.search(
                        r"(?:^|\.)(?:probe|check|try_\w+|eval\w*|check_input|execute|run|run_one|refines|simulate|test_value)$",
                        self.name(part.func)):
                    self.report(node.iter.lineno, "fixed input sweep")
                    break
        self.visit(node.iter)
        self.invalidate(node.target)
        self.visit_loop(node)

    visit_AsyncFor = visit_For

    def visit_loop(self, node):
        # A model computed outside a loop cannot authorize evaluations
        # of a succession of different programs inside it.
        self.origins.clear()
        self.loops += 1
        if isinstance(node, ast.While):
            self.visit(node.test)
        for stmt in node.body:
            self.visit(stmt)
        self.loops -= 1
        self.origins.clear()
        for stmt in node.orelse:
            self.visit(stmt)

    visit_While = visit_loop

    def visit_ListComp(self, node):
        before, self.origins = self.origins, {}
        for loop in node.generators:
            self.invalidate(loop.target)
            if self.digest_sequence(loop.iter):
                self.report(loop.iter.lineno, "hash-derived sequence")
        self.loops += 1
        self.generic_visit(node)
        self.loops -= 1
        self.origins = before

    visit_GeneratorExp = visit_SetComp = visit_DictComp = visit_ListComp

    def visit_BinOp(self, node):
        if isinstance(node.op, (ast.Mod, ast.BitAnd, ast.RShift)) and self.has_digest(node.left):
            self.site("hash-derived value")
        if isinstance(node.op, (ast.Mod, ast.BitAnd)) and isinstance(node.left, ast.BinOp):
            if (isinstance(node.left.op, ast.Add) and any(isinstance(x, ast.Mult) for x in ast.walk(node.left))
                    and (self.loops or self.scope and self.scope[-1] in {"step", "gen", "next", "__next__"})
                    or any(isinstance(x, ast.BinOp) and isinstance(x.op, ast.Mult) and
                           any(isinstance(v, ast.Constant) and type(v.value) is int and v.value >= 16807
                               for v in (x.left, x.right)) for x in ast.walk(node.left))):
                self.site("linear congruential generator")
        if isinstance(node.op, ast.BitXor) and isinstance(node.right, ast.BinOp) and isinstance(
                node.right.op, (ast.LShift, ast.RShift)) and ast.dump(node.left) == ast.dump(node.right.left):
            self.report(node.lineno, "xor shift")
        self.generic_visit(node)

    def visit_AugAssign(self, node):
        if self.origin(node.target):
            self.origins.clear()
        self.invalidate(node.target)
        if isinstance(node.op, ast.BitXor) and isinstance(node.value, ast.BinOp) and isinstance(
                node.value.op, (ast.LShift, ast.RShift)):
            self.report(node.lineno, "xor shift")
        self.generic_visit(node)


def python_source(source, report, path, sites=None):
    try:
        tree = ast.parse(source)
    except SyntaxError as e:
        report(e.lineno, e.msg)
        return
    visitor = Python(report, path, sites or Sites(path, report))
    visitor.visit(tree)
    if sites is None or sites.launchers is None:
        visitor.launchers.check()


# A Lean declaration is one statement. Include the full declaration in
# the digest, so changing a row on a continuation line invalidates it.
LEAN_DECL = re.compile(
    r"(?P<command>#(?:eval|guard|guard_expr|reduce)\b|\b(?:run_cmd|run_meta|run_elab|elab|elab_rules|initialize|builtin_initialize)\b)"
    r"|(?:^[ \t]*|(?<=\bin)\s+)(?:@\[.*?\]\s*)?(?:(?:private|protected|partial|noncomputable|unsafe|public|meta|scoped|local)\s+)*"
    r"(?P<kind>def|theorem|lemma|abbrev|opaque|instance|example|structure|inductive|#check)\b"
    r"(?:[ \t]+(?P<name>[\w'.]+))?", re.M)
# A list of rewrite lemma names does not apply the evaluator to an input.
LEAN_LEMMAS = re.compile(r"\b(?:simp(?:\s+only)?|rw)\s*\[\s*(?:←\s*)?[\w.']+"
                         r"(?:\s*,\s*(?:←\s*)?[\w.']+)*\s*\]")
LEAN_SINK = re.compile(r"\b(?:evaluate|evaluateInputs|eval\w*|verifyBatch|execute|exec|execInsts|"
                       r"run|runs|runWith|runAll|runFixed|step|simulate|interpret|behaviors|trace|traceEnd|"
                       r"follow|outcomes|traps|allDoneB|decidedAlong|decidedB|decides|"
                       r"sliceRun|cycles|fate|refutes\w*|endsAs|resultOf|request|"
                       r"(?:ChoiceProgram|MemoryProgram)\.next|Extension\.apply)\b")
# Numerals in executable tables can carry a type or a bit width.
LEAN_NUMBER = r"-?(?:0[xX][0-9a-fA-F_]+|[0-9_]+)"
LEAN_SCALAR = (rf"(?:\(\s*{LEAN_NUMBER}\s*:\s*BitVec\s+\w+\s*\)"
               rf"|BitVec\.(?:allOnes|intMin|intMax|zero|one)\s+\w+"
               rf"|{LEAN_NUMBER}(?:#\w+|\s*[-+*^][\w ()+*^-]+)?)")
LEAN_VALUE = rf"(?:{LEAN_SCALAR}|\(\s*{LEAN_SCALAR}(?:\s*,\s*{LEAN_SCALAR})+\s*\))"
LEAN_DOMAIN = re.compile(r"\bList\.range\b|\bfor\s+\w+\s+in\s+\[\s*:\s*[^\]\n]+\]"
                         rf"|#?\[\s*{LEAN_VALUE}(?:\s*,\s*{LEAN_VALUE})+\s*,?\s*\]")


class Lean:
    """Collect every file first. Executable roots may refer to later files."""

    def __init__(self):
        self.definitions = defaultdict(list)
        self.bodies = []
        self.pending = []

    def add(self, source, sites, path):
        source = re.sub(r'"(?:[^"\\]|\\.)*"|--[^\n]*', lambda m: m[0] if m[0].startswith('"') else '', source)
        code = re.sub(r'!?"(?:[^"\\]|\\.)*"', lambda m: m[0] if m[0].startswith("!") else
                      re.sub(r"[^\n]", " ", m[0]), source)
        starts = {m.start(): m for m in LEAN_DECL.finditer(code)}
        starts.setdefault(0, None)
        offsets = sorted(starts)
        for start, end in zip(offsets, offsets[1:] + [len(code)]):
            m = starts[start]
            name = ((m and m["name"]) or "").split(".")[-1]
            body = code[start:end]
            index = len(self.bodies)
            name_end = m.end("name") - start if name else 0
            self.bodies.append((sites, name, code, source, start, end, name_end))
            if m and name and m["kind"] in {"def", "abbrev", "opaque", "instance"}:
                self.definitions[name].append(index)
            # Type class resolution can use an instance without naming it.
            if (not m or path.name == "Worker.lean" or m["command"] or name == "main" or m["kind"] == "instance" or
                    re.search(r"\b(?:IO|BaseIO|EIO)\b", body) and
                    m["kind"] not in {"theorem", "lemma", "example", "#check"}):
                self.pending.append(index)
        return code

    def tokens(self, index):
        _, _, code, _, start, end, _ = self.bodies[index]
        return sorted(set(re.findall(r"[\w']+", code[start:end])))

    def check(self):
        roots = set(self.pending)
        # Follow helper chains as long as their target is local or
        # unambiguous. For ambiguous imports still inspect every possible
        # definition for tables, loops and closed evaluator applications.
        direct = set(roots)
        queue = list(roots)
        while queue:
            current = queue.pop()
            for token in self.tokens(current):
                targets = self.definitions.get(token, ())
                for target in targets:
                    if target in direct:
                        continue
                    if current in roots or len(targets) == 1 or self.bodies[current][0] is self.bodies[target][0]:
                        queue.append(target)
                        direct.add(target)
        reached = set()
        while self.pending:
            index = self.pending.pop()
            if index in reached:
                continue
            reached.add(index)
            sites, scope, code, source, start, end, name_end = self.bodies[index]
            body = code[start:end]
            for token in self.tokens(index):
                self.pending.extend(self.definitions.get(token, ()))
            # Preserve full checking at executable roots. In reachable
            # pure definitions inspect tables, loops, closed terms and
            # applications, not a field or the declaration name itself.
            match = LEAN_DOMAIN.search(body)
            command = body.replace("#eval", "     ")
            if index in roots:
                match = match or LEAN_SINK.search(command)
            elif not match:
                command = LEAN_LEMMAS.sub(lambda m: " " * len(m[0]), command)
                head, assignment, expr = command.partition(":=")
                # Equation definitions have no leading assignment. The
                # first := may belong to a let in a later arm, even inline.
                if not assignment or "|" in head:
                    match = LEAN_SINK.search(command, name_end)
                elif (index in direct or re.search(r"\b(?:for|while)\b|\.(?:map|all|any|forM)\b", expr) or
                        "where" not in head and re.search(r"\b(?:def|abbrev)\s+[\w'.]+\s*(?::[^=]*)?$", head) or
                        re.search(r"\b(?:eval\w*|execute|run|step)\s+[-(\d]", expr)):
                    match = LEAN_SINK.search(command, len(head))
            if match:
                line = code.count("\n", 0, start + match.start()) + 1
                statement = " ".join(source[start:end].split())
                sites.check(scope, statement, line, "Lean evaluator or literal domain", start)


def shell_source(source, sites):
    lines = source.splitlines()
    python = re.compile(r"\bpython(?:\d+(?:\.\d+)?)?\b", re.I)
    for index, line in enumerate(lines):
        if line.lstrip().startswith("#") or not python.search(line):
            continue
        if m := re.search(r"""<<(-?)\s*['"]?(\w+)['"]?""", line):
            body = []
            for part in lines[index + 1:]:
                if part.strip() == m[2]:
                    break
                body.append(part.lstrip("\t") if m[1] else part)
            else:
                sites.report(index + 1, "unterminated Python heredoc")
                continue
            program = "\n".join(body)
            offset = index + 1
        elif re.search(r"\s-\w*c\s", line):
            try:
                words = list(shlex.shlex(line, posix=True, punctuation_chars=True))
                flag = next(i for i, word in enumerate(words) if re.fullmatch(r"-\w*c", word))
                program, offset = words[flag + 1], index
            except (ValueError, StopIteration, IndexError):
                sites.report(index + 1, "unparsed Python command")
                continue
        else:
            continue
        python_source(program, lambda n, msg: sites.report(offset + n, msg), None)
    scope = ""
    for i, line in enumerate(source.splitlines(), 1):
        if line.lstrip().startswith("#"):
            continue
        if match := re.match(r"\s*(?:function\s+)?(\w+)\s*\(\s*\)\s*\{", line):
            scope = match[1]
        if re.search(r"\beval\b", line.replace("'", "").replace('"', "")):
            sites.check(scope, line.strip(), i, "shell gmir eval")
        if line.strip() == "}":
            scope = ""


# The C++ driver writes Lean programs. These rules apply to its own code and to
# the text of its string literals. A comment is not code.
CPP_TOKEN = re.compile(r'''//[^\n]*|/\*.*?\*/|R"(?P<tag>\w*)\((?P<raw>.*?)\)(?P=tag)"|'''
                       r'''"(?P<text>(?:[^"\\\n]|\\.)*)"|'(?:[^'\\\n]|\\.)+\'''', re.S)
CPP_FUNCTION = re.compile(r"^(?![\s#/}])(?!(?:namespace|using|struct|class|enum|extern|typedef)\b)"
                          r"[^;={}]*?\b([\w:~]+)\s*\([^;]*?\)\s*(?:const\s*)?\{", re.M)
CPP_VALUES = r"\{\s*(?:[-~!]?\w+\.?\w*\s*,\s*)+[-~!]?\w+\s*\}"
CPP_RULES = (
    (re.compile(r"\b(?:" + "|".join(sorted(GENERATORS)) + r"|mt19937\w*|minstd_rand0?|random_shuffle|"
                r"RandomNumberGenerator|\w+_distribution)\b|\bIO\s*\.\s*rand\w*"), "generator"),
    (re.compile(r"\b(?:" + "|".join(sorted(ENTRIES)) + r")\b|"
                r"\b\w*(?:[sS]ampled?s?|[pP]robes?|[tT]rials?)\b"), "trial values"),
    (re.compile(r"\.\s*(?:find\?|findSome\?|find!|findM\?|findSomeM\?|firstM)\s*(?:\(|\$|<\||fun\b|[a-z]|\Z)"), "candidate search"),
    (re.compile(r"\.\s*(?:filter(?:Map)?M?|dropWhile|partition|span)\b.{0,400}?"
                r"(?:\b(?:head|getLast|get|take)(?:[?!DI]|\b)|\[\s*0\s*\])", re.S), "candidate search"),
    (re.compile(r"\bList\s*\.\s*(?:range|finRange)\s*\(?\s*(?:2\s*\^|1\s*<<<|\d{2,})|"
                r"\[\s*:\s*(?:2\s*\^|1\s*<<<|\d{3,})"), "small domain enumeration"),
    (re.compile(r"\b(?:getOneBitSet|flipAllBits)\b|"
                r"\bfun\s+(\w+)[^=]*=>[^,\n]*?(?:\b1(?:#\w+)?\s*<<<|\b2\s*\^|\btwoPow\s+\w+)\s*\1\b"), "bit pattern enumeration"),
    (re.compile(r"\bgetSNaN\s*\((?:[^(),]|\([^()]*\))*(?:,\s*\w+\s*)?\)|\bsignaling_NaN\b"), "fixed floating point operand"),
    (re.compile(r"\bfor\s*\([^;(){}]*:\s*" + CPP_VALUES + r"\s*\)\s*\{?\s*"
                r"(?:for\s*\([^;(){}]*:\s*\w+\s*\)\s*\{?\s*)*"
                r"for\s*\([^;(){}]*:\s*" + CPP_VALUES), "nested loops over literal values"),
)
# A definition of an entry state or of a choice in the generated Lean text. It
# must come from a query, from the certificate or from the obligation.
CPP_EMITTED = re.compile(r"\bdef\s+(?:witness\w*|regs|coins|\w*[iI]nputs|entries|\w*[cC]oins|input|response|\w*[wW]itness|candidates?)\b")


CPP_NUMBER = r"(?:0[xX][0-9a-fA-F]+|\d+)[uUlLzZ]*"
CPP_ITEM = re.compile(rf"(?:\w+\s*\(\s*)?[-~+]?\s*{CPP_NUMBER}(?:\s*\))?|true|false|U?(?:INT|LONG|LLONG)\w*_(?:MIN|MAX)")
CPP_ONE = r"(?:\b1[uUlLzZ]*|\(\s*1[uUlLzZ]*\s*\)|,\s*1[uUlLzZ]*\s*\))\s*<<\s*"
# A bound with these forms covers each value of a word.
CPP_DOMAIN = re.compile(CPP_ONE + r"|\b(?:maxUIntN|getMaxValue|getAllOnes|maskTrailingOnes)\b|\bexp2|\bpow\s*\(\s*2|"
                        r"\b(?:25[56]|6553[56])[uUlL]*\b|\b0x(?:ff|100|ffff|10000)[uUlL]*\b", re.I)


def cpp_nan(digits):
    """A signaling NaN of a format of this width, or a quiet NaN with a chosen payload.

    The masks 0x7fff..., 0xff... and the infinities are not operands of this kind."""
    n, size = int(digits, 16), len(digits)
    for width, fraction in ((16, 10), (16, 7), (32, 23), (64, 52)):
        if size != width // 4:
            continue
        payload, exponent = n & (1 << fraction) - 1, n >> fraction & (1 << width - 1 - fraction) - 1
        if not payload or exponent != (1 << width - 1 - fraction) - 1:
            continue
        quiet = payload >> fraction - 1
        if not quiet or n >> width - 1 == 0 and payload not in (1 << fraction - 1, (1 << fraction) - 1):
            # The infinity of bfloat is a quiet NaN of half.
            return digits.lower() not in ("7f80", "ff80")
    return False


def cpp_close(code, start):
    """The offset after the parenthesis or brace that closes the one at `start`."""
    depth = 0
    for match in re.compile(r"[({})]").finditer(code, start):
        depth += 1 if match[0] in "({" else -1
        if depth == 0:
            return match.end()
    return len(code)


def cpp_values(text):
    """The number of literals in an initializer list that has nothing else."""
    items = [x.strip() for x in re.split(r"[,{}]", text)]
    items = [x for x in items if x]
    return len(items) if all(CPP_ITEM.fullmatch(x) for x in items) else 0


def cpp_tables(code):
    """Lists of literal values in a loop, loops over a complete small word and
    one-bit words from a loop index. No rule depends on the name of a variable."""
    nested = [m.span() for rule, reason in CPP_RULES if reason.startswith("nested") for m in rule.finditer(code)]
    lists = []
    for brace in re.finditer(r"\{", code):
        end = cpp_close(code, brace.start())
        if cpp_values(code[brace.start():end]) >= 3:
            lists.append((brace.start(), end))
    for start, end in lists:
        head = code[max(code.rfind(c, 0, start) for c in ";{}") + 1:start]
        if re.search(r"\bfor\s*\([^()]*(?:\([^()]*\)[^()]*)*:\s*[\w:<>\s]*\(?\s*$", head):
            if not any(a <= start < b for a, b in nested):
                yield start, "loop over literal values"
        elif name := re.search(r"\b(\w+)\s*(?:\[[^\]]*\]\s*)*(?:=\s*[\w:<>\s]*)?\(?\s*$", head):
            use = (rf"\bfor\s*\([^;{{}}]*?:[^;{{}}]*?\b{name[1]}\b|\b{name[1]}\s*\[\s*[A-Za-z_]|"
                   rf"\b(?:\w+_of|\w*find\w*|for_each|transform|map_range|interleave\w*|copy_if|make_filter_range)\s*\(\s*{name[1]}\b|"
                   rf"\b{name[1]}\s*\.\s*c?begin\b")
            if re.search(use, code[end:]):
                yield start, "loop over literal values"
    functions = [0, *(m.start() for m in CPP_FUNCTION.finditer(code)), len(code)]
    for begin, stop in zip(functions, functions[1:]):
        indices = set(re.findall(r"(?:\+\+|--)\s*(\w+)\b|\b(\w+)\s*(?:\+\+|--)", code[begin:stop]))
        indices = {a or b for a, b in indices}
        for loop in re.compile(r"\b(for|while)\s*(?=\()").finditer(code, begin, stop):
            head = code[loop.end() + 1:cpp_close(code, loop.end()) - 1]
            parts = head.split(";")
            if loop[1] == "for" and len(parts) == 3:
                start, bound = parts[0], parts[1]
                indices.update(set(re.findall(r"\b(\w+)\s*=(?!=)", start)) & set(re.findall(r"\w+", parts[2])))
            elif loop[1] == "for":
                # The colon of the loop, not of a qualified name.
                start, bound = (re.split(r"(?<!:):(?!:)", head, maxsplit=1) + [""])[:2]
                if re.search(r"\b(?:seq|seq_inclusive|enumerate|iota|index_range)\b", bound):
                    indices.update(re.findall(r"\w+", start.partition("[")[2])[:1] or re.findall(r"\w+", start)[-1:])
            else:
                start, bound = "", head
            # The bound can have a name of its own. Use its last value before the loop.
            before = code[begin:loop.start()] + start + ";"
            for name in set(re.findall(r"(?<![\w.>:])[A-Za-z_]\w*\b(?!\s*[(.\[]|->)", bound)):
                values = re.findall(rf"(?<![\w.>])(?:{name}\s*=(?!=)|\w[\w<>]*\s+{name}\s*[({{])([^;,]*)", before)
                bound += " " + values[-1] if values and name not in indices else ""
            if CPP_DOMAIN.search(bound) or re.match(r"\s*APInt\b", start) and len(parts) == 3:
                yield loop.start(), "small domain enumeration"
        for index in indices:
            for match in re.compile(CPP_ONE + rf"\(?\s*{index}\b|\b(?:setBit|flipBit|shl|rotl)\s*\(\s*{index}\b").finditer(
                    code, begin, stop):
                yield match.start(), "bit pattern enumeration"


def cpp_source(source, sites):
    """Report trial values and searches in one C++ file and in the Lean text that it writes."""
    code = list(source)
    literals = []
    for token in CPP_TOKEN.finditer(source):
        kind = "raw" if token["raw"] is not None else "text" if token["text"] is not None else None
        if kind:
            literals.append((token.start(kind), token[kind]))
        for index in range(*token.span()):
            if code[index] != "\n":
                code[index] = " "
        # A number in a string stays a number in a list of values.
        if kind:
            code[token.start()] = '"'
        if kind == "text" and re.fullmatch(r"(?:0x)?(?:[0-9a-fA-F]*\d[0-9a-fA-F]*|[fF]+)|-?\d+", token[kind]) and not (
                re.fullmatch(r"b?f\d+", token[kind])):
            code[token.start()] = "0"
    code = "".join(code)
    # The text of one statement, also when it has more than one literal.
    texts = []
    for offset, text in literals:
        if texts and not re.search(r"[;{}]", code[texts[-1][-1][0] + len(texts[-1][-1][1]):offset]):
            texts[-1].append((offset, text))
        else:
            texts.append([(offset, text)])
    functions = [(m.start(), m[1]) for m in CPP_FUNCTION.finditer(code)]
    rows = source.split("\n")
    found = {}

    def add(offset, reason):
        line = source.count("\n", 0, offset) + 1
        found.setdefault(line, (offset, reason))

    for pieces in [[(0, code)], *texts]:
        text = " ".join(part for _, part in pieces)
        starts = [0]
        for _, part in pieces:
            starts.append(starts[-1] + len(part) + 1)
        for rule, reason in CPP_RULES:
            for match in rule.finditer(text):
                index = next(i for i in range(len(pieces)) if match.start() < starts[i + 1])
                add(pieces[index][0] + match.start() - starts[index], reason)
    for offset, reason in cpp_tables(code):
        add(offset, reason)
    for match in re.finditer(r"\b(?:0[xX]([0-9a-fA-F]+)|([1-9]\d{4,19}))[uUlLzZ]*\b", source):
        digits = match[1] or f"{int(match[2]):x}"
        digits = digits if match[1] or len(digits) == 4 else digits.zfill(8 if len(digits) <= 8 else 16)
        if cpp_nan(digits) and (code[match.start()] != " " or any(
                a <= match.start() < a + len(text) for a, text in literals)):
            add(match.start(), "fixed floating point operand")
    for offset, text in literals:
        if re.fullmatch(r"[0-9a-fA-F]+", text) and cpp_nan(text):
            add(offset, "fixed floating point operand")
    for offset, text in literals:
        # The driver also has candidate rewrites and definitions. Those are
        # program structure. In Lean text the name denotes operand values.
        for match in re.finditer(r"\b(?:candidates?|seeds?)\b", text):
            if re.search(r"\bdef\b|:=|\bfun\b|\$|\bin\b", text):
                add(offset + match.start(), "trial values")
        for match in CPP_EMITTED.finditer(text):
            add(offset + match.start(), "emitted entry values")
    for line, (offset, reason) in sorted(found.items()):
        scope = next((name for start, name in reversed(functions) if start <= offset), "")
        sites.check(scope, " ".join(rows[line - 1].split()), line, reason, offset)


def inspect_source(path):
    return inspect_sources([path])


def inspect_sources(paths, *, details=False):
    errors = []
    lean_sources = Lean()
    launchers = Launchers()
    checked = [inspect_file(path, lean_sources, errors, details, launchers) for path in paths]
    launchers.check()
    lean_sources.check()
    for sites in checked:
        sites.finish()
    return list(dict.fromkeys(errors))


def inspect_file(path, lean_sources, errors, details, launchers):

    def report(line, reason):
        if details and line and "\n" not in reason:
            reason += "\n" + "".join(source.splitlines()[line - 1:line])
        errors.append(f"{path}:{line}: {reason}")

    filename = str(path.resolve().relative_to(ROOT)) if path.resolve().is_relative_to(ROOT) else None
    sites = Sites(filename, report, details, launchers)
    source = path.read_text()
    if path.suffix in CPP_SUFFIXES:
        cpp_source(source, sites)
    elif path.suffix in (".py", ".pyw", ".pyi") or re.match(r"#!.*python", source):
        python_source(source, report, filename or path.name, sites)
    else:
        lean = path.suffix == ".lean"
        if lean:
            source = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), source, flags=re.S)
        # Match expressions split across lines and escaped shell continuations.
        logical = re.sub(r"\\\n", "", source)
        if lean:
            logical = lean_sources.add(logical, sites, path)
        else:
            shell_source(logical, sites)
        for match in re.finditer(r"\b(?:IO\s*\.\s*(?:rand\w*|getRandomBytes)|"
                                 r"(?:\w+\s*\*\s*\d+|\d+\s*\*\s*\w+)\s*\+\s*\d+\s*\)\s*(?:%|&&&))", logical):
            report(logical.count("\n", 0, match.start()) + 1, "generator or input table")
        for i, line in enumerate(logical.splitlines(), 1):
            if not lean:
                if line.lstrip().startswith("#"):
                    continue
                statement = line.strip()
                line = line.replace("'", "").replace('"', "")
                if re.search(r"\b(?:for +\w+ +in +|\w+=\( *)-?\d+ +-?\d+ +-?\d+", line):
                    report(i, "fixed shell input table")
                if re.search(r"\b(?:sha\d*sum|md5sum|cksum)\b.*\|.*(?:cut|head|awk)", line):
                    sites.check("", statement, i, "hash-derived value")
            if (re.search(r"\b(?:IO\.(?:rand\w*|getRandomBytes)|Random|randNat|mkRand|RandGen|StdGen|mkStdGen|randNat|random|urandom|RANDOM|SRANDOM|shuf|srand|rand|secrets|xorshift\w*|splitmix\w*|lcg)\b", line)
                    or re.search(r"\b(?:" + "|".join(ENTRIES) + r")\b", line)
                    or re.search(r"\b(?:\w+\s*\*\s*\d+|\d+\s*\*\s*\w+)\s*\+\s*\d+\s*\)+\s*& |\^{1,3}=?\s*\(?\w+\s*(?:<<|>>)", line)
                    or re.search(r"\b(?:hash|sha\d+sum)\b.*(?:%|&&&|\|\s*cut)", line)
                    or not lean and re.search(r"\b(?:for (?:x|v|value|point|input|seed) |(?:trials?|points|values|inputs)\s*(?::=|=\()).*(?:[\[(]\s*|in )-?\d+[, ]+\s*-?\d+[, ]", line)):
                if not lean and re.search(r"\b(?:shuf|shasum)\b", line):
                    sites.check("", statement, i, line.strip())
                else:
                    report(i, line.strip())
    return sites


CPP_SUFFIXES = (".cpp", ".h", ".patch")


def sources():
    for directory, dirs, files in os.walk(ROOT):
        if Path(directory) == ROOT:
            dirs[:] = sorted(set(dirs) - {".git", ".lake", ".build", ".venv", ".consumer"})
        for name in sorted(files):
            path = Path(directory) / name
            if path.suffix in (".py", ".pyw", ".pyi", ".lean", ".sh", ".bash", ".zsh", ".ksh", ".fish") or (
                    ".github/workflows" in str(path) and path.suffix in (".yaml", ".yml")) or (
                    path.suffix in CPP_SUFFIXES and path.is_relative_to(ROOT / "mir-infra")):
                yield path
            elif path.suffix == "" or os.access(path, os.X_OK):
                with path.open("rb") as stream:
                    if stream.read(2) == b"#!":
                        yield path


# A single entry in the verifier owns concrete execution. A label on its own
# cannot authorize a run. Snapshot the independent source before returning
# control to the caller, and compare again at the concrete evaluator.
SOLVERS = {"refute", "refute_dag", "refute_path"}
PAIR_SOLVERS = {("region_memory_search", "refutation"), ("region_cycle", "refute"),
                ("region_cycle", "refute_choices"), ("regions", "terminating_paths"),
                ("region_float_search", "refute_constants")}
EVALUATORS = {
    "region_core.exec": {"run", "check_statement", "insert", "step", "execute", "evaluate"},
    "region_pointer": {"evaluate"},
    "region_program": {"check_refutation"},
    "proof": {"evaluate"},
    "mir": {"evaluate", "evaluate_inputs"},
    "region_choice": {"run_one", "evaluate", "jump", "execute", "behaviors", "paths", "refutation"},
    "region_cycle": {"find"},
    "region_plan": {"draw", "evaluate", "apply"},
    "region_memory_search": {"step", "executions", "grant", "separate"},
    "region_partial": {"follow"},
    "region_float_search": {"one_run", "excludes", "special"},
    "region_semantics": {"apply", "rounded", "traps"},
}
STATE = threading.local()
STEP_CODES = set()
ROOT_EVALUATORS = {"region_core.exec.run", "region_choice.execute", "region_memory_search.executions",
                   "region_program.check_refutation"}


def log_event(message):
    with open(AUDIT_LOG, "a") as log:
        print(message, file=log)


def reject(reason):
    message = "forbidden " + reason
    log_event(message)
    os.write(2, (message + "\n").encode())
    os._exit(91)


def snapshot(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def module_name(frame):
    module = frame.f_globals.get("__name__", "")
    if module == "__main__":
        return Path(frame.f_code.co_filename).stem
    return module


def certificate_inputs(frame):
    # Replay may be a separate process reading the certificate from stdin.
    while frame:
        if frame.f_code.co_name == "decode_certificate" and module_name(frame).split(".")[-1] == "proof":
            raw = frame.f_locals.get("data")
            if raw:
                proof = json.loads(raw)["body"]["proof"]
                return proof.get("witness")
        if frame.f_code.co_name == "recorded_refutation" and module_name(frame).split(".")[-1] == "region_replay":
            record = frame.f_locals["record"]
            if hashlib.sha256(snapshot(record).encode()).hexdigest() == frame.f_locals["manifest"]["refutationHash"]:
                return record["inputs"]
            return None
        frame = frame.f_back


def enter(frame):
    purpose = frame.f_locals["purpose"]
    inputs = frame.f_locals["inputs"]
    if getattr(STATE, "entry", None):
        reject("nested evaluation entry")
    if purpose == "check-model":
        expected = getattr(STATE, "model", None)
        STATE.model = None
    elif purpose == "user-eval":
        expected = os.environ.get("GMIR_AUDIT_INPUTS")
    elif purpose == "replay-witness":
        expected = snapshot(certificate_inputs(frame.f_back))
    else:
        reject("unknown evaluation purpose")
    if inputs is None or snapshot(inputs) != expected:
        reject(f"{purpose} inputs lack matching provenance")
    STATE.entry = frame, purpose, expected
    STATE.encoded = None
    STATE.batch = False
    STATE.roots = set()
    log_event(f"enter {purpose} {expected}")


def evaluation(label, actual):
    entry = getattr(STATE, "entry", None)
    if not entry:
        reject(f"unscoped evaluation {label}")
    frame, purpose, expected = entry
    if snapshot(frame.f_locals["inputs"]) != expected or (
            actual is None or snapshot(actual) not in (expected, STATE.encoded)):
        reject(f"{purpose} changed inputs at {label}")
    if label in {"worker.eval", "worker.evalBatch"}:
        if STATE.batch:
            reject("repeated evaluation")
        STATE.batch = True
    log_event(f"evaluate {purpose} {label} {expected}")


def evaluator_call(frame, module, name):
    f = frame.f_locals
    if module == "worker" and name == "exchange":
        for method, items in f["requests"]:
            if method in {"capabilities", "implies", "feasible", "wordSym", "wordSymKind", "replay"}:
                continue
            if method == "validate" and all(item.keys() == {"dag"} for item in items):
                continue
            if method == "eval":
                if len(items) != 1 or items[0].keys() != {"inputs", "purpose", "dag"}:
                    reject("expected one evaluator input")
                item, = items
                evaluation("worker.eval", item["inputs"])
                if item["purpose"] != STATE.entry[1]:
                    reject("missing or wrong worker purpose")
                continue
            if method == "verifyBatch":
                if any(item.get("samples") or item.get("rows") or "witness" in item for item in items):
                    reject("trial assignments in verifyBatch")
                # CLI searches have no closed-fold transport. Substituting
                # literals for every binder must not bypass the row check.
                if any(not item.get("dag", {}).get("inputs") for item in items):
                    reject("closed verifyBatch request")
                continue
            # Fold and intrinsic requests have no model binding. Do not
            # implicitly authorize a new worker method when the API grows.
            if method != "evalBatch":
                reject(f"unbound worker method {method}")
            if len(items) != 1 or len({"rows", "samples"} & items[0].keys()) != 1:
                reject("ambiguous evaluator request")
            item, = items
            rows = item.get("rows", item.get("samples"))
            if not isinstance(rows, list) or len(rows) != 1:
                reject("expected one evaluator input")
            evaluation("worker.evalBatch", rows[0])
            if item.get("purpose") != STATE.entry[1]:
                reject("missing or wrong worker purpose")
        return
    if name not in EVALUATORS.get(module, ()) and frame.f_code not in STEP_CODES and not (
            module == "region_semantics" and name == "<lambda>" and
            frame.f_code.co_qualname.startswith("function.<locals>.")):
        return
    label = module + "." + name
    if name == "evaluate" and module in ("proof", "mir"):
        if "row" in f:
            evaluation(label, f["row"])
            return
        rows = f.get("rows", f.get("samples"))
        if not rows:
            reject("empty evaluation")
        for row in rows:
            evaluation(label, row)
    elif label in ROOT_EVALUATORS:
        evaluation(label, f.get("inputs", f.get("entry")))
        STATE.roots.add(frame)
    elif label == "mir.evaluate_inputs":
        evaluation(label, f["bindings"])
    else:
        # Operand values inside a step can differ from the function inputs.
        # Require the actual executor on the stack, with a matching entry.
        parent = frame.f_back
        while parent and parent not in getattr(STATE, "roots", ()):
            parent = parent.f_back
        if not parent:
            reject("unscoped semantics step " + label)
        root = parent.f_locals
        evaluation(label, root.get("inputs", root.get("entry")))


def observe(frame, event, arg):
    if event in ("call", "return"):
        module = module_name(frame)
        name = frame.f_code.co_name
        short = module.rsplit(".", 1)[-1]
        if "region_core.exec" in module:
            short = "region_core.exec"
        if event == "return":
            if getattr(STATE, "roots", None):
                STATE.roots.discard(frame)
            if ("families" in module.split(".") and hasattr(arg, "__code__") and
                    any(type(v).__name__ == "Shape" for v in frame.f_locals.values())):
                STEP_CODES.add(arg.__code__)
        replaying = os.environ.get("GMIR_AUDIT_REPLAY")
        if event == "call" and replaying and (short, name) in {
                ("proof", "search"), ("proof", "candidates"), ("proof", "direct"), ("proof", "prove_batch"),
                ("regions", "propose_context"), ("regions", "plan_choices")}:
            reject("search during replay")
        pair_solver = (short, name) in PAIR_SOLVERS
        if pair_solver or short == "symbolic" and name in SOLVERS:
            if event == "call":
                STATE.model = None
                if replaying:
                    reject("solver during replay")
            if event == "return":
                STATE.model = None
                if pair_solver and isinstance(arg, tuple) and len(arg) in (2, 3):
                    arg = dict(status="candidate", inputs=arg[0])
                if not isinstance(arg, dict) or arg.get("status") != "candidate":
                    return
                model = arg.get("inputs", arg.get("witness"))
                if model is None:
                    reject("missing solver inputs")
                if name == "refute_dag" and isinstance(model, dict):
                    # Flatten the independently captured named solver assignment
                    # in binder order, before returning to the proof producer.
                    row = []
                    for binder in frame.f_locals["names"]:
                        key, sep, lane = binder.partition("[")
                        value = model[key]
                        row.append(value[int(lane.rstrip("]"))] if sep else value)
                    model = row
                STATE.model = snapshot(model)
                log_event("model " + STATE.model)
        if short == "mir" and name == "encode_inputs" and event == "return" and arg is not None:
            if not getattr(STATE, "entry", None):
                # The solver encodes its model before entering evaluate_for.
                # Only the original snapshot can authorize execution.
                return
            evaluation("mir.encode_inputs", frame.f_locals["bindings"])
            STATE.encoded = snapshot(arg)
        if short == "worker" and name == "evaluate_for":
            if event == "call":
                enter(frame)
            else:
                STATE.entry = None
        if event == "return":
            return
        evaluator_call(frame, short, name)
    elif event == "c_call":
        module = getattr(arg, "__module__", "") or type(arg.__self__).__module__
        name = arg.__name__
    else:
        return
    if (module in ("random", "_random", "secrets") or name in GENERATORS or name in ENTRIES
            or name == "entries" and module.endswith("region_memory_search")):
        # CPython reseeds its global generator in the fork child before
        # subprocess execs llc. It never supplies a verifier input.
        if (module == "random" and name == "seed" and os.getpid() != AUDIT_PID and
                frame.f_back and module_name(frame.f_back) == "subprocess" and
                frame.f_back.f_code.co_name == "_execute_child"):
            return
        caller = frame if event == "c_call" else frame.f_back
        while caller:
            # Only the stdlib temporary filename generator may draw entropy.
            if (caller.f_globals.get("__name__"), caller.f_code.co_qualname) == (
                    "tempfile", "_RandomNameSequence.__next__"):
                return
            caller = caller.f_back
        reject(f"call {module}.{name}")


def watch(frame, event, arg):
    # A profiling exception would otherwise disable the hook in this process.
    try:
        observe(frame, event, arg)
    except Exception as exc:
        reject(f"audit error at {frame.f_code.co_name}: {exc}")


def allowed_programs():
    programs = {Path(sys.executable).resolve(): "shim"}
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    programs[(Path(prefix) / "bin/cadical").resolve()] = "cadical"
    for name in ("gmir", "gmir-core"):
        programs[(ROOT / ".lake/build/bin" / name).resolve()] = "worker"
    programs[(ROOT / ".build/mir/gmir-native").resolve()] = "parser"
    llc = os.environ.get("GMIR_LLC") or os.environ.get("LLC") or "llc"
    for name in (llc, "lean", "lake"):
        if path := shutil.which(name):
            programs[Path(path).resolve()] = name
    if folder := os.environ.get("GMIR_AUDIT_IR"):
        for tool in ("llvm-as", "llvm-dis"):
            programs[(Path(folder) / "bin" / tool).resolve()] = "ir"
    return programs


def audit_spawn(event, args):
    if event in {"os.system", "os.exec", "os.spawn", "os.posix_spawn"}:
        reject(f"unaudited process launch via {event}")
    if event != "subprocess.Popen":
        return
    program, argv, cwd, env = args
    command = os.fsdecode(program)
    env = os.environ if env is None else env
    if os.path.dirname(command):
        path = Path(os.fsdecode(cwd or ".")) / command
    else:
        # Resolve PATH relative to the child's cwd, including empty entries.
        path = next((p for d in os.get_exec_path(env)
                     if os.access(p := Path(os.fsdecode(cwd or ".")) / d / command, os.X_OK)), None)
    kind = PROGRAMS.get(path.resolve()) if path else None
    shell = sys._getframe(1).f_locals.get("shell")
    system_ps = Path("/bin/ps" if sys.platform == "darwin" else "/usr/bin/ps")
    if (not shell and path and path.resolve() == system_ps and
            list(argv) == ["ps", "-A", "-o", "pid=,ppid="]):
        frame = sys._getframe(1)
        while frame:
            if frame.f_code.co_name == "descendants" and module_name(frame).split(".")[-1] == "worker":
                return
            frame = frame.f_back
    if kind is None or shell:
        reject(f"unmonitored child {command}")
    if kind == "shim" and env.get("GMIR_AUDIT") != AUDIT_LOG:
        reject("unmonitored Python child")
    if kind == "lake":
        args = list(map(os.fsdecode, argv[1:]))
        if args[:2] not in (["env", "lean"], ["env", "leanchecker"]) and args not in (
                ["env", "printenv", "LEAN_PATH"], ["env", "env", "-0"]):
            reject("unaudited lake subcommand")
    if kind == "parser":
        # The same executable also implements the CLI. Only admit the
        # parsing commands dispatched through the worker adapter.
        if len(argv) < 2 or argv[1] not in ("mir-text", "ir-info", "run-text", "run-options"):
            reject("unaudited native command")
        frame = sys._getframe(1)
        while frame:
            if (frame.f_code.co_name == "native_run" and
                    Path(frame.f_code.co_filename).resolve() == ROOT / "integration/worker.py"):
                return
            frame = frame.f_back
        reject("direct native parser launch")
    if kind == "ir":
        frame = sys._getframe(1)
        while frame:
            if frame.f_code.co_name == "canonical" and module_name(frame) == "target":
                return
            frame = frame.f_back
        reject("unaudited IR tool")
    if kind == "cadical":
        frame = sys._getframe(1)
        while frame:
            if frame.f_code.co_name == "solve" and module_name(frame).split(".")[-1] == "symbolic_bits":
                flags = frame.f_globals["OPTIONS"]
                if tuple(argv[1:-2]) == flags and argv[-2] == "-c" and argv[-1].isdecimal():
                    return
            frame = frame.f_back
        reject("unbound SAT query")
    if kind == "worker":
        if len(argv) != 1:
            reject("nested CLI launch")
        frame = sys._getframe(1)
        while frame:
            if frame.f_code.co_name == "exchange" and frame.f_globals["__name__"].split(".")[-1] == "worker":
                return
            frame = frame.f_back
        reject("direct worker request")


def child(args):
    # The shim also becomes sys.executable, so subprocesses using that path stay under audit.
    global PROGRAMS, AUDIT_LOG, AUDIT_PID
    AUDIT_PID = os.getpid()
    AUDIT_LOG = os.environ["GMIR_AUDIT"]
    sys.executable = str(Path(AUDIT_LOG).with_name("python3"))
    PROGRAMS = allowed_programs()
    while args and args[0] in ("-E", "-s", "-S", "-B", "-I", "-u", "-EsS", "--"):
        args.pop(0)
    sys.argv = args
    if Path(args[0]).name == "proof.py":
        os.environ["GMIR_AUDIT_REPLAY"] = "1"
    with open(os.environ["GMIR_AUDIT"], "a") as log:
        print("start", args[0], file=log)
    # With glibc 2.34 or newer, subprocess can start an audited child through os.posix_spawn. The audit hook cannot separate that
    # call from a direct one. So subprocess uses fork here, and each os.posix_spawn stays forbidden.
    subprocess._USE_POSIX_SPAWN = False
    sys.addaudithook(audit_spawn)
    threading.setprofile(watch)
    sys.setprofile(watch)
    if args[0] in ("-c", "-m", "-"):
        sys.path[0] = os.getcwd()
        if args[0] == "-m":
            sys.argv = args[1:]
            runpy.run_module(args[1], run_name="__main__", alter_sys=True)
        else:
            source = args.pop(1) if args[0] == "-c" else sys.stdin.read()
            exec(source, {"__name__": "__main__"})
    else:
        sys.path[0] = str(Path(args[0]).resolve().parent)
        runpy.run_path(args[0], run_name="__main__")


def interpreter(root):
    shim = root / "python3"
    command = shlex.join([sys.executable, "-E", "-s", "-S", "-B", str(Path(__file__).resolve()), "--child"])
    shim.write_text('#!/bin/sh\nexec ' + command + ' "$@"\n')
    shim.chmod(0o755)
    for name in ("python", "python3.13"):
        (root / name).symlink_to(shim)
    return dict(os.environ, GMIR_AUDIT=str(root / "audit"), PATH=str(root) + os.pathsep + os.environ["PATH"],
                GMIR_CACHE=str(root / "cache"))


def audited(command, env):
    log = Path(env["GMIR_AUDIT"])
    log.touch()
    start = log.stat().st_size
    env = dict(env)
    env.pop("GMIR_AUDIT_INPUTS", None)
    env.pop("GMIR_AUDIT_REPLAY", None)
    if command[1] == "eval":
        env["GMIR_AUDIT_INPUTS"] = snapshot(json.loads(Path(command[command.index("--inputs")+1]).read_text()))
    if command[1] == "replay":
        env["GMIR_AUDIT_REPLAY"] = "1"
    if command[0] == ROOT / "integration/cli.py":
        command = ["python3", "-E", "-s", "-S", *command]
    run = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True)
    trace = log.read_bytes()[start:].decode()
    if any(line.startswith("forbidden ") for line in trace.splitlines()) or run.returncode or not trace.startswith("start "):
        raise RuntimeError(f"{command}: interpreter audit failed\n{trace}{run.stderr}{run.stdout}")
    return run.stdout


def runtime(root):
    env = interpreter(root)
    sys.path.insert(0, str(ROOT / "integration"))
    try:
        import target
        env["GMIR_AUDIT_IR"] = str(target.tool_directory())
    finally:
        sys.path.pop(0)
    gmir = ROOT / "integration/cli.py"
    llc = env.get("GMIR_LLC") or env.get("LLC") or shutil.which("llc")
    if not llc:
        raise RuntimeError("set GMIR_LLC to run the pass check")

    log = Path(env["GMIR_AUDIT"])

    def cli(*args):
        start = log.stat().st_size if log.exists() else 0
        result = json.loads(audited([gmir, *args], env))
        trace = log.read_bytes()[start:].decode()
        if args[0] in ("prove", "verify") and not re.search(r"^start .*/proof\.py$", trace, re.M):
            raise RuntimeError("unobserved replay subprocess")
        return result

    result = cli("eval", "examples/xor.mir", "--inputs", "examples/inputs.json")
    if result != dict(status="EVALUATED", guard=True, refines=True, outputs=[["11","11"]]):
        raise RuntimeError(result)
    if "evaluate user-eval worker.eval" not in Path(env["GMIR_AUDIT"]).read_text():
        raise RuntimeError("unobserved CLI evaluation")
    # Standalone commands have no --no-cache switch. Exercise both
    # configurations of the shared Batch without claiming a region hit.
    for mode in ("disabled", "configured"):
        directory = root / ("local-" + mode)
        directory.mkdir()
        if mode == "disabled":
            env.pop("GMIR_CACHE", None)
        else:
            env["GMIR_CACHE"] = str(directory / "cache")
        cert = directory / "xor.gmir"
        for result in (cli("prove", "examples/xor.mir", "--certificate", cert),
                       cli("replay", cert, "--rewrite", "examples/xor.mir")):
            if (result["status"], result["replay"]) != ("PROVED", "ACCEPTED"):
                raise RuntimeError(result)
        start = log.stat().st_size
        row, = cli("verify", "examples/weak.mir", "--output", directory / "weak")["results"]
        if (row["status"], row["replay"]) != ("REFUTED", "ACCEPTED"):
            raise RuntimeError(row)
        trace = log.read_bytes()[start:].decode()
        if not re.search(r"^model ", trace, re.M) or "evaluate check-model " not in trace:
            raise RuntimeError("no checked model during verify")
        start = log.stat().st_size
        result = cli("replay", directory / "weak" / row["certificate"], "--rewrite", "examples/weak.mir")
        if (result["status"], result["replay"]) != ("REFUTED", "ACCEPTED"):
            raise RuntimeError(result)
        if "evaluate replay-witness " not in log.read_bytes()[start:].decode():
            raise RuntimeError("unobserved certificate witness")
    fixture = ROOT / "tests/gmir/fixtures/24.0.0git/chain-n10"
    pipeline = "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 -run-pass=amdgpu-postlegalizer-combiner %s"
    for command in (("diff", fixture / "before.mir", fixture / "after.mir", "--forward"),
                    ("pass", fixture / "input.mir", "--llc", llc, "--run", pipeline)):
        env["GMIR_CACHE"] = str(root / ("cache-" + command[0]))
        baseline = None
        for mode in ("cold", "warm", "disabled"):
            out = root / (command[0] + "-" + mode)
            flags = ["--no-cache"] if mode == "disabled" else []
            cli(*command, *flags, "--output", out)
            report = json.loads((out / "report.json").read_text())
            cache = report["cache"]
            if (mode == "warm") != bool(cache["hits"]) or (mode == "cold" and not cache["misses"]):
                raise RuntimeError((mode, cache))
            group, = report["runs"] if "runs" in report else [report]
            row = group["functions"]["long_chain"]
            if (row["status"], row["scope"], row["basis"], row["direction"]) != (
                    "PROVED", "Function", "function-theorem", "new_refines_old") or not row["function"]["theorem"]:
                raise RuntimeError(row)
            entry, = json.loads((out / "run.json").read_text())["manifests"]
            proof = json.loads((out / entry["path"] / "function.json").read_text())
            if entry["function"] != "long_chain" or proof["theorem"] != row["function"]["theorem"]:
                raise RuntimeError(entry)
            claim = (row["semanticKey"], proof["theorem"], tuple(r["statementKey"] for r in row["regions"]))
            if baseline is None:
                baseline = claim
            if not claim[2] or claim != baseline:
                raise RuntimeError(f"changed obligations in {mode}")
            replay = cli("replay", "--strict", "--evidence", out)
            checked, = replay["manifests"]
            if (replay["status"], checked["status"], checked["claim"]["status"]) != (
                    "ACCEPTED", "ACCEPTED", "PROVED"):
                raise RuntimeError(replay)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--child"] and "GMIR_AUDIT" in os.environ:
        child(sys.argv[2:])
    else:
        details = sys.argv[1:2] == ["--stale"]
        paths = sys.argv[2:] if details else sys.argv[1:]
        errors = inspect_sources(map(Path, paths) if paths else sources(), details=details)
        if not paths:
            missing = {key[0] for key in EXCEPTIONS if not (ROOT / key[0]).is_file()}
            for key in sorted(EXCEPTIONS):
                if key[0] in missing:
                    errors.append(f"{key[0]}:0: stale exception {key} {EXCEPTIONS[key]} <missing source>")
        if errors:
            sys.exit("\n".join(errors))
        if len(sys.argv) == 1:
            with tempfile.TemporaryDirectory() as tmp:
                runtime(Path(tmp))
