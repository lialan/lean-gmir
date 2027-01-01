"""The capture of LLVM pull request 253730 of Phase 2.5, again through `gmir verify --pr` (27D08).

`tests/gmir/fixtures/pr-253730` has the patch of the pull request and its two changed tests after the patch, byte for byte as the
live run of Phase 2.5 saved them. `sides` applies the patch backwards, so the tests before the patch come from the same record.
`live_repo.verify` makes a Git repository with both versions and gives the answers of GitHub. All other parts are the product:
the command line, `git fetch`, the application of the patch, the extraction, the proofs and the evidence.

What this shows: each new pair is the MIR input of a test against the FileCheck expectation that the pull request changes. It is
no output of llc, and it is no live run of today. The C++ file of the patch is not in the repository of the test, so it is not a
skipped file there.
"""
import hashlib
from pathlib import Path
import re

from native_report import Limit

HERE = Path(__file__).resolve().parent / "gmir/fixtures/pr-253730"
NUMBER, HEAD, BASE = 253730, "201b1654de0aa323ac2b7ba255ffee9ceddc0298", "76d683d9b6fe3336185c87619233784376a562ae"
FILES = {   # The digests of the record.
    "253730.diff": None,
    "select-frint-nofp16.mir": "94c182a6263b268b87c5dc0cbcb565dfaa84d4be7ce735c9fd89fd232ded6e2a",
    "select-unmerge.mir": "0fcaace748dab12723960cdcb6c24e00bfa59fe04dcae204bb3db10499ab505e"}
PLACE = "llvm/test/CodeGen/AArch64/GlobalISel/"
# The functions with a proof in the live run of Phase 2.5.
PROVED = ("test_v4f16.rint", "test_v4s16_unmerge", "test_v8s8_unmerge", "test_s64_to_4s16_unmerge", "test_s32_to_4s8_unmerge",
          "test_v8s8_to_4s16_unmerge")
# A known limit (docs/supported.md, "Input form 2"): a function of PROVED that has no verdict today.
LIMITS = {"test_v4f16.rint": Limit("PROVED", "UNSUPPORTED", "unsupported AArch64 selection or physical register boundary")}


def backwards(text, patch):
    """`text` before the hunks of `patch`, which is the part of a unified diff for one file."""
    lines, out, at = text.splitlines(keepends=True), [], 0
    for part in re.split(r"(?m)^(?=@@ )", patch)[1:]:
        header, *body = part.splitlines(keepends=True)
        start, count = map(int, re.match(r"@@ -\d+(?:,\d+)? \+(\d+),(\d+) @@", header).groups())
        body = [x for x in body if not x.startswith("\\")]
        new, old = ([x[1:] for x in body if x[0] in keep] for keep in (" +", " -"))
        # The head of the pull request and the tree of the record can have the hunk at different lines.
        found = [i for i in range(at, len(lines) - count + 1) if lines[i:i + count] == new]
        if not found:
            raise ValueError(f"the text does not have the hunk {header.strip()}")
        i = min(found, key=lambda x: abs(x - start + 1))
        out += lines[at:i] + old
        at = i + count
    return "".join(out + lines[at:])


def sides():
    """The tests before and after the pull request, as {path in LLVM: text}."""
    patch, before, after = (HERE / "253730.diff").read_text(), {}, {}
    for name, digest in FILES.items():
        raw = (HERE / name).read_bytes()
        if digest is None:
            continue
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"{name} is not the file of the record")
        part, = (x for x in re.split(r"(?m)^(?=diff --git )", patch) if x.startswith(f"diff --git a/{PLACE}{name} "))
        after[PLACE + name] = raw.decode()
        before[PLACE + name] = backwards(raw.decode(), part)
    return before, after
