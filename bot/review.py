"""Draft a local review for a recognized llvm/llvm-project diff."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RULES = ROOT / "bot/rules"
GMIR = ROOT / ".lake/build/bin/gmir"
REPO = "https://github.com/lialan/lean-gmir"
LLVM = "https://github.com/llvm/llvm-project"


def fingerprint(diff):
    """Keep paths, hunk context and edits. Ignore offsets, blob IDs and tests."""
    lines = []
    skip = False
    for line in diff.splitlines():
        if line.startswith("diff --git "):
            skip = re.fullmatch(r"diff --git a/(llvm/(?:test|unittests)/\S+) b/\1", line)
        if skip or line.startswith("index "):
            continue
        lines.append(re.sub(r"^@@ -[0-9,]+ \+[0-9,]+ @@", "@@", line))
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


def run(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=180)


def revision(endpoint):
    info = json.loads(run("gh", "api", "--hostname", "github.com", endpoint))
    head, base = info["head"]["sha"], info["base"]["sha"]
    if not all(re.fullmatch("[0-9a-f]{40}", sha) for sha in (head, base)):
        raise ValueError("invalid GitHub revision")
    return head, base


def verify(path):
    if path.suffix == ".lean":
        output = run("lake", "env", "lean", path)
        if output.strip() != "'verified' depends on axioms: [propext, Classical.choice, Quot.sound]":
            raise ValueError("unexpected proof audit output")
        return "PROVED"

    with tempfile.TemporaryDirectory() as tmp:
        cert = Path(tmp) / "check.gmir"
        result = json.loads(run(GMIR, "prove", path, "--certificate", cert))
        if result["status"] == "UNKNOWN":
            return "UNKNOWN"
        replay = json.loads(run(GMIR, "replay", cert, "--rewrite", path))
        if replay["replay"] != "ACCEPTED" or replay["status"] != result["status"]:
            raise ValueError("certificate replay mismatch")
        if replay["status"] == "REFUTED":
            # Keep the concrete values in the draft tied to the replay.
            proof = replay["proof"]
            if (path.name != "narrow-shl.mir" or
                    proof["witness"]["%x"][0] != "0000000000000001" or
                    proof["observed"] != dict(guard=True, refines=False,
                                              outputs=[["0000000080000000", "poison"]])):
                raise ValueError("unexpected counterexample")
        return replay["status"]


def render(number, head, rule, status):
    version = run("git", "rev-parse", "HEAD").strip()
    model = (RULES / rule["file"]).relative_to(ROOT)
    link = f"[`lean-gmir`]({REPO})"
    source = f"[GMIR model]({REPO}/blob/{version}/{model})"
    pr = f"[#{number} at `{head[:12]}`]({LLVM}/commit/{head})"
    if status == "PROVED":
        return (f"I checked {rule['scope']} in {pr} with {link} and found no correctness issues "
                f"in this case. The replacement refines the original in the {source}, "
                "including poison behavior. This check assumes the modeled preconditions "
                "and does not cover matcher behavior or target legality.")
    if status != "REFUTED":
        raise ValueError("unexpected verdict")
    reference = rule["reference"]
    flags = "`MI.getFlags()`"
    if head == reference:
        flags = f"[{flags}]({LLVM}/blob/{head}/{rule['location']})"
    test = "llvm/test/CodeGen/AMDGPU/GlobalISel/postlegalizercombiner-narrow-shl-to-i32.mir"
    return f"""Passing {flags} to the narrower `G_SHL` in {pr} can introduce poison
when the original shift has `nsw`.

In [`shl_i64_by_31_known_clz`]({LLVM}/blob/{reference}/{test}#L20-L25),
the mask leaves at least 63 leading zeros, satisfying the KnownBits check.
When the masked value is 1, the original `i64` shift gives `0x0000000080000000`.
The `i32` shift with `nsw` produces poison because 2³¹ exceeds the signed
32-bit range.

Could we drop `nsw` on the narrow shift and add this regression case?

```diff
-    %5:_(i64) = G_SHL %3, %4
+    %5:_(i64) = nsw G_SHL %3, %4
```

I reproduced the counterexample in the {source} with {link}.
After [building the checker]({REPO}/tree/{version}#verify-a-rewrite),
run these commands from its root.

```sh
.lake/build/bin/gmir prove {model} --certificate narrow.gmir
.lake/build/bin/gmir replay narrow.gmir --rewrite {model}
```

The result is `REFUTED` with `%x = 1` and `replay = ACCEPTED`.
I haven't run the patched `llc`."""


def review(number):
    endpoint = f"repos/llvm/llvm-project/pulls/{number}"
    before = revision(endpoint)
    diff = run("gh", "api", "--hostname", "github.com", endpoint,
               "-H", "Accept: application/vnd.github.diff")
    catalog = json.loads((ROOT / "bot/catalog.json").read_text())
    rule = catalog.get(fingerprint(diff))
    if not rule:
        print("SKIPPED: unrecognized diff", file=sys.stderr)
        return
    path = RULES / rule["file"]
    # The published model link must describe the file checked locally.
    run("git", "diff", "--exit-code", "--quiet", "HEAD", "--", path)
    status = verify(path)
    if status == "UNKNOWN":
        print("SKIPPED: no proof or counterexample", file=sys.stderr)
        return
    if revision(endpoint) != before:
        raise ValueError("PR changed during verification")
    print(render(number, before[0], rule, status))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("number", type=int, help="LLVM pull request number")
    args = parser.parse_args()
    if args.number <= 0:
        parser.error("expected a positive PR number")
    try:
        review(args.number)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit(f"Review failed: {exc}")
