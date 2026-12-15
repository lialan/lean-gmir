"""Check a GlobalISel TableGen rule or draft a local LLVM review."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __package__:
    from . import tablegen
else:
    import tablegen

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


def verify_mir(path, cert):
    result = json.loads(run(GMIR, "prove", path, "--certificate", cert))
    if result["status"] == "UNKNOWN":
        return result
    replay = json.loads(run(GMIR, "replay", cert, "--rewrite", path))
    if (replay["replay"] != "ACCEPTED" or replay["status"] != result["status"]
            or replay["status"] not in ("PROVED", "REFUTED")):
        raise ValueError("certificate replay mismatch")
    return replay


def verify(path):
    if path.suffix == ".lean":
        output = run("lake", "env", "lean", path)
        if output.strip() != "'verified' depends on axioms: [propext, Classical.choice, Quot.sound]":
            raise ValueError("unexpected proof audit output")
        return "PROVED"

    with tempfile.TemporaryDirectory() as tmp:
        cert = Path(tmp) / "check.gmir"
        replay = verify_mir(path, cert)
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


def check_direction(path, text):
    with path.open("x") as f:
        f.write(text)
    result = verify_mir(path, path.with_suffix(".gmir"))
    status = result["status"]
    if status == "REFUTED":
        proof = result["proof"]
        inputs = ", ".join(f"{k} = {v[0]}" for k, v in proof["witness"].items())
        src, dst = proof["observed"]["outputs"][0]
        return f"{status} ({inputs}, {src} => {dst})"
    return status


def check_tablegen(llvm, rev, selector, out):
    db = tablegen.records(llvm, rev)
    rules = tablegen.members(db, selector)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)

    def check_rule(name):
        try:
            inputs, src, dst = tablegen.extract(db[name])
        except (KeyError, ValueError) as exc:
            return False, f"**`{name}`** — UNSUPPORTED ({exc})"
        text = inputs + src + "=>\n" + dst
        forward = check_direction(out / f"{name}.mir", text)
        reverse = check_direction(out / f"{name}-reverse.mir", inputs + dst + "=>\n" + src)
        return (forward == reverse == "PROVED",
                f"**`{name}`** — forward {forward}, reverse {reverse}\n\n```llvm\n{text}```")

    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(check_rule, rules))
    proved = sum(ok for ok, _ in results)
    details = [detail for _, detail in results]
    origin = (f"[Combine.td]({LLVM}/blob/{rev}/llvm/include/{tablegen.COMBINE})"
              if rev else "local Combine.td")
    summary = f"We used [`lean-gmir`]({REPO}) to check `{selector}` from {origin}"
    summary += (" and found no correctness issues in the extracted GlobalISel rewrites."
                if proved == len(rules) else ". Some checks did not establish equivalence.")
    summary += (f"\n\n**{proved}/{len(rules)}** scalar `i1` rewrites proved equivalent in both directions, "
                "including poison inputs. Matcher behavior and target legality are outside the proof.")
    report = [summary, "<details>\n<summary>Extracted GMIR and certificate replay results</summary>",
              *details, "</details>"]
    if rev:
        version = run("git", "rev-parse", "HEAD").strip()
        report.append(f"""<details>
<summary>Reproduce with llvm-tblgen on PATH</summary>

From a [lean-gmir checkout]({REPO}/tree/{version}) with the LLVM commit available in `$LLVM`

```sh
git checkout {version}
lake build
python3 -S bot/review.py --llvm "$LLVM" --rev {rev} --rule {selector} --out checks
```

</details>""")
    return "\n\n".join(report), proved == len(rules)


def review(number, llvm=None, selector=None, out=None):
    endpoint = f"repos/llvm/llvm-project/pulls/{number}"
    before = revision(endpoint)
    diff = run("gh", "api", "--hostname", "github.com", endpoint,
               "-H", "Accept: application/vnd.github.diff")
    catalog = json.loads((ROOT / "bot/catalog.json").read_text())
    rule = catalog.get(fingerprint(diff))
    if llvm:
        selector = selector or (rule or {}).get("group")
        if not selector:
            raise ValueError("specify a TableGen rule or group with --rule")
        with tempfile.TemporaryDirectory() as tmp:
            report, success = check_tablegen(llvm, before[0], selector, out or Path(tmp))
        if revision(endpoint) != before:
            raise ValueError("PR changed during verification")
        print(report)
        return 0 if success else 1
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
    parser.add_argument("number", nargs="?", type=int, help="LLVM pull request number")
    parser.add_argument("--llvm", type=Path, help="local llvm-project repository")
    parser.add_argument("--rule", help="GICombineRule or GICombineGroup name")
    parser.add_argument("--rev", help="full LLVM commit SHA (defaults to working tree without a PR)")
    parser.add_argument("--out", type=Path, help="save generated MIR and certificates here")
    args = parser.parse_args()
    if args.number is not None and args.number <= 0:
        parser.error("expected a positive PR number")
    try:
        if args.number is None:
            if not args.llvm or not args.rule:
                parser.error("expected a PR number or --llvm and --rule")
            with tempfile.TemporaryDirectory() as tmp:
                report, success = check_tablegen(args.llvm, args.rev, args.rule, args.out or Path(tmp))
            print(report)
            sys.exit(0 if success else 1)
        if args.rev or ((args.rule or args.out) and not args.llvm):
            parser.error("PR mode takes its revision from GitHub and requires --llvm for extraction")
        sys.exit(review(args.number, args.llvm, args.rule, args.out))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit(f"Review failed: {exc}")
