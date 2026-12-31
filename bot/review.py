"""Check a GlobalISel TableGen rule or verify a live LLVM PR."""

import argparse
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
GMIR = ROOT / ".lake/build/bin/gmir"
REPO = "https://github.com/lialan/lean-gmir"
LLVM = "https://github.com/llvm/llvm-project"


def run(*args):
    # Live IR verification may need to build LLVM twice. The verifier
    # enforces separate time limits for each build and proof.
    verify = args[:2] == (GMIR, "verify")
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, timeout=None if verify else 180)
    # With exit code 9 the report is complete, and the rows name each replay that did not finish.
    if result.returncode not in ((0, 9) if verify else (0,)):
        raise subprocess.CalledProcessError(result.returncode, args, result.stdout)
    return result.stdout


def revision(endpoint):
    info = json.loads(run("gh", "api", "--hostname", "github.com", endpoint))
    head, base = info["head"]["sha"], info["base"]["sha"]
    if not all(re.fullmatch("[0-9a-f]{40}", sha) for sha in (head, base)):
        raise ValueError("invalid GitHub revision")
    return head, base


def verify_mir(rewrites):
    """Run one native batch and retain the replayed certificates by rule name."""
    if not rewrites:
        return {}
    for path, text in rewrites.items():
        with path.open("x") as f:
            f.write(text)
    with tempfile.TemporaryDirectory() as tmp:
        batch = Path(tmp) / "batch"
        rows = json.loads(run(GMIR, "verify", *rewrites, "--output", batch))["results"]
        results = {}
        for (path, text), row in zip(rewrites.items(), rows, strict=True):
            digest = hashlib.sha256(text.encode()).hexdigest()
            if row.get("file") != str(path) or row.get("rewrite") != digest + ".mir":
                raise ValueError("rewrite batch mismatch")
            # An open row has no certificate.
            if row["status"] not in ("UNKNOWN", "TIMEOUT"):
                if (row["status"] not in ("PROVED", "LICENSED", "REFUTED") or row.get("replay") not in ("ACCEPTED", "NOT_FINISHED")
                        or row.get("certificate") != digest + ".gmir"):
                    raise ValueError("certificate replay mismatch")
                # The proof of a LICENSED row, and of no other row, uses fast-math flags.
                if (row["status"] == "LICENSED") != bool(row.get("licence", {}).get("flags")):
                    raise ValueError("licence mismatch")
                if row["replay"] == "ACCEPTED":
                    with path.with_suffix(".gmir").open("xb") as f:
                        f.write((batch / row["certificate"]).read_bytes())
            results[path] = row
        return results


def direction(result):
    status = result["status"]
    # Without an accepted replay the verdict does not count, and the report does not have the certificate.
    if result.get("replay") == "NOT_FINISHED":
        return f"REPLAY NOT FINISHED ({status}, {result['replayReason']})"
    if status == "REFUTED":
        proof = result["counterexample"]
        inputs = ", ".join(f"{k} = {v}" for k, v in proof["witness"].items())
        src, dst = proof["observed"]["outputs"][0]
        return f"{status} ({inputs}, {src} => {dst})"
    if status == "LICENSED":
        return f"{status} (fast-math flags: {', '.join(result['licence']['flags'])})"
    return status


def check_tablegen(llvm, rev, selector, out):
    rules = tablegen.extract(GMIR, llvm, selector, rev)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    rewrites = {}
    for rule in rules:
        if "reason" not in rule:
            name = rule["name"]
            rewrites[out / f"{name}.mir"] = rule["forward"]
            rewrites[out / f"{name}-reverse.mir"] = rule["reverse"]
    results = verify_mir(rewrites)
    details = []
    proved = licensed = 0
    for rule in rules:
        name = rule["name"]
        if "reason" in rule:
            details.append(f"**`{name}`** — UNSUPPORTED ({rule['reason']})")
            continue
        forward = direction(results[out / f"{name}.mir"])
        reverse = direction(results[out / f"{name}-reverse.mir"])
        proved += forward == reverse == "PROVED"
        sides = [results[out / f"{name}{side}.mir"] for side in ("", "-reverse")]
        statuses = {row["status"] for row in sides}
        licensed += ("LICENSED" in statuses <= {"PROVED", "LICENSED"}
                     and all(row.get("replay") != "NOT_FINISHED" for row in sides))
        details.append(f"**`{name}`** — forward {forward}, reverse {reverse}\n\n"
                       f"```llvm\n{rule['forward']}```")
    origin = (f"[Combine.td]({LLVM}/blob/{rev}/llvm/include/{tablegen.COMBINE})"
              if rev else "local Combine.td")
    summary = f"We used [`lean-gmir`]({REPO}) to check `{selector}` from {origin}"
    summary += (" and found no correctness issues in the extracted GlobalISel rewrites."
                if proved == len(rules) else ". Some checks did not establish equivalence.")
    summary += (f"\n\n**{proved}/{len(rules)}** scalar `i1` rewrites proved equivalent in both directions, "
                "including poison inputs. Matcher behavior and target legality are outside the proof.")
    if licensed:
        summary += (f"\n\n**{licensed}/{len(rules)}** other rewrites are LICENSED. Their proofs use the fast-math "
                    "flags that the results name, so they do not count as proved.")
    report = [summary, "<details>\n<summary>Extracted GMIR and certificate replay results</summary>",
              *details, "</details>"]
    if rev:
        version = run("git", "rev-parse", "HEAD").strip()
        report.append(f"""<details>
<summary>Reproduce with the native LLVM backend</summary>

[Install lean-gmir]({REPO}/blob/{version}/docs/install.md) at `{version}`.
From that checkout with the LLVM commit available in `$LLVM`, run

```sh
python3 -S bot/review.py --llvm "$LLVM" --rev {rev} --rule {selector} --out checks
```

</details>""")
    return "\n\n".join(report), proved == len(rules)


def review(number, llvm=None, selector=None, out=None):
    if not llvm:
        print(run(GMIR, "verify", "--pr", str(number)).strip())
        return 0
    if not selector:
        raise ValueError("specify a TableGen rule or group with --rule")
    endpoint = f"repos/llvm/llvm-project/pulls/{number}"
    before = revision(endpoint)
    with tempfile.TemporaryDirectory() as tmp:
        report, success = check_tablegen(llvm, before[0], selector, out or Path(tmp))
    if revision(endpoint) != before:
        raise ValueError("PR changed during verification")
    print(report)
    return 0 if success else 1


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
