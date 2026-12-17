"""Check a GlobalISel TableGen rule or verify a live LLVM PR."""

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
GMIR = ROOT / ".lake/build/bin/gmir"
REPO = "https://github.com/lialan/lean-gmir"
LLVM = "https://github.com/llvm/llvm-project"


def run(*args):
    # Live IR verification may need to build LLVM twice. The verifier
    # enforces separate time limits for each build and proof.
    timeout = None if args[:2] == (GMIR, "verify") else 180
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=timeout)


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
    if (result["status"] not in ("PROVED", "REFUTED") or result.get("replay") != "ACCEPTED"
            or result.get("rewriteSHA256") != hashlib.sha256(path.read_bytes()).hexdigest()):
        raise ValueError("certificate replay mismatch")
    return result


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
