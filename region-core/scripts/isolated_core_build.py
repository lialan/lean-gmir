#!/usr/bin/env python3
"""Build and audit the Lean package `RegionCore` alone, in an empty directory.

The script never changes the repository. It writes only below `--work` and to `--out`.

1. It copies `region-core/lean/RegionCore.lean`, `region-core/lean/RegionCore/` and `lean-toolchain`
   to the root of `--work`. It writes a new `lakefile.toml` with the single library `RegionCore`.
   It copies `lake-manifest.json` only if the root package has a Lake dependency.
   It copies no file of `GMIR/`, `AMDGCN/`, `integration/` and no `Main*.lean`.
2. Import scan (text): each copied file must import only `RegionCore.*` or a library of the
   toolchain (`Init`, `Std`, `Lean`). The script records the Lake dependencies of the root package
   (`[[require]]` in the lakefile, `packages` in `lake-manifest.json`) with their revisions.
3. Source scan (text, comments and strings removed): no `sorry`, `native_decide`,
   `implemented_by`, `unsafe` or `axiom` token in a copied file or a copied test file.
4. `lake build`, then `LEAN_NUM_THREADS=4 lake env leanchecker RegionCore`.
5. Each `tests/Region*.lean` whose imports are all `RegionCore` modules is copied to
   `--work/tests/` and checked with `lake env lean`. Each `#print axioms` result must be a subset of
   `propext`, `Classical.choice`, `Quot.sound`. The number of results must equal the number of
   `#print axioms` commands in the file.

`--inject-import MODULE` adds the line `import MODULE` at the top of one copied file (the
`--inject-into` file, default `RegionCore/Coverage.lean`). Use it to show that the import scan fails.

Exit code: 0 if the verdict is `pass`. 1 if a step fails (the record names the step). 2 if an
argument is wrong. The JSON record is written in all cases except 2.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "region-core/lean"
TOOLCHAIN_LIBS = ("Init", "Std", "Lean")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorry", "native_decide", "implemented_by", "unsafe", "axiom")
FORBIDDEN_PATHS = ("GMIR", "AMDGCN", "integration")
LAKEFILE = """\
name = "region-core"
version = "0.1.0"
defaultTargets = ["RegionCore"]

[[lean_lib]]
name = "RegionCore"
"""

IMPORT_LINE = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)$")
PRINT_AXIOMS = re.compile(r"#print\s+axioms\b")
AXIOM_RESULT = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.S)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments(text):
    """Return `text` without Lean comments and string literals. Line breaks stay."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def imports(text):
    """Return the imported module names of a Lean file (comments removed first)."""
    found = []
    for line in strip_comments(text).splitlines():
        m = IMPORT_LINE.match(line)
        if m:
            found += m.group(1).split()
    return found


def allowed_import(module):
    root = module.split(".")[0]
    return root == "RegionCore" or root in TOOLCHAIN_LIBS


def forbidden_tokens(text):
    code = strip_comments(text)
    hits = []
    for word in FORBIDDEN:
        for m in re.finditer(r"(?<![\w'])" + word + r"(?![\w'!?])", code):
            hits.append({"token": word, "line": code.count("\n", 0, m.start()) + 1})
    return hits


def lake_dependencies():
    """Return the Lake dependencies of the root package, from the lakefile and the manifest."""
    deps = []
    toml = ROOT / "lakefile.toml"
    if toml.exists():
        for block in re.split(r"^\[\[", toml.read_text(), flags=re.M)[1:]:
            if block.startswith("require]]"):
                fields = dict(re.findall(r'^(\w+)\s*=\s*"([^"]*)"', block, re.M))
                deps.append({"source": "lakefile.toml", **fields})
    lean = ROOT / "lakefile.lean"
    if lean.exists():
        for m in re.finditer(r"^\s*require\s+(.*)$", lean.read_text(), re.M):
            deps.append({"source": "lakefile.lean", "text": m.group(1).strip()})
    manifest = ROOT / "lake-manifest.json"
    if manifest.exists():
        for pkg in json.loads(manifest.read_text()).get("packages", []):
            deps.append({"source": "lake-manifest.json", "name": pkg.get("name"),
                         "url": pkg.get("url"), "rev": pkg.get("rev"),
                         "inputRev": pkg.get("inputRev")})
    return deps


def run(cmd, cwd, env=None, log=None):
    start = time.monotonic()
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True,
                          env={**os.environ, **(env or {})})
    seconds = round(time.monotonic() - start, 2)
    if log is not None:
        with open(log, "a") as f:
            f.write(f"$ {' '.join(cmd)}  (cwd {cwd}, exit {proc.returncode}, {seconds} s)\n")
            f.write(proc.stdout + proc.stderr + "\n")
    return proc, seconds


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True).stdout.strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--work", required=True, type=Path,
                    help="new directory for the copy; it must not exist or must be empty")
    ap.add_argument("--out", required=True, type=Path, help="path of the JSON record")
    ap.add_argument("--log", type=Path, help="log of the command outputs (default: WORK/run.log)")
    ap.add_argument("--inject-import", metavar="MODULE",
                    help="add `import MODULE` to one copied file (negative check of the import scan)")
    ap.add_argument("--inject-into", default="RegionCore/Coverage.lean",
                    help="copied file (relative to WORK) that gets the injected import")
    ap.add_argument("--skip-tests", action="store_true", help="do not run the tests/Region*.lean files")
    args = ap.parse_args()

    work = args.work.resolve()
    if work.exists() and (not work.is_dir() or any(work.iterdir())):
        print(f"error: --work {work} exists and is not an empty directory", file=sys.stderr)
        return 2
    work.mkdir(parents=True, exist_ok=True)
    log = (args.log or work / "run.log").resolve()

    record = {
        "schema": "IsolatedCore.v1",
        "commit": git("rev-parse", "HEAD"),
        "dirty": git("status", "--porcelain", "--", "region-core/lean", "lean-toolchain",
                     "tests") != "",
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "work": str(work),
        "files": [],
        "externalDependencies": [],
        "injectedImport": None,
        "importScan": None,
        "sourceScan": None,
        "build": None,
        "leanchecker": None,
        "tests": [],
        "skippedTests": [],
        "failedStep": None,
        "verdict": "fail",
    }

    def finish(step=None):
        record["failedStep"] = step
        record["verdict"] = "fail" if step else "pass"
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(record, indent=2) + "\n")
        print(f"verdict: {record['verdict']}" + (f" (failed step: {step})" if step else ""))
        print(f"record: {args.out}")
        return 1 if step else 0

    # 1. Copy.
    copies = [(SRC / "RegionCore.lean", work / "RegionCore.lean"),
              (ROOT / "lean-toolchain", work / "lean-toolchain")]
    copies += [(p, work / p.relative_to(SRC)) for p in sorted((SRC / "RegionCore").rglob("*.lean"))]
    deps = lake_dependencies()
    record["externalDependencies"] = deps
    if deps:
        copies.append((ROOT / "lake-manifest.json", work / "lake-manifest.json"))
    for src, dst in copies:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    lakefile = work / "lakefile.toml"
    lakefile.write_text(LAKEFILE)
    if deps:
        print("warning: the root package has Lake dependencies; the new lakefile does not require "
              "them, so a build that needs one fails", file=sys.stderr)

    if args.inject_import:
        target = work / args.inject_into
        if not target.exists():
            print(f"error: --inject-into {args.inject_into} is not a copied file", file=sys.stderr)
            return 2
        target.write_text(f"import {args.inject_import}\n" + target.read_text())
        record["injectedImport"] = {"file": args.inject_into, "module": args.inject_import}

    lean_files = sorted(p for p in work.rglob("*.lean"))
    for p in sorted(work.rglob("*")):
        if p.is_file() and p != log:
            rel = p.relative_to(work).as_posix()
            record["files"].append({"path": rel, "sha256": sha256(p), "bytes": p.stat().st_size,
                                    "generated": p == lakefile})
    bad_paths = [f["path"] for f in record["files"]
                 if f["path"].split("/")[0] in FORBIDDEN_PATHS or re.match(r"Main.*\.lean$", f["path"])]
    if bad_paths:
        record["importScan"] = {"ok": False, "forbiddenPaths": bad_paths}
        return finish("copy")

    # 2. Import scan.
    outside = []
    for p in lean_files:
        for module in imports(p.read_text()):
            if not allowed_import(module):
                outside.append({"file": p.relative_to(work).as_posix(), "module": module})
    record["importScan"] = {"ok": not outside, "allowedRoots": ["RegionCore", *TOOLCHAIN_LIBS],
                            "outside": outside}
    if outside:
        for o in outside:
            print(f"import scan: {o['file']} imports {o['module']}", file=sys.stderr)
        return finish("import-scan")

    # 5 (selection). The test files whose imports are all RegionCore modules.
    tests = []
    for p in sorted((ROOT / "tests").glob("Region*.lean")):
        mods = imports(p.read_text())
        if mods and all(m.split(".")[0] == "RegionCore" for m in mods):
            tests.append(p)
        else:
            record["skippedTests"].append({"file": f"tests/{p.name}",
                                           "outside": [m for m in mods if m.split(".")[0] != "RegionCore"]})
    if args.skip_tests:
        record["skippedTests"] += [{"file": f"tests/{p.name}", "reason": "--skip-tests"} for p in tests]
        tests = []
    for p in tests:
        dst = work / "tests" / p.name
        dst.parent.mkdir(exist_ok=True)
        shutil.copy2(p, dst)
        record["files"].append({"path": f"tests/{p.name}", "sha256": sha256(dst),
                                "bytes": dst.stat().st_size, "generated": False})

    # 3. Source scan.
    hits = []
    for p in sorted(work.rglob("*.lean")):
        for h in forbidden_tokens(p.read_text()):
            hits.append({"file": p.relative_to(work).as_posix(), **h})
    record["sourceScan"] = {"ok": not hits, "tokens": list(FORBIDDEN), "hits": hits}
    if hits:
        for h in hits:
            print(f"source scan: {h['file']}:{h['line']}: {h['token']}", file=sys.stderr)
        return finish("source-scan")

    # 4. Build and kernel re-check.
    versions = {}
    for tool in ("lake", "lean"):
        proc, _ = run([tool, "--version"], work)
        versions[tool] = (proc.stdout + proc.stderr).strip()
    record["toolVersions"] = versions
    proc, seconds = run(["lake", "build"], work, log=log)
    record["build"] = {"command": "lake build", "exit": proc.returncode, "seconds": seconds,
                       "tail": (proc.stdout + proc.stderr).strip().splitlines()[-3:]}
    if proc.returncode:
        print(proc.stdout + proc.stderr, file=sys.stderr)
        return finish("build")
    proc, seconds = run(["lake", "env", "leanchecker", "RegionCore"], work,
                        env={"LEAN_NUM_THREADS": "4"}, log=log)
    record["leanchecker"] = {"command": "LEAN_NUM_THREADS=4 lake env leanchecker RegionCore",
                             "exit": proc.returncode, "seconds": seconds,
                             "output": (proc.stdout + proc.stderr).strip().splitlines()[-5:]}
    if proc.returncode:
        print(proc.stdout + proc.stderr, file=sys.stderr)
        return finish("leanchecker")

    # 5. Tests.
    failed = False
    for p in tests:
        rel = f"tests/{p.name}"
        proc, seconds = run(["lake", "env", "lean", rel], work, log=log)
        text = proc.stdout + proc.stderr
        expected = len(PRINT_AXIOMS.findall(strip_comments(p.read_text())))
        results = [{"name": m.group(1),
                    "axioms": [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]}
                   for m in AXIOM_RESULT.finditer(text)]
        extra = sorted({a for r in results for a in r["axioms"]} - ALLOWED_AXIOMS)
        ok = proc.returncode == 0 and len(results) == expected and not extra
        failed |= not ok
        record["tests"].append({"file": rel, "exit": proc.returncode, "seconds": seconds,
                                "printAxioms": expected, "results": len(results),
                                "disallowedAxioms": extra, "axioms": results, "ok": ok})
        if not ok:
            print(f"test {rel}: exit {proc.returncode}, {len(results)}/{expected} axiom results, "
                  f"disallowed {extra}\n{text[-2000:]}", file=sys.stderr)
    if failed:
        return finish("tests")
    return finish()


if __name__ == "__main__":
    sys.exit(main())
