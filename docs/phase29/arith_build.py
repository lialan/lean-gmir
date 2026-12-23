#!/usr/bin/env python3
"""Build the pinned lean-rj-arith commit from its Git objects and audit the theorems that the inventory cites (29G01).

    python3 -B docs/phase29/arith_build.py ARITH_CHECKOUT OUTPUT [--jobs N]

ARITH_CHECKOUT is any repository that has the pinned commit. It is only read. OUTPUT is a new directory, or one that this
script made. The result is OUTPUT/result.json: the identities, the build, the axioms of each cited theorem, and the
comparison of the library with two independent references. `freeze.py` compares the record in
arith-build.json with the citations, so a new citation needs a new run of this script.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ARITH = "30ccaa4bfec9b91752ea7ec1a473c90ba8d68914"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CITE = re.compile(r"`(thm|def) arith (RjArith/[\w/]+)\.lean:(\d+) ([^\s`]+)`")


def git(repo, *args, data=None):
    run = subprocess.run(["git", "--no-optional-locks", "-C", str(repo), *args], input=data, capture_output=True)
    if run.returncode:
        sys.exit(f"git {' '.join(args)}: {run.stderr.decode(errors='replace').strip()}")
    return run.stdout


def export(repo, out):
    """Write each file of the commit. The working tree of the checkout is not used."""
    rows = [x.split(None, 3) for x in git(repo, "ls-tree", "-r", "--full-tree", ARITH).decode().splitlines()]
    data = git(repo, "cat-file", "--batch", data="".join(f"{r[2]}\n" for r in rows).encode())
    at = 0
    for mode, kind, blob, name in rows:
        end = data.index(b"\n", at)
        found, what, size = data[at:end].split()
        if found.decode() != blob or what != b"blob" or kind != "blob" or mode not in ("100644", "100755"):
            sys.exit(f"unexpected object {name}")
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data[end + 1:end + 1 + int(size)])
        path.chmod(int(mode[3:], 8))
        at = end + 1 + int(size) + 1
    return git(repo, "rev-parse", ARITH + "^{tree}").decode().strip()


def cited():
    text = (HERE / "assets.md").read_text()
    return sorted({(kind, module.replace("/", "."), name, int(line)) for kind, module, line, name in CITE.findall(text)})


def full_name(source, name, line):
    """The declaration name with the namespaces that are open at the line."""
    stack = []
    for text in source.splitlines()[:line - 1]:
        if m := re.match(r"(namespace|section)\b ?([\w.]*)", text):
            stack.append(m.groups())
        elif re.match(r"end\b", text) and stack:
            stack.pop()
    return ".".join([n for kind, n in stack if kind == "namespace"] + [name])


def run(argv, cwd, log, env):
    start = time.monotonic()
    with open(log, "w") as f:
        code = subprocess.run(argv, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, env=env).returncode
    return code, round(time.monotonic() - start, 1)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("checkout", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    out, src = a.output.resolve(), a.output.resolve() / "src"
    mark = out / "commit"
    if out.exists() and (not mark.exists() or mark.read_text() != ARITH):
        sys.exit(f"{out} exists and is not a directory of this script")
    out.mkdir(parents=True, exist_ok=True)
    mark.write_text(ARITH)
    tree = export(a.checkout, src)
    if (src / "lean-toolchain").read_text() != (HERE.parents[1] / "lean-toolchain").read_text().strip() + "\n":
        sys.exit("the two projects have different Lean toolchains")
    env = dict(os.environ, LEAN_NUM_THREADS=str(a.jobs))
    result = {"commit": ARITH, "tree": tree, "toolchain": (src / "lean-toolchain").read_text().strip(),
              "lean": subprocess.run(["lean", "--version"], cwd=src, capture_output=True, text=True).stdout.strip()}
    code, seconds = run(["lake", "build", "RjArith"], src, out / "build.log", env)
    log = (out / "build.log").read_text()
    result["build"] = {"target": "RjArith", "exit": code, "seconds": seconds, "jobs": a.jobs,
                       "sorryWarnings": log.count("declaration uses 'sorry'"), "olean": len(list((src / ".lake/build/lib").rglob("*.olean")))}
    if code == 0:
        rows = cited()
        names = [full_name((src / (m.replace(".", "/") + ".lean")).read_text(), n, line) for _, m, n, line in rows]
        text = "".join(f"import {m}\n" for m in sorted({r[1] for r in rows}))
        # A private declaration has no name outside its file.
        text += "".join(f"#check @{n}\n#print axioms {n}\n" for n in names)
        (out / "Audit.lean").write_text(text)
        code, _ = run(["lake", "env", "lean", str(out / "Audit.lean")], src, out / "axioms.log", env)
        said = (out / "axioms.log").read_text()
        audit = {}
        for (kind, module, _, _), name in zip(rows, names):
            m = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", said)
            axioms = None if not m else sorted(re.sub(r"\s", "", m[2] or "").split(",")) if m[2] else []
            native = [x for x in axioms or [] if x not in STANDARD]
            audit[name] = {"kind": kind, "module": module, "axioms": [x for x in axioms or [] if x in STANDARD],
                           "other": len(native), "example": native[:1]} if m else {"kind": kind, "module": module, "axioms": None}
        result["audit"] = {"exit": code, "declarations": audit}
    # Two references that share no code with the library: exact fractions in Python, and the arithmetic of the host processor.
    # The library has the programs that read them.
    if result["build"]["exit"] == 0:
        host = subprocess.run(["cc", "-O2", str(src / "oracle/host_ieee/gen.c"), "-o", str(out / "host_ieee"), "-lm"],
                              capture_output=True, text=True)
        if host.returncode:
            sys.exit(host.stderr)
        makers = {"round_ref": [sys.executable, "-I", str(src / "oracle/round_ref/gen.py"), "60000", "29"],
                  "host_ieee": [str(out / "host_ieee"), "60000"]}
        result["references"] = {}
        for name, argv in makers.items():
            cases = subprocess.run(argv, capture_output=True)
            (out / f"{name}.txt").write_bytes(cases.stdout)
            code, seconds = run(["lake", "env", "lean", "--run", f"oracle/{name}/check.lean", str(out / f"{name}.txt")],
                                src, out / f"{name}.log", env)
            result["references"][name] = {"generatorExit": cases.returncode, "exit": code, "seconds": seconds,
                                          "sha256": hashlib.sha256(cases.stdout).hexdigest(),
                                          "last": (out / f"{name}.log").read_text().strip().splitlines()[-1:]}
    (out / "result.json").write_text(json.dumps(result, indent=1) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "audit"}))
    return int(result["build"]["exit"] != 0 or result["audit"]["exit"] != 0 or
               any(r["exit"] or r["generatorExit"] for r in result["references"].values()))


if __name__ == "__main__":
    sys.exit(main())
