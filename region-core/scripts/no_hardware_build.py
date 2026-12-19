#!/usr/bin/env python3
"""S15 check: remove all hardware libraries and optional experiments, then build and replay the main flow.

The script never changes the repository. It copies the tracked files (`git ls-files`, no .lake) into
a work directory and changes only the copy:

1. It deletes AMDGCN.lean and its [[lean_lib]] entry.
2. It computes the GMIR modules that the main flow needs: the import closure of the seeds below.
   It removes every other import from GMIR.lean and deletes the files of the removed modules, so
   that a hidden dependency fails the build or a Lean check.
3. It patches Main.lean so that the three AMDGCN uses give a "not built" error (see VARIANTS).
4. It runs `lake build`, then `gmir diff` on fixtures, each followed by `gmir replay --strict`.

Seeds of the closure:
* the modules that Main.lean imports directly (not the GMIR umbrella, not AMDGCN);
* the GMIR declarations that Main.lean names through the umbrella (`checkedRules` is expanded);
* the GMIR declarations named in the Lean text that the region renderer always generates: the
  strings in integration/region_*.py, and the module constants that it reaches (for example
  bitwise.BIT_TACTICS and proof.WORDSYM_THEOREMS). The renderer imports only the `GMIR` umbrella,
  so the import line alone does not tell which modules it needs.
Proof templates inside functions of other integration modules (proof.py, models.py, ...) are used
only for some DAGs. The modules that only they name are reported as `conditionalOnly`, with the
Python call chain. They are removed: a certificate that uses such a template fails the Lean check.

A text index of the GMIR sources maps a name to its module. The build and the flow are the test.

Two variants are built (VARIANTS). Exit code 0 only if the 'generic' variant builds and every flow
step has its expected result, and the 'error' variant builds.
"""
import argparse
import ast
from collections import deque
import difflib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve()
MARKER = ".no-hardware-tree"
AMDGCN_PREFIX = "G_INTRINSIC:amdgcn-"

# Target-specific modules. A module in this table that stays in the closure is reported under
# `stillRequired`, with the chain that pulls it in.
TARGET = {
    "AMDGCN": "AMDGPU gfx1100 intrinsic adapter (separate lean_lib)",
    "GMIR.AArch64": "AArch64", "GMIR.X86": "X86", "GMIR.Mips": "MIPS",
    "GMIR.AMDGPUState": "AMDGPU state", "GMIR.WaveExit": "AMDGPU wave exit",
    "GMIR.InlineAsm": "inline assembly contracts", "GMIR.Selection": "AArch64 instruction selection",
    "GMIR.Policies": "target selection and wave policies", "GMIR.Med3": "AMDGPU MED3",
    "GMIR.Legalizer": "RISC-V and AMDGPU legalizer cases", "GMIR.ScalableInsert": "RISC-V scalable vectors",
    "GMIR.PtrMask": "AMDGPU buffer descriptor masks",
}
TARGET_WORDS = re.compile(r"AMDGPU|AArch64|X86|x86|RISC-V|RV32|RV64|MIPS|gfx\d+|SGPR|VGPR|\bEXEC\b|wave-wide")

DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                  r"(def|theorem|lemma|abbrev|structure|inductive|class|instance|opaque|axiom)\s+"
                  r"([^\s:(\[{]+)")
IDENT = re.compile(r"(?<![\w.'`])(?:_root_\.)?[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def run(cmd, cwd, env, out=None, timeout=None):
    start = time.monotonic()
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, text=True, capture_output=True, timeout=timeout)
    seconds = round(time.monotonic() - start, 1)
    if out:
        with open(out, "a") as f:
            f.write(f"$ {' '.join(map(str, cmd))}\n# exit {p.returncode}, {seconds} s\n{p.stdout}{p.stderr}\n")
    return p, seconds


# ---------------------------------------------------------------- copy

def fresh_work(work):
    """Create an empty work directory. Delete an old one only if this script made it."""
    if work.exists():
        if not (work / MARKER).exists():
            sys.exit(f"refusing to delete {work}: it has no {MARKER} file")
        shutil.rmtree(work)
    work.mkdir(parents=True)
    (work / MARKER).write_text("created by no_hardware_build.py\n")


def copy_tracked(repo, work):
    work.mkdir(parents=True)
    names = subprocess.run(["git", "-C", str(repo), "ls-files", "-z"], check=True, capture_output=True).stdout
    count = 0
    for name in names.decode().split("\0"):
        if not name or name.startswith(".lake/"):
            continue
        src = repo / name
        if not src.exists() and not src.is_symlink():
            continue  # deleted in the working tree
        dst = work / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst, follow_symlinks=False)
        count += 1
    return count


# ---------------------------------------------------------------- module graph and declarations

def module_files(root):
    """Map every module of the GMIR and RegionCore libraries to its file."""
    files = {"GMIR": root / "GMIR.lean"}
    for p in sorted((root / "GMIR").rglob("*.lean")):
        files["GMIR." + ".".join(p.relative_to(root / "GMIR").with_suffix("").parts)] = p
    base = root / "region-core/lean"
    for p in sorted(base.rglob("*.lean")):
        files[".".join(p.relative_to(base).with_suffix("").parts)] = p
    return files


def imports(path):
    return re.findall(r"^import\s+(\S+)", path.read_text(), re.M)


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def declarations(name, path):
    """Full names declared in one file. A text index: namespaces and `end` are tracked."""
    found = []
    stack = []
    for line in strip_comments(path.read_text()).splitlines():
        s = line.strip()
        m = re.match(r"namespace\s+(\S+)", s)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r"section(?:\s+(\S+))?\s*$", s)
        if m:
            stack.append(("section", m.group(1)))
            continue
        m = re.match(r"end(?:\s+(\S+))?\s*$", s)
        if m:
            if stack:
                stack.pop()
            continue
        m = DECL.match(line)
        if m:
            decl = m.group(2)
            if decl.startswith("_root_."):
                full = decl[len("_root_."):]
            else:
                ns = ".".join(x for x in stack if isinstance(x, str))
                full = f"{ns}.{decl}" if ns else decl
            found.append(full)
    return found


def index(files, modules):
    table = {}
    for m in modules:
        for full in declarations(m, files[m]):
            table.setdefault(full, set()).add(m)
    return table


def closure(graph, seeds):
    """Import closure with one parent for each module, for chains."""
    parent = {s: None for s in seeds}
    queue = deque(seeds)
    while queue:
        m = queue.popleft()
        for d in graph.get(m, ()):
            if d not in parent:
                parent[d] = m
                queue.append(d)
    return parent


def chain(parent, m):
    out = [m]
    while parent.get(out[-1]):
        out.append(parent[out[-1]])
    return list(reversed(out))


def resolve(tokens, table, opens, local=()):
    """Resolve identifiers to (token, declaration, modules). Only exact full-name matches count."""
    hits = {}
    for t in sorted(set(tokens)):
        if t in local:
            continue
        t0 = t.removeprefix("_root_.")
        candidates = [t0] + [f"{o}.{t0}" for o in opens]
        # `x.f` can be method notation on a value; also try every proper suffix of the name.
        parts = t0.split(".")
        for k in range(1, len(parts)):
            rest = ".".join(parts[k:])
            candidates += [f"{o}.{rest}" for o in opens if "." in rest]
        for c in candidates:
            if c in table:
                hits.setdefault(c, (t, sorted(table[c])))
                break
        else:
            # A bare name inside a qualified f-string (`WordSym.{name}`): accept a unique suffix
            # match, for names that cannot be English words (an underscore or an inner capital).
            if "." not in t0 and re.search(r"_|[a-z][A-Z]", t0):
                ends = [c for c in table if c.endswith("." + t0)]
                if len(ends) == 1:
                    hits.setdefault(ends[0], (t, sorted(table[ends[0]])))
    return hits


LOG_CALLS = {"require", "demand", "Rejected", "Invalid", "Unsupported", "RegionError", "ValueError", "log",
             "print", "AssertionError", "RuntimeError", "KeyError", "TypeError"}


def python_defs(path):
    """Top-level names of a Python module, and every import alias in it."""
    tree = ast.parse(path.read_text())
    defs, aliases = {}, {}
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            defs[node.name] = node
        elif isinstance(node, (ast.Assign, ast.AnnAssign)):
            for t in node.targets if isinstance(node, ast.Assign) else [node.target]:
                if isinstance(t, ast.Name):
                    defs[t.id] = node.value
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                aliases[a.asname or a.name] = (a.name, None)
        elif isinstance(node, ast.ImportFrom) and node.module:
            for a in node.names:
                aliases[a.asname or a.name] = (node.module, a.name)
    return defs, aliases


def strings(node):
    """String constants below a node. Docstrings and the text of errors are not Lean text."""
    skip = set()
    for n in ast.walk(node):
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.body and isinstance(n.body[0], ast.Expr) \
                and isinstance(n.body[0].value, ast.Constant):
            skip.add(id(n.body[0].value))
        if isinstance(n, ast.Call):
            f = n.func.id if isinstance(n.func, ast.Name) else n.func.attr if isinstance(n.func, ast.Attribute) else ""
            if f in LOG_CALLS:
                for a in n.args[1:] if f in ("require", "demand") else n.args:
                    skip.update(id(x) for x in ast.walk(a))
    return [n.value for n in ast.walk(node)
            if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in skip]


def rendered_text(root, module, roots=None):
    """Lean text that `module` can render: the strings of every integration function and constant
    reachable from `roots` (default: all top-level names of `module`), across integration modules."""
    cache = {}

    def load(mod):
        if mod not in cache:
            path = root / "integration" / (mod + ".py")
            cache[mod] = python_defs(path) if path.is_file() else ({}, {})
        return cache[mod]

    start = [(module, n) for n in (roots or load(module)[0])]
    work = deque(start)
    parent = {x: None for x in start}
    out = {}
    while work:
        here = mod, name = work.popleft()
        defs, aliases = load(mod)
        node = defs.get(name)
        if node is None:
            continue
        found = strings(node)
        if found:
            path, x = [], here
            while x:
                path.append(f"{x[0]}.{x[1]}")
                x = parent[x]
            kind = "function" if isinstance(node, (ast.FunctionDef, ast.ClassDef)) else "constant"
            out[f"integration/{mod}.py:{name}"] = dict(strings=found, kind=kind, module=mod,
                                                       chain=list(reversed(path)))
        nexts = []
        for n in ast.walk(node):
            if isinstance(n, ast.Name):
                if n.id in defs:
                    nexts.append((mod, n.id))
                elif n.id in aliases and aliases[n.id][1]:
                    nexts.append(aliases[n.id])
            elif isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id in aliases:
                target = aliases[n.value.id]
                if target[1] is None:
                    nexts.append((target[0], n.attr))
            elif isinstance(n, ast.Attribute) and isinstance(n.value, ast.Attribute) \
                    and isinstance(n.value.value, ast.Name) and n.value.value.id in aliases:
                # proof.bitwise.BIT_TACTICS: a module imported by an imported module.
                outer = aliases[n.value.value.id]
                if outer[1] is None:
                    inner = load(outer[0])[1].get(n.value.attr)
                    if inner and inner[1] is None:
                        nexts.append((inner[0], n.attr))
        for x in nexts:
            if x not in parent:
                parent[x] = here
                work.append(x)
    return out


def compute_closure(root):
    files = module_files(root)
    graph = {m: [d for d in imports(p) if d in files or d == "AMDGCN"] for m, p in files.items()}
    umbrella = [d for d in imports(files["GMIR"])]
    behind = closure(graph, umbrella)  # every module the umbrella reaches
    table = index(files, [m for m in behind if m.startswith("GMIR.")])
    seeds = {}  # module -> reason

    # (a) Rendered import lines, from every Python module that renders Lean for the region flow.
    rendered_imports = {}
    for p in sorted((root / "integration").glob("region_*.py")) + [root / "integration/proof.py"]:
        for m in re.findall(r"""["'\n]import ((?:GMIR|RegionCore|AMDGCN)[\w.]*)""", p.read_text()):
            rendered_imports.setdefault(m, set()).add(p.name)
    for m, where in sorted(rendered_imports.items()):
        if m not in ("GMIR", "AMDGCN"):
            seeds.setdefault(m, f"rendered `import {m}` in {', '.join(sorted(where))}")

    # (b) Main.lean: direct imports and the declarations it names through the umbrella.
    main = (root / "Main.lean").read_text()
    for m in imports(root / "Main.lean"):
        if m not in ("GMIR", "AMDGCN"):
            seeds.setdefault(m, "Main.lean imports it")
    main_code = strip_comments(re.sub(r'"(?:[^"\\]|\\.)*"', '""', main))
    local = set(re.findall(r"^(?:def|structure|abbrev)\s+(\S+)", main, re.M))
    # checkedRules is defined in GMIR.lean itself. Main needs it, so its parts are seeds too.
    checked = re.search(r"^def GMIR\.checkedRules :=(.*?)(?=^\S|\Z)", files["GMIR"].read_text(), re.M | re.S)
    named = {"Main.lean": IDENT.findall(main_code)}
    if checked and "checkedRules" in main_code:
        named["GMIR.checkedRules (used by Main.theoremIndex)"] = IDENT.findall(checked.group(1))
    # (c) The Lean text that the region renderer generates. Follow every integration function and
    # constant that region_program.py reaches. Text in region_*.py, and module constants (such as
    # bitwise.BIT_TACTICS and proof.WORDSYM_THEOREMS), is rendered for every input: it seeds the
    # closure. Text inside a function of another module (proof.py, models.py, selection.py, ...)
    # is a proof template that the renderer uses only for some DAGs: it is reported as conditional.
    renderers = rendered_text(root, "region_program")
    always = {}
    for where, r in renderers.items():
        tokens = IDENT.findall("\n".join(r["strings"]))
        if r["module"].startswith("region_") or r["kind"] == "constant":
            named[where] = tokens
        else:
            always.setdefault("conditional", []).append((where, r, tokens))
    evidence = {}
    for source, tokens in named.items():
        hits = resolve(tokens, table, ["GMIR"], local if source == "Main.lean" else ())
        for decl, (token, mods) in sorted(hits.items()):
            for m in mods:
                evidence.setdefault(m, []).append(f"{source}: {token} -> {decl}")
                seeds.setdefault(m, f"{source} names {decl}")
    conditional = {}
    for where, r, tokens in always.get("conditional", []):
        for decl, (token, mods) in sorted(resolve(tokens, table, ["GMIR"]).items()):
            for m in mods:
                conditional.setdefault(m, dict(declaration=decl, template=where, pythonChain=r["chain"]))
    parent = closure(graph, sorted(seeds))
    kept = sorted(m for m in parent if m.startswith("GMIR."))
    conditional = {m: dict(c, importChain=chain(closure(graph, [m]), m)) for m, c in sorted(conditional.items())
                   if m not in parent}
    return dict(conditional=conditional, renderers=sorted(renderers), files=files, graph=graph, umbrella=umbrella, seeds=seeds, evidence=evidence, parent=parent,
                kept=kept, rendered_imports={k: sorted(v) for k, v in rendered_imports.items()})


# ---------------------------------------------------------------- strip the copy

def unified(before, after, name):
    return "".join(difflib.unified_diff(before.splitlines(True), after.splitlines(True), "a/" + name, "b/" + name))


def strip(work, info, decode):
    files, kept, parent = info["files"], set(info["kept"]), info["parent"]
    patches = {}
    # 1. AMDGCN library.
    lake = work / "lakefile.toml"
    old = lake.read_text()
    new = re.sub(r'\[\[lean_lib\]\]\nname = "AMDGCN"\n(?:[^\[\n][^\n]*\n)*\n?', "", old)
    if new == old:
        sys.exit("lakefile.toml: no AMDGCN lean_lib entry found")
    lake.write_text(new)
    patches["lakefile.toml"] = unified(old, new, "lakefile.toml")
    amdgcn_in_closure = "AMDGCN" in parent
    if not amdgcn_in_closure:
        (work / "AMDGCN.lean").unlink()

    # 2. Main.lean: the three uses of AMDGCN give a clear error.
    main = work / "Main.lean"
    old = main.read_text()
    msg = "AMDGCN not built: hardware libraries are removed in this build"
    if decode == "error":
        decoded = f'(throw "{msg} (decode)" : Result Rule)'
    else:
        # Target-neutral decoder. AMDGCN.decode is `decodeWith AMDGCN.instruction`, and
        # AMDGCN.instruction gives every opcode without the gfx1100 intrinsic prefix to
        # GMIR.instruction. GMIR.decode is `decodeWith GMIR.instruction`. So the two agree on
        # every DAG without an AMDGCN intrinsic. A DAG with one gets the "not built" error.
        decoded = (f'if (dag.compress.splitOn "{AMDGCN_PREFIX}").length > 1 then '
                   f'(throw "{msg} (decode)" : Result Rule) else GMIR.decode dag')
    swaps = [("import AMDGCN\n", ""),
             ("return ← AMDGCN.request j", f'throw "{msg} (evalIntrinsic)"'),
             ("let r ← AMDGCN.decode dag", f"let r ← {decoded}"),
             # capabilities must answer, or no worker client can start. The list of gfx1100
             # operators is empty: no intrinsic is built.
             ("toJson AMDGCN.names", f"toJson ([] : List String) /- {msg} -/")]
    new = old
    for a, b in swaps:
        if new.count(a) != 1:
            sys.exit(f"Main.lean: expected one `{a.strip()}`")
        new = new.replace(a, b)
    main.write_text(new)
    patches["Main.lean"] = unified(old, new, "Main.lean")

    # 3. GMIR.lean: keep only the imports inside the closure; import a seed directly if needed.
    umb = work / "GMIR.lean"
    old = umb.read_text()
    keep_imports = [m for m in info["umbrella"] if m in kept or not m.startswith("GMIR.")]
    reach = closure(info["graph"], keep_imports)
    # A seed that Main.lean imports directly does not need the umbrella.
    extra = sorted(m for m, why in info["seeds"].items()
                   if m.startswith("GMIR.") and m not in reach and why != "Main.lean imports it")
    lines = [l for l in old.splitlines(True) if not (l.startswith("import ") and l.split()[1] not in keep_imports)]
    head = len([l for l in lines if l.startswith("import ")])
    lines[head:head] = [f"import {m}\n" for m in extra]
    new = "".join(lines)
    umb.write_text(new)
    patches["GMIR.lean"] = unified(old, new, "GMIR.lean")

    # 4. Delete the files of every GMIR module outside the closure.
    removed = sorted(m for m in files if m.startswith("GMIR.") and m not in kept)
    for m in removed:
        (work / files[m].relative_to(info["root"])).unlink()
    return patches, removed, extra, amdgcn_in_closure


# ---------------------------------------------------------------- the flow

FIXTURES = r'''
import sys
from pathlib import Path
root = Path(sys.argv[1]); out = Path(sys.argv[2])
for p in ("tests", "integration", "region-core/python"):
    sys.path.insert(0, str(root / p))
import region_fixtures as fx
import test_regions
cases = test_regions.cases()
for name in sys.argv[3:]:
    d = out / name
    d.mkdir(parents=True, exist_ok=True)
    for k, which in enumerate(("before", "after")):
        (d / (which + ".mir")).write_text(fx.module({name: cases[name][k]}))
'''

def flows(root):
    """(label, function, flags, expected status, scope, conclusion, function status)."""
    text = (root / "integration/region_program.py").read_text()
    default = re.search(r'^CONCLUSION = "([^"]+)"', text, re.M).group(1)
    total = re.search(r'^TOTAL = "([^"]+)"', text, re.M).group(1)
    return [
        ("count-mask default", "count_mask", [], "PROVED", "Function", default, "PROVED"),
        ("count-mask --total", "count_mask", ["--total"], "PROVED", "Function", total, "PROVED"),
        ("count-mask bad backedge (refuted)", "count_mask_bad_backedge", [], "REFUTED", "Function", default, "REFUTED"),
    ]


def flow(work, env, scratch, logfile, plan):
    gmir = work / ".lake/build/bin/gmir"
    mirs = scratch / "mir"
    p, _ = run([sys.executable, "-I", "-c", FIXTURES, work, mirs, *sorted({f[1] for f in plan})], work, env, logfile)
    if p.returncode:
        return [dict(step="fixtures", ok=False, error=(p.stderr or p.stdout)[-2000:])]
    results = []
    for k, (label, fn, flags, status, scope, conclusion, fstatus) in enumerate(plan):
        out = scratch / f"out-{k}"
        cmd = [gmir, "diff", mirs / fn / "before.mir", mirs / fn / "after.mir", "--forward", *flags, "--output", out]
        p, secs = run(cmd, work, env, logfile, timeout=3600)
        row = dict(step=label, function=fn,
                   command=" ".join(["gmir diff", f"{fn}/before.mir", f"{fn}/after.mir", "--forward", *flags,
                                     "--output", str(out)]), exitCode=p.returncode, seconds=secs)
        try:
            fun = json.loads((out / "report.json").read_bytes())["functions"][fn]
            f = fun.get("function") or {}
            reasons = {}
            for r in fun.get("regions") or []:
                key = f"{r.get('status')}: {r.get('reason')}" if r.get("reason") else r.get("status")
                reasons[key] = reasons.get(key, 0) + 1
            row.update(status=fun.get("status"), scope=fun.get("scope"), conclusion=fun.get("conclusion"),
                       functionStatus=f.get("status"), theorem=f.get("theorem"), axioms=f.get("axioms"),
                       reason=fun.get("reason") or f.get("reason"), regions=reasons)
        except (OSError, KeyError, ValueError) as e:
            row.update(error=f"no report row: {e}: {(p.stderr or p.stdout)[-1500:]}")
        expect = dict(status=status, scope=scope, conclusion=conclusion, functionStatus=fstatus)
        row["expected"] = expect
        ok = p.returncode == 0 and all(row.get(a) == b for a, b in expect.items())
        evid = sorted(out.glob("evidence/*"))
        if len(evid) == 1:
            p2, secs2 = run([gmir, "replay", "--evidence", evid[0], "--strict"], work, env, logfile, timeout=3600)
            rep = dict(command=f"gmir replay --evidence {evid[0]} --strict", exitCode=p2.returncode, seconds=secs2)
            try:
                ans, = json.loads(p2.stdout)["manifests"]
                fa = ans.get("function") or {}
                rep.update(status=ans.get("status"), functionStatus=fa.get("status"),
                           conclusion=fa.get("conclusion"), rechecked=ans.get("rechecked"))
            except (ValueError, KeyError, TypeError) as e:
                rep.update(error=f"{e}: {(p2.stderr or p2.stdout)[-1500:]}")
            rep["ok"] = (p2.returncode == 0 and rep.get("status") == "ACCEPTED"
                         and rep.get("functionStatus") == fstatus and rep.get("conclusion") == conclusion)
            row["replay"] = rep
            ok = ok and rep["ok"]
        else:
            row["replay"] = dict(ok=False, error=f"expected one evidence directory, found {len(evid)}")
            ok = False
        row["ok"] = ok
        results.append(row)
        log(f"[flow] {label}: ok={ok} status={row.get('status')} scope={row.get('scope')} "
            f"replay={row['replay'].get('status')}/{row['replay'].get('functionStatus')}")
    return results


def grep_lines(root, pattern, globs):
    out = []
    for g in globs:
        for p in sorted(root.glob(g)):
            for n, line in enumerate(p.read_text().splitlines(), 1):
                if re.search(pattern, line):
                    out.append(f"{p.relative_to(root)}:{n}")
    return out


def amdgcn_chain(root):
    """Where the main flow reaches AMDGCN.decode, with file:line references."""
    return dict(
        library="AMDGCN",
        kind=TARGET["AMDGCN"],
        chain=["integration/mir.py evaluate(): worker call(\"evalBatch\")",
               "Main.lean resultOf: verifyBatch, evalBatch and replay decode the DAG with AMDGCN.decode",
               "AMDGCN.lean: decode := decodeWith AMDGCN.instruction",
               "AMDGCN.instruction: an opcode without the gfx1100 intrinsic prefix goes to GMIR.instruction"],
        refs=dict(evalBatchCaller=grep_lines(root, r'call\("evalBatch"', ["integration/mir.py"]),
                  mainUse=grep_lines(root, r"AMDGCN\.decode", ["Main.lean"]),
                  amdgcnDecode=grep_lines(root, r"^def decode|GMIR\.instruction g name", ["AMDGCN.lean"]),
                  gmirDecode=grep_lines(root, r"^def decode :=", ["GMIR/Decode.lean"])),
        why=("Only Main.lean's worker dispatch needs it. The region flow uses no AMDGCN semantics: for a DAG "
             "without an AMDGCN intrinsic, AMDGCN.decode and GMIR.decode give the same result."))


# ---------------------------------------------------------------- main

VARIANTS = {
    # All three AMDGCN uses give the "not built" error. This shows whether the flow needs AMDGCN.
    "error": "AMDGCN.request, AMDGCN.decode and AMDGCN.names give the 'not built' error or an empty list",
    # As "error", but the worker decodes a DAG without an AMDGCN intrinsic with GMIR.decode.
    "generic": "as 'error', but a DAG without an AMDGCN intrinsic is decoded with GMIR.decode",
}


def variant(name, repo, work, info, plan):
    tree, scratch, tmp = work / name, work / (name + ".run"), work / "tmp"
    scratch.mkdir(parents=True)
    tmp.mkdir(exist_ok=True)
    logfile = scratch / "commands.log"
    copied = copy_tracked(repo, tree)
    patches, removed, added, amdgcn_kept = strip(tree, info, name)
    log(f"[{name}] removed modules: {' '.join(removed)}")
    for file, diff in patches.items():
        log(f"[{name}] patch {file}\n{diff}")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["TMPDIR"] = str(tmp)
    p, secs = run(["lake", "build"], tree, env, scratch / "build.log", timeout=7200)
    build = dict(command="lake build", exitCode=p.returncode, seconds=secs, log=str(scratch / "build.log"))
    if p.returncode:
        text = p.stdout + p.stderr
        build["firstError"] = next((l for l in text.splitlines() if "error" in l), text[-800:])
    log(f"[{name}] lake build: exit {p.returncode} in {secs} s")
    rows = flow(tree, env, scratch, logfile, plan) if p.returncode == 0 else []
    ok = p.returncode == 0 and bool(rows) and all(r["ok"] for r in rows)
    return dict(description=VARIANTS[name], tree=str(tree), copiedFiles=copied, removed=removed,
                amdgcnKept=amdgcn_kept, directImportsAdded=added, patches=patches, build=build, flows=rows,
                commandLog=str(logfile), ok=ok)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", type=Path, default=HERE.parents[2])
    ap.add_argument("--work", type=Path, default=Path.home() / "gmir/p2-work/nohw/tree")
    ap.add_argument("--out", type=Path, default=Path.home() / "gmir/p2-work/nohw/result.json")
    ap.add_argument("--closure-only", action="store_true", help="print the closure and stop (no copy, no build)")
    args = ap.parse_args()
    repo, work = args.repo.resolve(), args.work.resolve()
    if repo == work or work in repo.parents or repo in work.parents:
        sys.exit("--work must not contain the repository and must be outside it")

    info = compute_closure(repo)
    info["root"] = repo
    gmir_modules = sorted(m for m in info["files"] if m.startswith("GMIR."))
    removed = sorted(m for m in gmir_modules if m not in info["kept"])
    still = []
    for m in sorted(info["parent"]):
        if m in TARGET:
            c = chain(info["parent"], m)
            still.append(dict(module=m, kind=TARGET[m], chain=c, seedReason=info["seeds"].get(c[0])))
    mentions = {}
    for m in info["kept"]:
        words = sorted(set(TARGET_WORDS.findall(strip_comments(info["files"][m].read_text()))))
        if words and m not in TARGET:
            mentions[m] = words
    summary = dict(
        repo=str(repo), work=str(work),
        removedLibraries=["AMDGCN"] if "AMDGCN" not in info["parent"] else [],
        removedModules=removed, removedTargetModules=[m for m in removed if m in TARGET],
        removedOtherModules=[m for m in removed if m not in TARGET],
        keptModules=info["kept"], keptModuleCount=len(info["kept"]), gmirModuleCount=len(gmir_modules),
        stillRequired=still, keptWithTargetCode=mentions,
        seeds={m: r for m, r in sorted(info["seeds"].items())},
        seedEvidence={m: v[:6] for m, v in sorted(info["evidence"].items())},
        renderedImports=info["rendered_imports"],
        renderSources=info["renderers"],
        conditionalOnly={m: dict(c, target=TARGET.get(m)) for m, c in info["conditional"].items()},
        renderedImportsNote=("`import AMDGCN` in region_program.py is a guard that rejects a local certificate "
                             "with that import; proof.py renders it only for gfx1100 intrinsic rules."))
    if args.closure_only:
        print(json.dumps(summary, indent=2))
        return 0

    fresh_work(work)
    plan = flows(repo)
    summary["variants"] = {name: variant(name, repo, work, info, plan) for name in VARIANTS}
    err = summary["variants"]["error"]
    if any("AMDGCN not built" in k for r in err["flows"] for k in (r.get("regions") or {})):
        summary["stillRequired"].append(dict(amdgcn_chain(repo), measured=(
            "variant 'error': the local region checks fail with 'AMDGCN not built (decode)'")))
    gen = summary["variants"]["generic"]
    summary["buildSeconds"] = {n: v["build"]["seconds"] for n, v in summary["variants"].items()}
    # The S15 clause holds if the copy without hardware libraries builds and every flow step passes.
    # The 'error' variant is a probe: it shows what the flow still needs from AMDGCN.
    summary["ok"] = gen["ok"] and err["build"]["exitCode"] == 0
    text = json.dumps(summary, indent=2, ensure_ascii=False)
    print(text)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(text + "\n")
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
