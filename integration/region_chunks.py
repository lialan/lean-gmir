"""Incremental check of the function theorem (opt-in, row S02). Trusted part.

`check_cached` renders the same Lean source as `region_program.check`. It splits
that source into modules and compiles each module to its own `.olean` file:

  FnBase           the file head without the certificates: tactics and options.
  FnCase_<h>       one certificate each, named by the hash of its text.
  FnKill           the kill set K.
  FnChunk_<h>      the instruction lists and step theorems of consecutive steps.
                   For each block in the slice a theorem g_<b>_<k> chains the
                   steps with `.append` and takes the rest of the block as a
                   hypothesis. The name <h> is the hash of the module text.
  FnTop            G, both programs, each block theorem, `top` and the trailer
                   of the single file. It states the theorem and audits axioms.

A relation R<k> becomes R_<h>, named by the hash of its definition, with a
private copy in each module that uses it. So a module text changes only when its
own content changes. A module is reused from the cache only when its key (the
checker digest, the semantic dependencies, its name, its text and the keys of its imports) has an entry
whose stored text is byte-equal to the text and whose `.olean` has the stored
hash. FnTop is always compiled again. The cache is trusted like any build
output: strict replay never reads it and checks the single file again.
The kernel decides every step. `native_decide` is not allowed in this mode.
"""
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

import proof
import region_program
from region_core import profiles
from region_core.canon import canonical
from region_program import Rejected

ROOT = Path(__file__).resolve().parents[1]
TOP = "FnTop"
SIZE = 1 << 19  # bytes of step text in a chunk module, about. GMIR_CHUNK_BYTES changes it.
# A function with an operation of region_partial.py has `EachSim` steps (GMIR/Reading.lean), and its claim has the range.
STEP = re.compile(r"theorem (s_(\d+)_(\d+)) : (?:InstsSim|EachSim) (R\w+) (\S+) (\S+) (R\w+) :=")
BLOCK = re.compile(r"(theorem blk_(\d+) : .* := \.mk )(.*)( jump_\d+)$")
OPTIONS = f"open GMIR\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n{region_program.SEQUENTIAL}\n"
TAIL = ("open Lean in #eval ", "def inputs ", "theorem restricted ", "def G ", "def oldBlock_", "def newBlock_", "def old ", "def new ", "def newAligned ", "def numbers ", "def written ",
        "theorem edge_", "theorem jump_", "theorem blk_", "theorem reads", "theorem topAligned ", "theorem top ", "def T ", "theorem total ", "theorem range_old ", "theorem range_new ", "theorem inRange ")
LOCAL = "attribute [local irreducible] BlockSim InstsSim Program.Refines\n"
EACH = LOCAL[:-1] + " EachBlock EachSim Program.RefinesInEach\n"


def sha(*parts):
    return hashlib.sha256("\0".join(parts).encode()).hexdigest()


def steps(source):
    """The step groups of the Composition namespace. Each group ends with its s_ theorem."""
    lines = source.partition("namespace Composition\n")[2].partition("end Composition\n")[0].splitlines()
    out, pending = [], []
    for line in lines:
        if line.startswith(("def K ", "def R", *TAIL)):
            continue
        pending.append(line)
        if m := STEP.match(line):
            # The numbers of relations and certificates do not count: they change with distant edits.
            plain = [re.sub(r"\b(R|Case)\d+\b", r"\1", x) for x in pending]
            out.append(dict(block=int(m[2]), name=m[1], lines=pending, size=sum(map(len, plain))))
            pending = []
    if pending:
        raise Rejected("chunks: a step line without its step theorem")
    return out


def plan(source, size):
    """The first step of each chunk. A cut depends only on the size of the steps since the last cut
    and on the name of a step, not on its text. So an edit that keeps the step names keeps the cuts,
    unless it changes the size a lot, and a longer function keeps the cuts of its prefix."""
    cuts, weight = [0], 0
    groups = steps(source)
    for k, step in enumerate(groups[:-1]):
        weight += step["size"]
        if weight >= size // 2 and (weight >= 2 * size or int(sha(step["name"])[:8], 16) % 4 == 0):
            cuts.append(k + 1)
            weight = 0
    return cuts


def chain_of(group, field, tail):
    """The right nested list of one side for the steps of a group: (c1 ++ (c2 ++ tail))."""
    text = tail
    for step in reversed(group):
        text = f"({STEP.match(step['lines'][-1])[field]} ++ {text})"
    return text


def split(source, cuts):
    """Turn one rendered file into modules. Return {module name: text} in build order."""
    head, sep, rest = source.partition("namespace Composition\n")
    body, sep2, trailer = rest.partition("end Composition\n")
    local, relation = (EACH, "EachSim") if head.endswith(EACH) else (LOCAL, "InstsSim")
    if not (sep and sep2 and head.startswith("import GMIR\nopen GMIR\n") and head.endswith(local)):
        raise Rejected("chunks: the rendered file has an unknown shape")
    cases = {}
    for m in re.finditer(r"^namespace (Case\d+)\n(.*?)^end \1\n", head, re.M | re.S):
        cases[m[1]] = "Case_" + sha(m[2])[:12], m[2]
    # The blank line after each certificate goes too: the head is then the same for any number of them.
    modules = {"FnBase": re.sub(r"^namespace (Case\d+)\n.*?^end \1\n\n*", "", head, flags=re.M | re.S)[:-len(local)]}
    for name, text in cases.values():
        modules["Fn" + name] = f"import FnBase\n{OPTIONS}namespace {name}\n{text}end {name}\n"
    relations = {}
    for line in body.splitlines():
        if m := re.match(r"def (R\d+) : Rel := (.*)$", line):
            relations[m[1]] = "R_" + sha(m[2])[:12], m[2]
    by_name = dict(relations.values())

    def rename(line):
        line = re.sub(r"\bR\d+\b", lambda m: relations[m[0]][0], line)
        return re.sub(r"\b(Case\d+)\.", lambda m: cases[m[1]][0] + ".", line)

    def module(imports, lines):
        text = "\n".join(lines)
        used = sorted(set(re.findall(r"\bR_[0-9a-f]{12}\b", text)))
        certs = sorted(set(re.findall(r"\b(Case_[0-9a-f]{12})\.", text)))
        return "\n".join([*imports, *(f"import Fn{c}" for c in certs), OPTIONS + local + "namespace Composition",
                          *(f"private def {r} : Rel := {by_name[r]}" for r in used), *lines, "end Composition\n"])

    lines = body.splitlines()
    modules["FnKill"] = "import FnBase\nnamespace Composition\n" + "\n".join(
        x for x in lines if x.startswith("def K ")) + "\nend Composition\n"
    groups = [dict(s, lines=[rename(x) for x in s["lines"]]) for s in steps(source)]
    chunks = [groups[a:b] for a, b in zip(cuts, [*cuts[1:], len(groups)])]
    if cuts[:1] != [0] or not all(chunks):
        raise Rejected("chunks: the cuts do not fit the steps")
    links, chunk_names = {}, []
    for chunk in chunks:
        out, by_block = [], {}
        for step in chunk:
            out += step["lines"]
            by_block.setdefault(step["block"], []).append(step)
        for b, group in by_block.items():
            name = f"g_{b}_{group[0]['name'].split('_')[2]}"
            term = "h"
            for step in reversed(group):
                term = f"({step['name']}.append {term})"
            out.append(f"theorem {name} {{xs ys : List Inst}} {{D : Rel}} "
                       f"(h : {relation} {STEP.match(group[-1]['lines'][-1])[7]} xs ys D) : "
                       f"{relation} {STEP.match(group[0]['lines'][-1])[4]} {chain_of(group, 5, 'xs')} "
                       f"{chain_of(group, 6, 'ys')} D := {term}")
            links.setdefault(b, []).append(name)
        text = module(["import FnKill"], out)
        chunk_names.append("FnChunk_" + sha(text)[:16])
        modules[chunk_names[-1]] = text
    top = []
    for line in lines:
        if not line.startswith(TAIL):
            continue
        line = rename(line)
        if m := BLOCK.match(line):
            term = "(.nil _)"
            for name in reversed(links.get(int(m[2]), [])):
                term = f"({name} {term})"
            line = m[1] + term + m[4]
        top.append(line)
    modules[TOP] = module([f"import {n}" for n in chunk_names], top).removesuffix("\n") + "\n" + trailer
    return modules


def statements(lines):
    """Each declaration of the Composition namespace without its proof. Relation names become the
    hash of their definition, `private` is dropped and every certificate name becomes `Case`."""
    names = {}
    for line in lines:
        if m := re.match(r"(?:private )?def (R\w+) : Rel := (.*)$", line):
            names[m[1]] = "R_" + sha(m[2])[:12]
    out = set()
    for line in lines:
        line = re.sub(r"\bR\w+\b", lambda m: names.get(m[0], m[0]), line).removeprefix("private ")
        if line.startswith("theorem "):
            line = line.split(" :=", 1)[0]
        if line.startswith(("def ", "theorem ")) and not line.startswith("theorem g_"):
            out.add(re.sub(r"\b(Case\d+|Case_[0-9a-f]{12})\.", "Case.", line))
    return out


def same_statement(source, modules):
    """The module set states what the single file states, with the same trailer."""
    trailer = source.partition("end Composition\n")[2]
    single = statements(source.partition("namespace Composition\n")[2].partition("end Composition\n")[0].splitlines())
    split_ = statements([x for text in modules.values() for x in text.splitlines()])
    if not (trailer and modules[TOP].endswith("\nend Composition\n" + trailer) and single <= split_):
        raise Rejected("chunks: the modules do not state the theorem of the single file")
    if any("native_decide" in text for text in modules.values()):
        raise Rejected("chunks: native_decide is not allowed")


_LEAN_PATH = []


def lean_path():
    if not _LEAN_PATH:
        run = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, capture_output=True, text=True)
        if run.returncode or not run.stdout.strip():
            raise Rejected("chunks: lake env printenv LEAN_PATH failed: " + run.stderr[-400:])
        _LEAN_PATH.append(run.stdout.strip())
    return _LEAN_PATH[0]


def compile_module(path, olean, directory, timeout):
    """Run one Lean process. Return its exit status and its output."""
    argv = ["lean", str(path)] + (["--root=" + str(directory), "-o", str(olean)] if olean else [])
    env = {"LEAN_NUM_THREADS": "4", **os.environ, "LEAN_PATH": lean_path() + ":" + str(directory)}
    try:
        run = subprocess.run(argv, cwd=ROOT, env=env, timeout=timeout, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired as exc:
        raise Rejected("verifier-timeout: Lean exceeded the time limit") from exc
    return run.returncode, run.stdout


def store(path, data):
    """Write one cache file. Rename it into place so that a reader never sees part of it."""
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        out.write(data)
    os.replace(out.name, path)


def module_keys(modules, domain):
    """Bind the complete import closure to the checker and application domain."""
    salt = sha(proof.checker_digest(), domain)
    keys, depth, premises = {}, {}, {}
    for name, text in modules.items():
        deps = re.findall(r"^import (Fn\w+)$", text, re.M)
        own = sha(salt, name, text)
        imports = {d: keys[d][1] for d in deps}
        keys[name] = own, sha(own, *imports.values())
        premises[name] = canonical(dict(domain=domain, source=own, imports=imports))
        depth[name] = 1 + max((depth[d] for d in deps), default=0)
    return keys, depth, premises


def build(modules, directory, cache, *, timeout, jobs=4, runner=compile_module, domain=""):
    """Compile the modules in `directory`, in waves of the import graph. Reuse an entry of `cache`
    only as the module docstring says. Return one row per module and the output of FnTop."""
    keys, depth, premises = module_keys(modules, domain)
    if cache:
        cache.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + timeout
    rows, outputs = {}, {}

    def one(name):
        text, (own, key) = modules[name].encode(), keys[name]
        path, olean = directory / (name + ".lean"), directory / (name + ".olean")
        path.write_bytes(text)
        reason = "always" if name == TOP else "text-changed"
        if cache and name != TOP:
            entry = {x: cache / (key + x) for x in (".lean", ".olean", ".sha256", ".premises")}
            if all(p.exists() for p in entry.values()):
                data = entry[".olean"].read_bytes()
                if entry[".premises"].read_bytes() == premises[name] and entry[".lean"].read_bytes() == text and \
                        entry[".sha256"].read_text() == hashlib.sha256(data).hexdigest():
                    olean.write_bytes(data)
                    rows[name] = dict(reused=True)
                    return
                reason = "cache-mismatch"
            elif any(p.exists() for p in entry.values()):
                reason = "cache-mismatch"
            elif (cache / (own + ".text")).exists():
                reason = "import-changed"
        left = deadline - time.monotonic()
        if left <= 0:
            raise Rejected("verifier-timeout: Lean exceeded the time limit")
        start = time.monotonic()
        status, out = runner(path, None if name == TOP else olean, directory, left)
        if status:
            raise Rejected(f"Lean rejected the composition: module {name}: " + region_program.brief(out))
        rows[name] = dict(reused=False, reason=reason, wall=time.monotonic() - start)
        outputs[name] = out
        if cache and name != TOP:
            data = olean.read_bytes()
            store(cache / (key + ".olean"), data)
            store(cache / (key + ".sha256"), hashlib.sha256(data).hexdigest().encode())
            store(cache / (key + ".lean"), text)
            store(cache / (key + ".premises"), premises[name])
            store(cache / (own + ".text"), b"")

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for level in sorted(set(depth.values())):
            list(pool.map(one, [n for n in modules if depth[n] == level]))
    return rows, outputs[TOP]


def check_cached(doc, graphs, certificates, cache, *, timeout=600, contract=None, jobs=4):
    """Like `region_program.check`, with the modules above and the `.olean` cache `cache`."""
    source, sides, theorem = region_program.render(doc, graphs, certificates, contract=contract)
    modules = split(source, plan(source, int(os.environ.get("GMIR_CHUNK_BYTES", SIZE))))
    same_statement(source, modules)
    timeout = min(timeout, int(os.environ.get("GMIR_LEAN_SECONDS", timeout)))
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        rows, output = build(modules, Path(tmp), Path(cache), timeout=timeout, jobs=jobs,
                             domain=profiles.cache_domain(contract) if contract is not None else "")
    facts = region_program.accepted(output, source, sides, theorem, round(1000 * (time.monotonic() - start)), contract)
    if facts["axioms"] != sorted(region_program.AXIOMS):
        raise Rejected("unexpected axiom")
    built = [n for n in modules if not rows[n]["reused"]]
    facts["transport"] = dict(scheme="olean-chunks", modules=len(modules), built=len(built),
                              reused=len(modules) - len(built),
                              invalidated=[dict(module=n, reason=rows[n]["reason"]) for n in built])
    return facts
