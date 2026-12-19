"""Count the loop shapes in legalized AMDGPU GlobalISel functions.

Usage: loop_census.py LLVM_SOURCE LLC OUTPUT.json [--limit N]

Each .ll test in llvm/test/CodeGen/AMDGPU/GlobalISel/ goes through
`llc -mtriple=amdgcn -mcpu=gfx1250 -global-isel -stop-after=legalizer`.
The RUN lines of the test are ignored. A file is skipped when llc fails or runs longer than 60 s.
When fewer than 100 functions have loops, the first N files (by name) of
llvm/test/CodeGen/AMDGPU/*.ll are added (N is 300 unless --limit gives another value).

Each function becomes a graph of its blocks (from the `successors:` lines).
A back edge goes to a block that dominates its source. All back edges to one
header make one natural loop. For each loop the script records the latches,
the exit edges, the nesting, and whether the header has a PHI counter that a
G_ICMP compares with a constant (best effort). An edge that goes back in a
depth-first walk but not to a dominator makes the function irreducible.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys

FLAGS = ["-mtriple=amdgcn", "-mcpu=gfx1250", "-global-isel", "-stop-after=legalizer", "-o", "-"]
TIMEOUT = 60
ENOUGH = 100


def functions(text):
    """Yield (name, blocks) for each function. blocks maps a block number to (successors, lines)."""
    for part in re.split(r"^---\s*$", text, flags=re.M):
        name = re.search(r"^name:\s+'?([^'\n]+)'?\s*$", part, re.M)
        body = part.partition("\nbody:")[2]
        if not name or not body:
            continue
        blocks, current = {}, None
        for line in body.splitlines():
            if m := re.match(r"\s*bb\.(\d+)\b.*:\s*$", line):
                current = int(m[1])
                blocks[current] = ([], [])
            elif current is None:
                continue
            elif m := re.match(r"\s*successors:\s*(.*)", line):
                blocks[current][0].extend(int(x) for x in re.findall(r"%bb\.(\d+)", m[1]))
            else:
                blocks[current][1].append(line.strip())
        if blocks:
            yield name[1], blocks


def dominators(succ, entry):
    """Plain iterative dominator sets over the blocks reachable from entry."""
    order, seen, stack = [], {entry}, [entry]
    while stack:
        b = stack.pop()
        order.append(b)
        for s in succ[b]:
            if s not in seen:
                seen.add(s)
                stack.append(s)
    pred = {b: [p for p in order if b in succ[p]] for b in order}
    dom = {b: set(order) for b in order}
    dom[entry] = {entry}
    changed = True
    while changed:
        changed = False
        for b in order:
            if b == entry:
                continue
            new = set.intersection(*(dom[p] for p in pred[b])) | {b} if pred[b] else {b}
            if new != dom[b]:
                dom[b], changed = new, True
    return dom, pred


def retreating(succ, entry):
    """Edges that go back to a block still on the depth-first stack."""
    found, state = [], {}
    stack = [(entry, iter(succ[entry]))]
    state[entry] = "open"
    while stack:
        b, it = stack[-1]
        s = next(it, None)
        if s is None:
            state[b] = "done"
            stack.pop()
        elif state.get(s) == "open":
            found.append((b, s))
        elif s not in state:
            state[s] = "open"
            stack.append((s, iter(succ[s])))
    return found


def counter(header, body, blocks):
    """True when a header PHI (or the PHI plus or minus a constant) is compared with a constant."""
    defs = {}
    for b in body:
        for line in blocks[b][1]:
            if m := re.match(r"(%\w+)(?::\S+)? = (\w+)\b(.*)", line):
                defs[m[1]] = (m[2], re.findall(r"%\w+", m[3]))
    consts = set()
    for b in blocks:
        for line in blocks[b][1]:
            if m := re.match(r"(%\w+)(?::\S+)? = G_CONSTANT ", line):
                consts.add(m[1])
    phis = {m[1] for line in blocks[header][1] if (m := re.match(r"(%\w+)(?::\S+)? = G_PHI ", line))}
    steps = set(phis)
    for reg, (op, args) in defs.items():
        if op in ("G_ADD", "G_SUB") and len(args) == 2 and args[0] in phis and args[1] in consts:
            steps.add(reg)
    for op, args in defs.values():
        if op == "G_ICMP" and len(args) == 2:
            a, b = args
            if (a in steps and b in consts) or (b in steps and a in consts):
                return True
    return False


def loops(blocks):
    """Natural loops of one function, plus the number of irreducible edges."""
    succ = {b: [s for s in v[0] if s in blocks] for b, v in blocks.items()}
    entry = min(blocks)
    dom, pred = dominators(succ, entry)
    headers = {}
    for b in dom:
        for s in succ[b]:
            if s in dom[b]:
                headers.setdefault(s, []).append(b)
    irreducible = [e for e in retreating(succ, entry) if e[1] not in dom[e[0]]]
    found = []
    for h, latches in sorted(headers.items()):
        body, work = {h}, [x for x in latches if x != h]
        body.update(work)
        while work:
            for p in pred[work.pop()]:
                if p not in body:
                    body.add(p)
                    work.append(p)
        exits = [(b, s) for b in sorted(body) for s in succ[b] if s not in body]
        # A preheader is the one outside predecessor of the header, and its only successor is the header.
        outside = [p for p in pred[h] if p not in body]
        preheader = len(outside) == 1 and succ[outside[0]] == [h]
        found.append(dict(header=h, blocks=sorted(body), latches=sorted(latches), exits=exits,
                          preheader=preheader, counter=counter(h, body, blocks)))
    for x in found:
        inner = set(x["blocks"])
        x["nested"] = any(y is not x and (inner < set(y["blocks"]) or set(y["blocks"]) < inner) for y in found)
        x["depth"] = sum(1 for y in found if y is not x and inner < set(y["blocks"]))
        x["singleLatch"] = len(x["latches"]) == 1
        x["singleExit"] = len(x["exits"]) == 1
        x["simple"] = x["singleLatch"] and x["singleExit"] and not x["nested"]
        x["reducible"] = True  # A natural loop has one entry, its header.
    return found, len(irreducible)


def one(llc, path):
    """Return one row per function of one file, or None when llc fails."""
    try:
        run = subprocess.run([llc, *FLAGS, str(path)], capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return dict(file=path.name, skipped="timeout")
    if run.returncode:
        return dict(file=path.name, skipped="llc failed", stderr=run.stderr[-300:])
    rows = []
    for name, blocks in functions(run.stdout):
        found, irreducible = loops(blocks)
        rows.append(dict(function=name, blocks=len(blocks), loops=found, irreducibleEdges=irreducible))
    if not rows:
        # llc succeeded but printed no function body: keep this apart from a failure.
        return dict(file=path.name, skipped="no functions", stderr=run.stderr[-300:])
    return dict(file=path.name, functions=rows)


def shape(x):
    """A short name of a loop shape."""
    return ",".join(["latch" + ("=1" if x["singleLatch"] else ">1"), "exit" + ("=1" if x["singleExit"] else "!=1"),
                     "nested" if x["nested"] else "flat"])


def total(files):
    done = [f for f in files if "functions" in f]
    fns = [fn for f in done for fn in f["functions"]]
    all_loops = [x for fn in fns for x in fn["loops"]]
    return dict(
        files=len(files), filesRun=len(done), skipped=dict(Counter(f["skipped"] for f in files if "skipped" in f)),
        functions=len(fns), functionsWithLoops=sum(1 for fn in fns if fn["loops"]),
        functionsIrreducible=sum(1 for fn in fns if fn["irreducibleEdges"]),
        functionsAllLoopsSimple=sum(1 for fn in fns if fn["loops"] and all(x["simple"] for x in fn["loops"])),
        loops=len(all_loops), simpleLoops=sum(x["simple"] for x in all_loops),
        simpleLoopsWithCounter=sum(x["simple"] and x["counter"] for x in all_loops),
        singleLatch=sum(x["singleLatch"] for x in all_loops), singleExit=sum(x["singleExit"] for x in all_loops),
        nested=sum(x["nested"] for x in all_loops), withPreheader=sum(x["preheader"] for x in all_loops),
        simpleWithPreheader=sum(x["simple"] and x["preheader"] for x in all_loops), withCounter=sum(x["counter"] for x in all_loops),
        maxDepth=max((x["depth"] for x in all_loops), default=0),
        exitCounts=dict(sorted(Counter(len(x["exits"]) for x in all_loops).items())),
        shapes=dict(Counter(shape(x) for x in all_loops).most_common()))


def run_set(llc, paths):
    with ThreadPoolExecutor(8) as pool:
        files = list(pool.map(lambda p: one(llc, p), paths))
    return dict(totals=total(files), files=files)


def main(source, llc, output, *flags):
    limit = int(flags[flags.index("--limit") + 1]) if "--limit" in flags else 300
    root = Path(source) / "llvm/test/CodeGen/AMDGPU"
    doc = dict(command=[llc, *FLAGS], sets={})
    doc["sets"]["GlobalISel"] = run_set(llc, sorted((root / "GlobalISel").glob("*.ll")))
    if doc["sets"]["GlobalISel"]["totals"]["functionsWithLoops"] < ENOUGH:
        doc["sets"]["AMDGPU-first-%d" % limit] = run_set(llc, sorted(root.glob("*.ll"))[:limit])
    Path(output).write_text(json.dumps(doc, indent=1) + "\n")
    print(json.dumps({k: v["totals"] for k, v in doc["sets"].items()}, indent=1))


if __name__ == "__main__":
    main(*sys.argv[1:])
