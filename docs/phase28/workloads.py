#!/usr/bin/env python3
"""The Legalizer workloads of the Phase 2.8 registry (`memory.workloads` in docs/phase26/coverage.json).

    python3 docs/phase28/workloads.py inputs DIR [--llvm CHECKOUT] [--llc LLC]   run LLVM's Legalizer and write the inputs
    python3 docs/phase28/workloads.py run DIR                                    run the product and strict replay
    python3 docs/phase28/workloads.py read DIR [--saved OLD]                     judge the output and report changed rows

`inputs` runs the pass one time for each test file, with -mcpu=gfx1250. A verdict belongs to one function, so it divides each
capture into parts of at most PART functions, and the parts can run at the same time. DIR/commands.json has the commands in the
format of a capture tool: a name, `argv`, and `after` for a command that needs the output of another one.
`run` keeps stdout, stderr, the exit code and the files of each command in DIR/out/NAME. `read` prints one JSON object for
each workload and fails if a claim has no accepted replay or if a part of the output is absent.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PART = 12
TARGET = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250"]
CLAIMS = ("PROVED", "REFUTED")
# Original MMO alignment, including the implicit natural alignment of the third store.
PACKED_STORES = {f"test_store_global_v4s8_align{a}": a for a in (1, 2, 4)}
PACKED_THEOREM = "GMIR.MemoryProgram.RefinesOn ⟨[]⟩ Memory.old Memory.new (GMIR.EntryContract.Holds Memory.inputs)"


def registry():
    doc = json.loads((ROOT / "docs/phase26/coverage.json").read_text(encoding="utf-8"))
    return [w for w in doc["memory"]["workloads"] if w["kind"] == "legalizer"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def functions(text):
    """The part of a MIR file before the first function, and the document of each function."""
    parts = re.split(r"(?m)^(?=---$)", text)
    named = [(m[1], p) for p in parts if (m := re.search(r"(?m)^name:\s+(\S+)", p))]
    head = "".join(p for p in parts if not re.search(r"(?m)^name:\s", p))
    if len(dict(named)) != len(named):
        raise ValueError("a function name occurs two times")
    return head, dict(named)


# The pairs (bits of the register, bytes of the memory) of the mandatory rows of `memory.forms`: load-scalar, load-anyext*,
# extload-s16, -s32 and -s64, store-scalar and store-trunc*.
NARROW = {(16, 1), (32, 1), (32, 2), (64, 1), (64, 2), (64, 4)}
EQUAL = {(8, 1), (16, 2), (32, 4), (64, 8)}
ACCESS = re.compile(r"(?:%\w+:_\((?P<result>[^)]*)\) = )?(?P<op>G_LOAD|G_ZEXTLOAD|G_SEXTLOAD|G_STORE) "
                    r"(?:%\w+\((?P<value>[^)]*)\), )?%\w+\(p\d+\) :: \((?P<operand>.*)\)$")
OPERAND = re.compile(r"(?:load|store) \((?P<type>[^()]*)\)(?:, align \d+)?(?:, addrspace (?P<space>\d+))?")


def outside(text):
    """The first part of a function that is in no mandatory row of the registry, or None. The product is not asked."""
    for line in text.split("body:")[1].splitlines():
        line = line.strip()
        if "inbounds" in line:
            return "ptradd-inbounds"
        if re.match(r"S_ENDPGM .*%\w+\(", line):
            return "no observation: S_ENDPGM reads a virtual register"
        if m := re.search(r"= (?:[a-z]+ )*(G_PTR_ADD|G_PTRMASK|G_INTTOPTR|G_PTRTOINT|G_ADDRSPACE_CAST|G_GLOBAL_VALUE)\b", line):
            if "<" in line:
                return f"{m[1]} of a vector"
            widths = {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}
            spaces = [int(x) for x in re.findall(r"\bp(\d+)\b", line)]
            if any(s not in widths for s in spaces):
                return f"{m[1]} in space {next(s for s in spaces if s not in widths)}"
            if m[1] == "G_ADDRSPACE_CAST" and set(spaces) not in ({0, 1}, {0, 4}, {1, 4}, {0, 3}):
                return f"G_ADDRSPACE_CAST {spaces}"
            if m[1] == "G_PTRMASK" and any(int(x) != widths[spaces[0]] for x in re.findall(r"\([si](\d+)\)", line)):
                return "G_PTRMASK with another width of the mask"
        if " :: (" not in line or not (m := ACCESS.search(line)):
            if " :: (" in line and "G_MEM" not in line:
                return "another memory operation: " + line[:60]
            if "volatile" in line:
                return "access-ordered"
            continue
        operand, ty = OPERAND.fullmatch(m["operand"]), m["value"] if m["op"] == "G_STORE" else m["result"]
        if not operand:
            return "memory operand (" + m["operand"] + ")"
        space, inner = int(operand["space"] or 0), operand["type"]
        if space not in ((1, 3, 5) if m["op"] == "G_STORE" else (1, 3, 4, 5)):
            return f"{m['op']} in space {space}"
        if ty is None:
            raise ValueError(line)
        plain = [re.sub(r"\b[si](\d+)", r"i\1", x) for x in (ty, inner)]
        if plain[0] in ("<4 x i32>", "<2 x i64>") and plain[1] == plain[0] and m["op"] in ("G_LOAD", "G_STORE"):
            continue
        bits = [int(x[1:]) if re.fullmatch(r"i\d+", x) else None for x in plain]
        if None in bits or bits[1] % 8 or (bits[0], bits[1] // 8) not in (NARROW if "EXT" in m["op"] else NARROW | EQUAL):
            return f"{m['op']} {ty} from {inner}"
    return None


def inputs(out, llvm, llc):
    sys.path.insert(0, str(ROOT / "tests"))
    from slots import each
    out.mkdir(parents=True, exist_ok=True)

    def capture(row):
        source, where = llvm / row["source"], out / "captures" / row["name"]
        where.mkdir(parents=True, exist_ok=True)
        meta = {"source": sha(source.read_bytes())}
        for side, name in (("before", "none"), ("after", "legalizer")):
            command = [str(llc), *TARGET, "-global-isel-abort=0", f"-run-pass={name}", str(source), "-o", str(where / f"{side}.mir")]
            p = subprocess.run(command, capture_output=True, text=True)
            (where / f"{side}.stderr").write_text(p.stderr)
            if p.returncode:
                raise SystemExit(f"{row['name']}: llc failed with the exit code {p.returncode}. See {where / f'{side}.stderr'}")
            meta[side] = sha((where / f"{side}.mir").read_bytes())
        return meta

    commands, index = {}, {"llc": sha(Path(llc).read_bytes()), "target": TARGET, "files": {}}
    for row, meta in zip(registry(), each(capture, registry())):
        where = out / "captures" / row["name"]
        (head, old), (head2, new) = (functions((where / f"{side}.mir").read_text()) for side in ("before", "after"))
        if list(old) != list(new):
            raise SystemExit(f"{row['name']}: the two sides do not have the same functions")
        names, parts = list(old), []
        for k in range(0, len(names), PART):
            name = f"{row['name']}-{k // PART}"
            for side, start, docs in (("before", head, old), ("after", head2, new)):
                (where / f"{name}.{side}.mir").write_text(start + "".join(docs[n] for n in names[k:k + PART]))
            gmir = [str(ROOT / ".lake/build/bin/gmir")]
            commands[name] = {"argv": [*gmir, "diff", str(where / f"{name}.before.mir"), str(where / f"{name}.after.mir"),
                                       "--forward", "--output", "{out}"]}
            commands[f"{name}.replay"] = {"argv": [*gmir, "replay", "--evidence", "{out:" + name + "}", "--strict"], "after": name}
            parts.append({"name": name, "functions": names[k:k + PART]})
        index["files"][row["name"]] = {**meta, "functions": len(names), "parts": parts}
    (out / "commands.json").write_text(json.dumps(commands, indent=1) + "\n")
    (out / "index.json").write_text(json.dumps(index, indent=1) + "\n")
    print(f"{len(index['files'])} files, {sum(x['functions'] for x in index['files'].values())} functions, {len(commands)} commands")


def run(out):
    sys.path.insert(0, str(ROOT / "tests"))
    from slots import each
    commands = json.loads((out / "commands.json").read_text())

    def one(name):
        where = out / "out" / name
        (where / "out").parent.mkdir(parents=True, exist_ok=True)
        argv = [re.sub(r"\{out(?::([^}]*))?\}", lambda m: str(out / "out" / (m[1] or name) / "out"), x) for x in commands[name]["argv"]]
        p = subprocess.run(argv, capture_output=True, cwd=ROOT, env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
        for file, data in (("stdout", p.stdout), ("stderr", p.stderr), ("code", str(p.returncode).encode())):
            (where / file).write_bytes(data)

    def pair(name):
        one(name)
        one(f"{name}.replay")
    each(pair, [n for n, c in commands.items() if "after" not in c])


def store_sources(graph):
    """Entry registers whose poison reaches each stored byte in the two frozen packing graphs."""
    sources = {}
    for inst in graph["instrs"]:
        op = inst["opKey"]
        args = [{r["loc"]} if "loc" in r else sources[r["def"]] if "def" in r else set() for r in inst["reads"]]
        if op.startswith("G_STORE "):
            return args[:-1], args[-1]
        if op not in ("COPY", "const", "G_TRUNC", "G_AND", "G_SHL", "G_OR"):
            raise ValueError(f"unexpected packing operation {op}")
        sources[inst["id"] + "#0"] = set().union(*args)
    raise ValueError("missing store")


def packed_difference(path, claim, replay):
    """Both executions return. An observed byte defined by the vector becomes poison in the word."""
    proof = json.loads((path / "refutation.json").read_text())
    inputs = proof["inputs"]
    if any(row.get("inputs") != inputs or row.get("theorem") != proof["theorem"]
           or row.get("ends") != {"old": "returns", "new": "returns"} for row in (claim, replay)):
        return False
    (lanes, old), (word, new) = (store_sources(json.loads((path / f"graph.{side}.json").read_text()))
                                 for side in ("old", "new"))
    if (old != new or len(old) != 1 or not old <= inputs.keys() or len(lanes) != 4
            or any(len(lane) != 1 for lane in lanes) or word != [set().union(*lanes)] or len(word[0]) != 4
            or any(proof["ends"][side]["kind"] != "returns" for side in ("old", "new"))):
        return False
    address = inputs[next(iter(old))]
    return bool(word[0] - inputs.keys()) and any(
        lane <= inputs.keys() and [0, address + i] in proof["memory"]["probes"] for i, lane in enumerate(lanes))


def packed_proof(path, row, replay, align):
    """Match the report and replay to the same restricted function proof and access."""
    if not all((path / name).is_file() for name in ("function.json", "memory.json", "contract.json")):
        return False
    proof = json.loads((path / "function.json").read_bytes())
    contract = (path / "contract.json").read_bytes().rstrip()
    memory = (path / "memory.json").read_bytes().rstrip()
    request = json.loads(contract)
    accesses = json.loads(memory)["summary"]["new"][0]["accesses"]
    return (row.get("basis") == replay["claim"].get("basis") == "function-theorem"
            and row.get("scope") == replay["function"].get("scope") == "Function"
            and all(x.get("entryPolicy") == "gmir-entry-v2" and x.get("direction") == "new_refines_old"
                    for x in (row, replay, request))
            and row.get("contractHash") == replay.get("contractHash") == proof.get("contractHash") == sha(contract)
            and row["memory"] == replay["function"]["memory"] == request["memory"]
            and row["memory"]["interference"] == "no-other-agent"
            and all(x and x.get("status") == "PROVED" and x.get("theorem") == PACKED_THEOREM
                    for x in (row.get("function"), replay["function"]))
            and proof.get("theorem") == PACKED_THEOREM and proof.get("composition") == sha(memory)
            and len(accesses) == 1 and accesses[0]["write"] and accesses[0]["align"] == align and accesses[0]["size"] == 4)


def judge(out):
    """The row of each workload, and the faults. It starts no product command and writes nothing."""
    index, rows, bad = json.loads((out / "index.json").read_text()), [], []
    for name, file in index["files"].items():
        count, reasons, claims, excluded = Counter(), Counter(), 0, Counter()
        expected = set(PACKED_STORES) if name == "legalize-store" else set()
        for part in file["parts"]:
            where = out / "captures" / name
            sides = [functions((where / f"{part['name']}.{side}.mir").read_text())[1] for side in ("before", "after")]
            where, again = out / "out" / part["name"], out / "out" / f"{part['name']}.replay"
            report = where / "out/report.json"
            if absent := [f"{p.parent.name}/{p.name}" for p in (where / "code", where / "stderr", again / "code", again / "stdout", again / "stderr") if not p.is_file()]:
                bad.append(f"{part['name']}: absent output: {', '.join(absent)}")
                continue
            if (where / "code").read_text().strip() not in ("0", "1") or not report.is_file():
                bad.append(f"{part['name']}: no report. {(where / 'stderr').read_text()[-400:]}")
                continue
            found = json.loads(report.read_text()).get("functions")
            if found is None:
                bad.append(f"{part['name']}: the report has no functions, so it is no comparison of two files")
                continue
            if set(found) != set(part["functions"]):
                bad.append(f"{part['name']}: the report does not have each function")
            claimed = {n: x["status"] for n, x in found.items() if x["status"] in CLAIMS}
            for n, x in found.items():
                count[x["status"]] += 1
                if n in expected:
                    expected.remove(n)
                    if x["status"] != "PROVED":
                        bad.append(f"{name}/{n}: expected PROVED, got {x['status']}")
                elif x["status"] == "REFUTED":
                    bad.append(f"{name}/{n}: unexpected REFUTED")
                elif x["status"] not in ("PROVED", "NO_GMIR_CHANGE"):
                    why = outside(sides[0][n]) or outside(sides[1][n])
                    excluded[why] += 1
                    if why is None:
                        bad.append(f"{n}: {x['status']}, and each form is mandatory: "
                                   f"{(x.get('function') or {}).get('reason') or x.get('reason')}")
                if x["status"] not in (*CLAIMS, "NO_GMIR_CHANGE"):
                    reasons[(x.get("function") or {}).get("reason") or x.get("reason") or "no reason"] += 1
            text, answers = (again / "stdout").read_text(), {}
            if claimed and (again / "code").read_text().strip() == "0" and text.strip():
                replay = json.loads(text)
                for x in replay["manifests"]:
                    if replay["status"] == x["status"] == "ACCEPTED":
                        path = where / "out/evidence" / Path(x["evidence"]).name
                        n = path.name.split("-", 1)[1]
                        answers[n] = x["claim"]["status"]
                        if name == "legalize-store" and n in PACKED_STORES and (answers[n] != "PROVED" or not packed_proof(
                                path, found[n], x, PACKED_STORES[n])):
                            bad.append(f"{name}/{n}: missing matching packed store proof")
            for n, status in claimed.items():
                claims += answers.get(n) == status
                if answers.get(n) != status:
                    bad.append(f"{n}: {status} and strict replay has {answers.get(n)}. {(again / 'stderr').read_text()[-300:]}")
        for n in sorted(expected):
            bad.append(f"{name}/{n}: missing expected PROVED")
        rows.append({"name": name, "source": file["source"], "before": file["before"], "after": file["after"],
                     "functions": dict(sorted(count.items())), "replayed": claims, "reasons": dict(reasons.most_common()),
                     "outside": {str(k): n for k, n in excluded.most_common()}})
    return rows, bad


def changes(saved, out):
    """Compare every indexed report with stage D, including local results without a function verdict."""
    index = json.loads((out / "index.json").read_text())
    if not index["files"] or json.loads((saved / "index.json").read_text()) != index:
        raise ValueError("different or empty workload index")
    for workload, file in index["files"].items():
        for part in file["parts"]:
            path = Path("out") / part["name"] / "out/report.json"
            old, new = (json.loads((root / path).read_text())["functions"] for root in (saved, out))
            if old.keys() != new.keys() or old.keys() != set(part["functions"]):
                raise ValueError(f"{path}: different functions")
            for name, before in old.items():
                after = new[name]
                if before["status"] == after["status"]:
                    continue
                reason = after.get("reason")
                if workload == "legalize-store" and name in PACKED_STORES and after["status"] == "PROVED":
                    reason = "gmir-entry-v2 defines physical input lanes. Byte packing preserves each stored byte."
                    if before["status"] == "REFUTED":
                        folder, = (saved / path.parent / "evidence").glob(f"*-{name}")
                        replay = json.loads((saved / "out" / (part["name"] + ".replay") / "stdout").read_text())
                        prior, = [m for m in replay["manifests"] if Path(m["evidence"]).name == folder.name]
                        if (replay["status"] != "ACCEPTED" or prior["status"] != "ACCEPTED"
                                or before["function"]["theorem"] != "¬ GMIR.MemoryProgram.Refines ⟨[]⟩ Memory.old Memory.new"
                                or not packed_difference(folder, before["function"], prior["function"])):
                            raise ValueError(f"{part['name']}/{name}: unrecognized previous refutation")
                elif before["status"] in CLAIMS:
                    explanation = reason or (after.get("function") or {}).get("reason")
                    if after["status"] in CLAIMS or not isinstance(explanation, str) or not explanation.strip():
                        raise ValueError(f"{part['name']}/{name}: lost {before['status']}")
                yield dict(test=part["name"], case=name, old=before["status"], new=after["status"],
                           reason=reason, functionReason=(after.get("function") or {}).get("reason"))


def read(out, saved=None):
    rows, bad = judge(out)
    # The registry has the counts of this phase. Another count is a changed answer.
    known = {w["name"]: w for w in registry()}
    for x in rows:
        print(json.dumps(x))
        want = known[x["name"]]
        if {k: want["capture"][k] for k in ("source", "before", "after")} != {k: x[k] for k in ("source", "before", "after")}:
            bad.append(f"{x['name']}: the capture is not the one in the registry")
        if want["result"] != {k: x[k] for k in ("functions", "replayed")}:
            bad.append(f"{x['name']}: the registry has {want['result']}, and this run {x['functions']}, {x['replayed']} replayed")
    if missing := known.keys() - {x["name"] for x in rows}:
        bad.append("no output for " + ", ".join(sorted(missing)))
    for x in bad:
        print("FAIL", x, file=sys.stderr)
    if saved and not bad:
        for change in changes(saved, out):
            print(json.dumps(change), file=sys.stderr)
    return bool(bad)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("action", choices=("inputs", "run", "read"))
    ap.add_argument("directory", type=Path)
    ap.add_argument("--saved", type=Path, help="compare with the indexed output directory of stage D")
    ap.add_argument("--llvm", type=Path, default=Path("/home/nod/llvm-project"))
    ap.add_argument("--llc", type=Path, default=Path(os.environ.get("LLC") or "/home/nod/llvm-project/build/bin/llc"))
    args = ap.parse_args()
    out = args.directory.resolve()
    if args.action == "inputs":
        return inputs(out, args.llvm, args.llc)
    return run(out) if args.action == "run" else read(out, args.saved)


if __name__ == "__main__":
    sys.exit(main())
