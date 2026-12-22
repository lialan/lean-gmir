#!/usr/bin/env python3
"""Record what one checkout says about each production case, and compare two records.

    python3 -B -S tests/verdicts.py inputs INPUTS [--corpus DIR]
    python3 -B -S tests/verdicts.py record CHECKOUT INPUTS OUT [--jobs N] [--library-cache DIR] [--only REGEX]
                                                  [--replay]
    python3 -B -S tests/verdicts.py compare OLD NEW [--identities FILE]

`inputs` writes the inputs once, so two checkouts get the same files: the case tables of the tests, the saved fixtures of
tests/gmir, the pairs of CORPUS and the standalone rewrites of examples/ and tests/mir. `record` runs `gmir diff` or
`gmir verify` of CHECKOUT on them. It keeps the complete answer for each function: the verdict, the reason, the theorem,
the SHA-256 of the complete Lean text, the two programs, the text of each local statement and the content of each
certificate. With `--replay`, each output
of `gmir diff` also goes to strict replay. `record` then fails if replay does not accept an output, unless the output has no
claim and no evidence.

`compare` fails for each difference, with one exception. Some fields identify the checker, so they contain hashes of
files. They differ if a checker file differs. `--identities` lists them. The id of a region is such a field too, and a
reason can name it. `compare` replaces it by the position of the region, so all other text must be equal. Times are not
compared.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from slots import slot

ROOT = Path(__file__).resolve().parents[1]
BATCH = 8
# Times and paths of one run.
VOLATILE = {"leanMs", "timing", "path", "output", "seconds", "stats", "elapsed", "elapsedMs"}
# These fields contain the digest of the checker files or a digest of such a field.
IDENTITY = {"semanticKey", "statementKey", "instanceKey", "checkerDeps", "dependencies", "certificate",
            "certificateSha256", "certificateSHA256", "manifest", "sha256", "certificateHash", "searchDeps", "producer"}


def tables():
    """Name to {function: (old lines, new lines)}, and the options of the command."""
    import bit_cases
    import choice_cases
    import choice_flows
    import control_cases
    import division_cases
    import flag_cases
    import refinement_cases
    import shift_cases
    import test_multi_result
    import test_regions
    plain = dict(regions=test_regions.cases(), refinement=refinement_cases.build(), choice=choice_cases.build(),
                 flows=choice_flows.build(), flags=flag_cases.build(), shifts=shift_cases.build(),
                 divisions=division_cases.build(), control=control_cases.build(), bits=bit_cases.build(),
                 results=test_multi_result.cases())
    for name, table in plain.items():
        yield name, table, []
    yield "refinement_total", plain["refinement"], ["--total"]


def inputs(args):
    sys.path.append(str(ROOT / "region-core/tests"))
    import region_fixtures as fx
    out = args.inputs
    out.mkdir(parents=True)
    jobs = {}

    def pair(name, before, after, options=()):
        where = out / name
        where.mkdir()
        (where / "before.mir").write_text(before)
        (where / "after.mir").write_text(after)
        jobs[name] = dict(command=["diff", f"{name}/before.mir", f"{name}/after.mir", "--forward", *options])
    for table, cases, options in tables():
        names = sorted(cases)
        for k in range(0, len(names), BATCH):
            part = {n: cases[n][:2] for n in names[k:k + BATCH]}
            pair(f"{table}-{k // BATCH}", *(fx.module({n: list(c[s]) for n, c in part.items()}) for s in (0, 1)), options)
    corpora = [("fixture", ROOT / "tests/gmir/fixtures", "**/before.mir")]
    if args.corpus:
        corpora.append(("corpus", args.corpus, "*/before.mir"))
    for kind, base, pattern in corpora:
        for before in sorted(base.glob(pattern)):
            after = before.with_name("after.mir")
            if after.is_file():
                name = "-".join([kind, *before.parent.relative_to(base).parts])
                pair(name, before.read_text(), after.read_text())
    files = [*sorted((ROOT / "examples").glob("*.mir")), *sorted((ROOT / "tests/mir").glob("*.mir"))]
    for path in files:
        name = f"rewrite-{path.parent.name}-{path.stem}"
        (out / (name + ".mir")).write_bytes(path.read_bytes())
        jobs[name] = dict(command=["verify", name + ".mir", "--explain"])
    (out / "jobs.json").write_text(json.dumps(jobs, indent=1, sort_keys=True) + "\n")
    print(len(jobs), "commands")


def evidence(directory):
    """Comparison and function name to the exact claims below one evidence directory."""
    found = {}
    for path in sorted(directory.glob("evidence/*/manifest.json")):
        manifest, here = json.loads(path.read_text()), path.parent
        ident = manifest.get("identity")
        if ident is None:
            continue
        row = {}
        for name in ("function.json", "refutation.json"):
            if (here / name).is_file():
                doc = json.loads((here / name).read_text())
                row[name] = {k: doc.get(k) for k in ("theorem", "axioms", "lean", "programs", "inputs", "ends", "conclusion",
                                                     "graphs")}
        for name in ("graph.old.json", "graph.new.json"):
            if (here / name).is_file():
                # The graph names its profile, and the profile has the digest of the opcode declarations.
                row[name] = {k: v for k, v in json.loads((here / name).read_text()).items() if k != "profileRef"}
                row[name.replace("graph", "profile")] = json.loads((here / name.replace("graph", "profile")).read_text())
        if (here / "instances.json").is_file():
            rows = json.loads((here / "instances.json").read_text())["instances"]
            row["statements"] = [dict(status=x["status"], text=(here / x["rewrite"]).read_text() if x["rewrite"] else None)
                                 for x in rows]
        found["{}:{}:{}".format(ident["comparison"], ident["function"], ident.get("occurrence"))] = row
    return found


def certificates(directory):
    """Rewrite hash to the digest of its certificate without the hashes of the checker files: statement, graph and proof."""
    found = {}
    for path in sorted(directory.rglob("*.gmir")):
        body = json.loads(path.read_text())["body"]
        del body["dependencies"]
        digest = hashlib.sha256(json.dumps(body, sort_keys=True).encode()).hexdigest()
        # Two functions of one output can have the same statement. Then the file is the same too.
        if found.setdefault(path.stem, digest) != digest:
            raise ValueError(f"two certificates for {path.stem}")
    return found


def replayed(done, answer):
    """True if strict replay accepted the output, or if the output has nothing to replay and claims nothing."""
    try:
        # `gmir replay` prints an answer to stdout and a rejection to stderr.
        result = json.loads((done.stdout if done.returncode == 0 else done.stderr).strip().splitlines()[-1])
    except (ValueError, IndexError):
        return False
    if done.returncode == 0:
        return result.get("status") == "ACCEPTED"
    claims = [x for row in answer.get("functions", {}).values() for x in (row if isinstance(row, list) else [row])
              if x.get("status") in ("PROVED", "REFUTED", "REGIONS_PROVED", "REGIONS_REFUTED")]
    return not claims and result.get("reason", "").startswith("no region evidence below ")


def record(args):
    checkout, source, out = (p.resolve() for p in (args.checkout, args.inputs, args.out))
    out.mkdir(parents=True)
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    if args.library_cache:
        env |= {"GMIR_TEST_LIBRARY_CACHE": str(args.library_cache.resolve()), "GMIR_TEST_LIBRARY_CACHE_REPLAY": "1"}

    failed = []

    def run(item):
        name, job = item
        kind, *rest = job["command"]
        command = [".lake/build/bin/gmir", kind, *(str(source / x) if x.endswith(".mir") else x for x in rest)]
        target = out / name
        command += ["--output", str(target)]
        with slot():
            done = subprocess.run(command, cwd=checkout, env=env, capture_output=True, text=True)
        (out / (name + ".log")).write_text(done.stdout + done.stderr)
        report = target / "report.json"
        # `gmir verify` also writes a report.json, with the text that it prints. Only `gmir diff` has a table of functions.
        if kind == "diff" and report.is_file():
            answer = dict(functions=json.loads(report.read_text())["functions"], evidence=evidence(target))
        else:
            try:
                answer = json.loads(done.stdout)
            except ValueError:
                answer = dict(text=(done.stdout + done.stderr).replace(str(checkout), "CHECKOUT"))
        if args.replay and kind == "diff":
            with slot():
                again = subprocess.run([".lake/build/bin/gmir", "replay", "--evidence", str(target), "--strict"], cwd=checkout,
                                       env=env, capture_output=True, text=True)
            (out / (name + ".replay.log")).write_text(again.stdout + again.stderr)
            if not replayed(again, answer):
                failed.append(name)
        if isinstance(answer, dict) and target.is_dir():
            answer["certificates"] = certificates(target)
        print(name, done.returncode, flush=True)
        return name, dict(code=done.returncode, answer=answer)
    jobs = json.loads((source / "jobs.json").read_text())
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = dict(pool.map(run, [x for x in jobs.items() if re.search(args.only, x[0])]))
    (out / "verdicts.json").write_text(json.dumps(rows, indent=1, sort_keys=True) + "\n")
    if args.replay:
        print("replay failures:", ", ".join(sorted(failed)) or "none")
    return bool(failed or not rows)


def leaves(value, path=()):
    """Yield (path, leaf). A string that is JSON or a long text stays one leaf."""
    if isinstance(value, dict) and value:
        for k, v in value.items():
            # A row of the report has the path of its evidence. The table `evidence` of the answer has the claims.
            if k not in VOLATILE and not (k == "evidence" and isinstance(v, str)):
                yield from leaves(v, (*path, k))
    elif isinstance(value, list) and value:
        for k, v in enumerate(value):
            yield from leaves(v, (*path, k))
    else:
        yield path, value


def hashed(path):
    """The field contains a digest of checker files.

    A round of the alignment has the digest of its contract and the id of its plan, which has this digest.
    `graphs` in a claim is the digest of a graph document with the reference to its profile. `evidence` keeps the complete
    graph without this reference, so a difference of the graph itself is still a difference.
    """
    return any(k in IDENTITY for k in path) or path[-2:] in (
        ("provenance", "opcodeTable"), ("graphs", "old"), ("graphs", "new")) or \
        "alignmentRounds" in path and path[-1] in ("alignment", "contract")


def field(path):
    """The name of a field without the name of the function and without positions."""
    kind, *rest = [k for k in path if k != "answer"]
    return ".".join([kind, *("*" if n == 0 and kind in ("functions", "evidence") else k for n, k in enumerate(rest)
                             if type(k) is not int)])


def positioned(answer):
    """Replace each region id by the position of the region in its function. Return the answer and the ids that it had.

    `local_id` of RegionCore makes the id from the region document, and this has the hash of the contract and the profiles.
    """
    seen = []
    if not isinstance(answer, dict) or "functions" not in answer:
        return answer, seen
    functions = {}
    for name, row in answer["functions"].items():
        text = json.dumps(row)
        for part in row if isinstance(row, list) else [row]:
            ids = [r["id"] for r in part.get("regions") or ()]
            if len(set(ids)) != len(ids):
                raise ValueError(f"{name}: two regions have one id")
            for k, x in enumerate(ids):
                text, count = re.subn(rf"\b{re.escape(x)}\b", f"region-{k}", text)
                seen += [x] * count
        functions[name] = result = json.loads(text)
        for part in result if isinstance(result, list) else [result]:
            for turn in part.get("alignmentRounds") or ():
                # The regions of an earlier round are not in the answer, so only the id can be left out.
                if turn["reason"]:
                    seen += re.findall(r"\bregion ([0-9a-f]{16})\b", turn["reason"])
                    turn["reason"] = re.sub(r"\bregion [0-9a-f]{16}\b", "region of this round", turn["reason"])
    return dict(answer, functions=functions), seen


def verdicts(rows):
    """(command, function) to (status, reason), for the counts."""
    found = {}
    for name, row in rows.items():
        answer = row["answer"]
        items = answer.get("functions") if isinstance(answer, dict) else None
        for f, x in (items or {name: answer}).items():
            for y in x if isinstance(x, list) else [x]:
                found[name, f, y.get("comparison")] = (y.get("status"), y.get("reason"))
    return found


def claims(rows):
    """How many exact claims a record has. A comparison without them shows nothing."""
    found = dict(theorems=0, programs=0, statements=0, certificates=0)
    for row in rows.values():
        if isinstance(row["answer"], dict):
            found["certificates"] += len(row["answer"].get("certificates", ()))
        else:
            continue
        for x in (row["answer"].get("evidence") or {}).values():
            docs = [x[k] for k in ("function.json", "refutation.json") if k in x]
            found["theorems"] += sum(bool(d["theorem"]) for d in docs)
            found["programs"] += sum(len(d["programs"] or ()) for d in docs)
            found["statements"] += sum(s["text"] is not None for s in x.get("statements", ()))
    return found


def compare(args):
    old, new = (json.loads((p / "verdicts.json").read_text()) for p in (args.old, args.new))
    wrong, identities = [], {}
    for name in sorted(old.keys() | new.keys()):
        if name not in old or name not in new:
            wrong.append(f"{name}: only in the {'old' if name in old else 'new'} record")
            continue
        (a, some), (b, others) = (positioned(x[name]["answer"]) for x in (old, new))
        if some != others:
            identities.setdefault("functions.*.regions.id, also in a reason", []).append(name)
        a, b = (dict(leaves(dict(code=x[name]["code"], answer=y))) for x, y in ((old, a), (new, b)))
        for path in sorted(a.keys() | b.keys(), key=str):
            if path in a and path in b and a[path] == b[path]:
                continue
            if path in a and path in b and hashed(path):
                identities.setdefault(field(path), []).append(name)
            else:
                show = [str(x.get(path, "missing"))[:300] for x in (a, b)]
                wrong.append(f"{name}: {'.'.join(map(str, path))}\n  old {show[0]}\n  new {show[1]}")
    seen = verdicts(old)
    counts = {}
    for status, _ in seen.values():
        counts[str(status)] = counts.get(str(status), 0) + 1
    print(f"{len(old)} commands, {len(seen)} answers:", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    compared = [claims(x) for x in (old, new)]
    print("claims in the old record:", compared[0], "and in the new one:", compared[1])
    print(f"{len(identities)} fields with file hashes differ in {sum(map(len, identities.values()))} places")
    if args.identities:
        args.identities.write_text("".join(f"{k}\t{len(v)}\n" for k, v in sorted(identities.items())))
    for line in wrong[:40]:
        print("DIFFERENT", line)
    print(f"differences: {len(wrong)}")
    return bool(wrong or not seen or not all(all(x.values()) for x in compared))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(required=True)
    p = sub.add_parser("inputs")
    p.add_argument("inputs", type=Path)
    p.add_argument("--corpus", type=Path)
    p.set_defaults(run=inputs)
    p = sub.add_parser("record")
    for name in ("checkout", "inputs", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--library-cache", type=Path)
    p.add_argument("--only", default="")
    p.add_argument("--replay", action="store_true")
    p.set_defaults(run=record)
    p = sub.add_parser("compare")
    p.add_argument("old", type=Path)
    p.add_argument("new", type=Path)
    p.add_argument("--identities", type=Path)
    p.set_defaults(run=compare)
    args = ap.parse_args()
    return args.run(args)


if __name__ == "__main__":
    sys.exit(main())
