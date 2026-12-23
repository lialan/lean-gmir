#!/usr/bin/env python3
"""Record what one checkout says about each production case, and compare two records.

    python3 -B -S tests/verdicts.py inputs INPUTS [--corpus DIR]
    python3 -B -S tests/verdicts.py record CHECKOUT INPUTS OUT [--jobs N] [--library-cache DIR] [--only REGEX]
                                                  [--replay]
    python3 -B -S tests/verdicts.py compare OLD NEW [--identities FILE]

`inputs` writes the inputs once, so two checkouts get the same files: the case tables of the tests, the saved fixtures of
tests/gmir, the pairs of CORPUS and the standalone rewrites of examples/ and tests/mir. tests/production_requests.py
adds the other requests of the tests. `record` runs `gmir` of CHECKOUT on them. It keeps the complete answer for each function: the verdict, the reason, the theorem,
the SHA-256 of the complete Lean text, the two programs, the text of each local statement and the content of each
certificate. With `--replay`, each output of a pair command and of `verify` also goes to strict replay. `record` then fails
if a PROVED or REFUTED answer (function, comparison, direction, position) has no evidence of its own that strict replay
accepted (`faults`). An output without a claim can have nothing to replay.

`record` has two parts, and a gate can run them one after the other:

    python3 -B -S tests/verdicts.py commands INPUTS COMMANDS [--only REGEX] [--replay]     the commands as JSON
    python3 -B -S tests/verdicts.py read INPUTS OUTPUTS OUT [--only REGEX] [--replay]      OUT/verdicts.json from their output

OUTPUTS has a directory for each command with `stdout`, `stderr`, `code` and `out`. `read` starts no command and writes
nothing into OUTPUTS.

`compare` fails for each difference, with one exception. Some fields identify the checker, so they contain hashes of
files. They differ if a checker file differs. `--identities` lists them. The id of a region is such a field too, and a
reason can name it. `compare` replaces it by the position of the region, so all other text must be equal. Times are not
compared. The two lists of fields name exact paths, so a function with the name of a field hides nothing.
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
# The files that have the case tables of `tables`.
SOURCES = {"test_regions", "refinement_cases", "choice_cases", "choice_flows", "flag_cases", "shift_cases", "division_cases",
           "control_cases", "bit_cases", "test_multi_result"}
# The commands that write region evidence for function pairs.
PAIRS = {"diff", "offline", "pass", "review", "validate"}
CLAIMS = {"PROVED", "REFUTED", "REGIONS_PROVED", "REGIONS_REFUTED"}
# The basis of each claim about a function, and the field of the manifest with the digest of its evidence.
FUNCTION = dict(PROVED=("function-theorem", "functionHash"), REFUTED=("function-refutation", "refutationHash"),
                REGIONS_PROVED=("regions", "instancesHash"), REGIONS_REFUTED=("regions", "instancesHash"))
# The files of a manifest and the fields with their digests.
FILES = {"capture.json": "captureHash", "contract.json": "contractHash", "alignment.json": "alignmentHash",
         "coverage.json": "coverageHash", "relations.json": "relationHash", "instances.json": "instancesHash",
         "composition.json": "compositionHash", "function.json": "functionHash", "refutation.json": "refutationHash",
         "regions.json": "regionsHash"}
# `field` gives the names below: * is the name of a function, and a position in a list has no name.
# Times and paths of one run.
VOLATILE = {"output", "functions.*.function.leanMs", "report.output", "report.libraryChecks", "report.leanProcesses",
            "report.libraryReuses", "report.libraryReplayReuses"}
# These fields contain the digest of the checker files or a digest of such a field.
# `graphs` in a claim is the digest of a graph document with the reference to its profile. `evidence` keeps the complete
# graph without this reference, so a difference of the graph itself is still a difference.
# A round of the alignment has the digest of its contract and the id of its plan, which has this digest.
IDENTITY = {
    "certificate.body.dependencies.files",
    "certificate.sha256",
    "certificateSHA256",
    "evidence.*.function.json.graphs.new",
    "evidence.*.function.json.graphs.old",
    "evidence.*.profile.new.json.provenance.opcodeTable",
    "evidence.*.profile.old.json.provenance.opcodeTable",
    "evidence.*.refutation.json.graphs.new",
    "evidence.*.refutation.json.graphs.old",
    "functions.*.alignmentRounds.alignment",
    "functions.*.alignmentRounds.contract",
    "functions.*.certificateSHA256",
    "functions.*.regions.instanceKey",
    "functions.*.regions.statementKey",
    "functions.*.semanticKey",
    "results.certificateSHA256",
    "results.semanticKey",
    "semanticKey",
}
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
    print(len(write_inputs(args.inputs, args.corpus)), "commands")


def write_inputs(out, corpus=None):
    sys.path.append(str(ROOT / "region-core/tests"))
    import region_fixtures as fx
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
    if corpus:
        corpora.append(("corpus", corpus, "*/before.mir"))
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
    return jobs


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
        key, k = "{}:{}:{}".format(ident["comparison"], ident["function"], ident.get("occurrence")), 1
        # Two runs of one command can have the same function.
        while key + (f":{k}" if k > 1 else "") in found:
            k += 1
        found[key + (f":{k}" if k > 1 else "")] = row
    return found


def certificates(where):
    """Rewrite hash to the digest of its certificate without the hashes of the checker files: statement, graph and proof."""
    found = {}
    # `prove --certificate` writes its file beside the output directory.
    for path in sorted([*(where / "out").rglob("*.gmir"), *where.glob("out.gmir")]):
        body = json.loads(path.read_text())["body"]
        del body["dependencies"]
        digest = hashlib.sha256(json.dumps(body, sort_keys=True).encode()).hexdigest()
        # Two functions of one output can have the same statement. Then the file is the same too.
        if found.setdefault(path.stem, digest) != digest:
            raise ValueError(f"two certificates for {path.stem}")
    return found


def directions(row):
    """The answers of one function: one, or one for each direction, or a list of them."""
    if isinstance(row, list):
        return row
    return [row[k] for k in ("forward", "reverse")] if "reverse" in row else [row]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(value):
    """The digest of a document, as `region_core.canon.digest` makes it."""
    return sha(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def load(path):
    """The document in a file, or None."""
    try:
        return json.loads(path.read_bytes())
    except (OSError, ValueError):
        return None


def last(done):
    """The answer of `gmir replay`: on stdout if it accepts, and on stderr if it rejects."""
    try:
        found = json.loads((done.stdout if done.returncode == 0 else done.stderr).strip().splitlines()[-1])
    except (ValueError, IndexError):
        found = None
    return found if isinstance(found, dict) else {}


def certified(row, raw, text):
    """The faults of one certificate: it must be the one that `row` names, for this text and with these answers."""
    try:
        package = json.loads(raw)
        body = package["body"]
        parts = [(row, body), *((row[k], body[k]) for k in ("forward", "reverse") if k in row)]
        same = [a["status"] == b["status"] for a, b in parts]
        if digest(body) != package["sha256"] or body["rewrite"].encode() != text:
            return ["the certificate is not that of the rewrite"]
    except (ValueError, KeyError, TypeError, AttributeError):
        return ["no certificate"]
    found = [] if all(same) else ["the certificate has another answer"]
    if row.get("certificateSHA256", sha(raw)) != sha(raw) or row.get("replay") != "ACCEPTED":
        found.append("the certificate is not the one that was replayed")
    return found


def overall(status, parts):
    """Can a summary with this status stand for answers with these ones?"""
    return {"PROVED": parts and set(parts) == {"PROVED"}, "REFUTED": "REFUTED" in parts, "PARTIAL": "PROVED" in parts}.get(
        status, status not in CLAIMS)


def owned(kind, answer):
    """(name, answer of one direction) for each answer of a pair command or of `verify`."""
    if kind == "verify":
        return [(Path(x["file"]).name, x) for x in answer.get("results", ())]
    # `diff` and `validate` have the names of the functions. The others put the comparison or the run before the name.
    return [(key if kind in ("diff", "validate") else key.rpartition(":")[2], x)
            for key, row in answer.get("functions", {}).items() for x in directions(row)]


def bound(kind, name, row, here, entry, texts):
    """The faults of the evidence in the directory `here` for the claim `row`."""
    manifest = load(here / "manifest.json")
    if manifest is None or digest(manifest) != entry["sha256"]:
        return ["no manifest"]
    if manifest["schema"] == "RegionStatement/v1":
        top, rewrite, name = here.parent.parent, row["rewrite"], row.get("certificate")
        if dict(manifest["claim"], sha256=entry["sha256"]) != entry or not name or \
                (manifest["rewrite"], manifest["certificate"], manifest["certificateHash"]) != (rewrite, name, row.get("certificateSHA256")):
            return ["the manifest is not that of this answer"]
        if not all((top / x).is_file() for x in (rewrite, name)):
            return ["no certificate"]
        text = (top / rewrite).read_bytes()
        return certified(row, (top / name).read_bytes(), text) + ([] if sha(text) + ".mir" == rewrite else ["another rewrite"])
    ident = manifest["identity"]
    if any(ident[k] != entry[k] for k in ("comparison", "function")) or (ident["occurrence"] or 0) != entry["occurrence"]:
        return ["the manifest is not that of this answer"]
    want = {n: manifest[k] for n, k in FILES.items()} | {
        f"{part}.{side}.json": manifest[k][side] for part, k in (("graph", "graphs"), ("profile", "profileHashes")) for side in ("old", "new")}
    docs = {n: load(here / n) for n, x in want.items() if x is not None}
    found = [f"no {n} of this manifest" for n, x in docs.items() if x is None or digest(x) != want[n]]
    basis, field_ = FUNCTION[row["status"]]
    if entry["basis"] != basis or not manifest[field_] or not manifest["contractHash"]:
        found.append("the manifest has no evidence for a claim")
    if found:
        return found
    # `proofRoot` is the digest of the plan and of all certificates.
    if manifest["proofRoot"] != digest(dict(plan=digest(load(here / "proof-plan.json")),
                                            certificates=sorted({sha(x.read_bytes()) for x in here.glob("*.gmir")}))):
        found.append("no certificate of a region")
    if row["status"] in ("PROVED", "REFUTED"):
        doc = docs["function.json" if row["status"] == "PROVED" else "refutation.json"]
        own = row.get("function") or {}
        if (own.get("status"), own.get("theorem"), row["conclusion"]) != (row["status"], doc["theorem"], doc["conclusion"]):
            found.append("the evidence is for another theorem")
    states = {x["regionId"]: "REGION_" + x["status"] for x in docs.get("instances.json", {}).get("instances", ())}
    if any(x["status"] in ("REGION_PROVED", "REGION_REFUTED") and states.get(x["id"]) != x["status"] for x in row.get("regions") or ()):
        found.append("a region has another answer")
    if kind == "diff" and sorted(
            x["sha256"] for x in docs["capture.json"]["snapshots"].values() if "sha256" in x) != sorted(map(sha, texts)):
        found.append("the evidence is for other input files")
    return found


def faults(kind, where, answer, replay, texts=()):
    """Each claim of one output that has no evidence of its own, or that strict replay did not accept.

    `where` has the output of the command, and `replay` is the finished replay of it or None. `texts` are the input files.
    The answers and the index of the output (run.json) must be the same list, so evidence can stand for one answer only.
    """
    if not isinstance(answer, dict):
        return []
    out, claimed = where / "out", answer.get("status") in CLAIMS
    if kind == "prove":
        # `prove` writes no evidence directory. It prints the certificate that it replayed, or writes it to a file.
        if not claimed and not any(answer.get(k, {}).get("status") in CLAIMS for k in ("forward", "reverse")):
            return []
        own = load(where / "stdout") or {}
        raw = (json.dumps(own["certificate"], sort_keys=True, separators=(",", ":")).encode() + b"\n" if isinstance(own.get("certificate"), dict)
               else (where / "out.gmir").read_bytes() if (where / "out.gmir").is_file() else b"")
        return certified(answer, raw, *texts) + ([] if "forward" not in answer or overall(
            answer["status"], [answer[k]["status"] for k in ("forward", "reverse")]) else ["the directions have another answer"])
    if kind not in PAIRS | {"verify"}:
        return ["this command can make no claim"] if claimed else []
    rows, found = owned(kind, answer), []
    parts = [x["status"] for _, x in rows if "status" in x]
    report = load(out / "report.json") or {}
    for status in (answer.get("status"), (report.get("summary") or {}).get("verdict")):
        if not overall(status, parts):
            found.append(f"no answers for the summary {status}")
    for name, row in answer.get("functions", {}).items() if kind != "verify" else ((n, x) for n, x in rows):
        if isinstance(row, dict) and "forward" in row and "reverse" in row and not overall(
                row.get("status"), [row[k]["status"] for k in ("forward", "reverse")]):
            found.append(f"{name}: the directions have another answer")
    entries = (load(out / "run.json") or {}).get("manifests", [])
    named = [(n, x) for n, x in rows if "direction" in x]
    found += [f"{n}: a claim without a direction" for n, x in rows if "direction" not in x and x.get("status") in CLAIMS]
    free = list(entries)
    pairs = []
    for name, row in named:
        same = [e for e in free if e["function"] == name and all(e[k] == row.get(k) for k in (
            "comparison", "direction", "status", "basis", "conclusion", "semanticKey", "reason"))]
        # The results of `verify` have the order of the index.
        if not same or kind == "verify" and (same[0] is not free[0] or same[0]["input"] != row["file"]):
            found.append(f"{name}: {row['status']} is not in run.json")
            continue
        free.remove(same[0])
        pairs.append((name, row, same[0]))
    if free:
        found.append("run.json has answers that the report does not have")
    if kind == "verify" and texts and [sha(x) + ".mir" for x in texts] != [x["rewrite"] for _, x in rows]:
        found.append("the results are not those of the input files")
    claims = [(n, x, e) for n, x, e in pairs if x["status"] in CLAIMS or any(
        x.get(k, {}).get("status") in CLAIMS for k in ("forward", "reverse"))]
    if replay is None:
        return found + [f"{n}: no strict replay" for n, *_ in claims]
    result = last(replay)
    if replay.returncode:
        # No manifest at all, or no manifest of a region.
        nothing = result.get("reason", "").startswith(("no region evidence below ", *(() if entries else ("no evidence manifest below ",))))
        return found + [f"{n}: strict replay rejected the output" for n, *_ in claims] + (
            [] if nothing or claims else ["strict replay rejected the output"])
    checked = {"/".join(x["evidence"].split("/")[-2:]): x for x in result.get("manifests", ())}
    if result.get("status") != "ACCEPTED" or checked.keys() != {e["path"] for e in entries} or len(checked) != len(result["manifests"]):
        return found + ["strict replay did not accept each manifest"]
    for name, row, entry in pairs:
        x = checked[entry["path"]]
        if x.get("claim") != {k: entry[k] for k in ("status", "basis", "conclusion")}:
            found.append(f"{name}: strict replay has another claim")
    for name, row, entry in claims:
        x = checked[entry["path"]]
        if x["status"] != "ACCEPTED" or row["status"] in ("PROVED", "REFUTED") and row["basis"] in ("function-theorem", "function-refutation") \
                and (x.get("function") or {}).get("status") != row["status"]:
            found.append(f"{name}: strict replay accepted no evidence for {row['status']}")
        found += [f"{name}: {y}" for y in bound(kind, name, row, out / entry["path"], entry, texts)]
    return found


def selected(args):
    jobs = json.loads((args.inputs / "jobs.json").read_text())
    return {n: j for n, j in jobs.items() if re.search(args.only, n)}


def plan(jobs, source, replay):
    """Name to {argv, after}. {out} is the output directory of the command, and {out:NAME} is that of another one."""
    commands = {}
    for name, job in jobs.items():
        kind, *rest = job["command"]
        rest = [str(source / x) if x.endswith(".mir") and "{" not in x else x.replace("{in}", str(source)) for x in rest]
        output = ["--output", "{out}"] if kind in PAIRS | {"verify"} else []
        settings = [f"{k}={v}" for k, v in job.get("env", {}).items()]
        commands[name] = dict(argv=[*(["env", *settings] if settings else []), ".lake/build/bin/gmir", kind, *rest, *output])
        if replay and kind in PAIRS | {"verify"} and "--diff-only" not in rest:
            commands[name + ".replay"] = dict(argv=[".lake/build/bin/gmir", "replay", "--evidence", f"{{out:{name}}}", "--strict"],
                                              after=name)
    return commands


def commands(args):
    found = plan(selected(args), args.inputs.resolve(), args.replay)
    args.commands.write_text(json.dumps(found, indent=1) + "\n")
    print(len(found), "commands")
    return not found


def execute(checkout, found, out, jobs, env):
    """Run the commands of `plan`. Keep the output of each one, also if it fails."""
    def one(name):
        where = out / name
        where.mkdir()
        argv = [re.sub(r"\{out(?::([\w.-]+))?\}", lambda m: str(out / (m[1] or name) / "out"), x) for x in found[name]["argv"]]
        with slot(), open(where / "stdout", "wb") as a, open(where / "stderr", "wb") as b:
            code = subprocess.run(argv, cwd=checkout, env=env, stdout=a, stderr=b, stdin=subprocess.DEVNULL).returncode
        (where / "code").write_text(f"{code}\n")
        print(name, code, flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        for later in (False, True):
            list(pool.map(one, [n for n, x in found.items() if ("after" in x) == later]))


def finished(where):
    return subprocess.CompletedProcess([], int((where / "code").read_text()), *(
        (where / x).read_text(errors="replace") for x in ("stdout", "stderr")))


def answered(kind, done, where, places):
    """The complete answer of one command. `places` maps the paths of this run to names."""
    def plain(text):
        for path, name in places:
            text = text.replace(str(path), name)
        return text
    target, report = where / "out", where / "out/report.json"
    # `gmir verify` also writes a report.json, with the text that it prints. Only PAIRS have a table of functions.
    if kind in PAIRS and report.is_file():
        doc = json.loads(report.read_text())
        answer = dict(functions=doc.get("functions", {}), evidence=evidence(target))
        if kind != "diff":
            doc = json.loads(plain(json.dumps(doc)))
            answer["functions"] = doc.pop("functions", {})
            for k, run in enumerate(doc.get("runs", ())):
                for part in ("functions", "validation"):
                    for name, row in run.pop(part, {}).items():
                        # `offline` names each function of its runs in the table of the report too.
                        if kind != "offline":
                            answer["functions"][f"{k}:{part}:{name}"] = row
            answer["report"] = doc
            # `llc` writes the path of its input into a dump, and `gmir pass` puts this input into the output directory. So
            # the digest of a dump with such a path becomes the digest of the text without the path.
            text = json.dumps(answer)
            for path in sorted(x for x in target.rglob("*") if x.is_file()):
                raw = path.read_bytes()
                if str(target).encode() in raw:
                    text = text.replace(hashlib.sha256(raw).hexdigest(), hashlib.sha256(
                        raw.replace(str(target).encode(), b"OUTPUT")).hexdigest())
            answer = json.loads(text)
    else:
        try:
            answer = json.loads(done.stdout.replace(str(target), "OUTPUT"))
            if isinstance(answer, dict) and isinstance(answer.get("certificate"), dict):
                # `prove` prints the certificate. The table has the hash of each checker file, so it is one field here.
                table = answer["certificate"]["body"]["dependencies"]
                table["files"] = hashlib.sha256(json.dumps(table["files"], sort_keys=True).encode()).hexdigest()
        except ValueError:
            answer = dict(text=plain(done.stdout + done.stderr))
    if isinstance(answer, dict) and (target.is_dir() or (where / "out.gmir").is_file()):
        answer["certificates"] = certificates(where)
    return answer


def read(args):
    """Make verdicts.json from the output of each command. Start nothing, and write nothing into the outputs."""
    source, outputs, failed, rows = args.inputs.resolve(), args.outputs.resolve(), {}, {}
    args.out.mkdir(parents=True, exist_ok=True)
    jobs = selected(args)
    found = plan(jobs, source, args.replay)
    if missing := [n for n in found if not (outputs / n / "code").is_file()]:
        print("no output:", ", ".join(sorted(missing)))
        return True
    for name, job in jobs.items():
        where, kind = outputs / name, job["command"][0]
        done = finished(where)
        answer = answered(kind, done, where, [(where / "out", "OUTPUT"), (source, "INPUTS"), (args.checkout.resolve(), "CHECKOUT")])
        rows[name] = dict(code=done.returncode, answer=answer)
        if done.returncode < 0:
            failed[name] = ["a signal stopped the command"]
        elif args.replay:
            replay = finished(outputs / (name + ".replay")) if name + ".replay" in found else None
            # A command that rejects its input writes no output. Then it has no table of functions, and nothing to replay.
            if done.returncode > 0 and not (where / "out/report.json").exists():
                replay = None
            texts = [path.read_bytes() for x in job["command"][1:] if not x.startswith(("-", "{out}")) and (
                path := source / x.replace("{in}/", "")).is_file()]
            if wrong := faults(kind, where, answer, replay, texts):
                failed[name] = wrong
    (args.out / "verdicts.json").write_text(json.dumps(rows, indent=1, sort_keys=True) + "\n")
    if args.replay:
        for name, wrong in sorted(failed.items()):
            print(f"{name}: {'; '.join(wrong)}"[:2000])
        print("replay failures:", ", ".join(sorted(failed)) or "none")
    return bool(failed or not rows)


def record(args):
    checkout, args.outputs = args.checkout.resolve(), args.out.resolve()
    args.out.mkdir(parents=True)
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    if args.library_cache:
        env |= {"GMIR_TEST_LIBRARY_CACHE": str(args.library_cache.resolve()), "GMIR_TEST_LIBRARY_CACHE_REPLAY": "1"}
    execute(checkout, plan(selected(args), args.inputs.resolve(), args.replay), args.outputs, args.jobs, env)
    return read(args)


def leaves(value, path=()):
    """Yield (path, leaf). A string that is JSON or a long text stays one leaf."""
    if isinstance(value, dict) and value:
        for k, v in value.items():
            yield from leaves(v, (*path, k))
    elif isinstance(value, list) and value:
        for k, v in enumerate(value):
            yield from leaves(v, (*path, k))
    else:
        yield path, value


def field(path):
    """The name of a field without the name of the function, its direction and positions."""
    kind, *rest = path[1:] if path[0] == "answer" and len(path) > 1 else path
    if kind in ("functions", "evidence") and rest:
        rest = rest[2:] if kind == "functions" and rest[1:2] in (["forward"], ["reverse"]) else rest[1:]
        rest = ["*", *rest]
    return ".".join([str(kind), *(k for k in rest if type(k) is not int)])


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
        k = 0
        for part in directions(row):
            ids = [r["id"] for r in part.get("regions") or ()]
            if len(set(ids)) != len(ids):
                raise ValueError(f"{name}: two regions have one id")
            for x in ids:
                text, count = re.subn(rf"\b{re.escape(x)}\b", f"region-{k}", text)
                seen += [x] * count
                k += 1
        functions[name] = result = json.loads(text)
        for part in directions(result):
            for turn in part.get("alignmentRounds") or ():
                # The regions of an earlier round are not in the answer, so only the id can be left out.
                if turn["reason"]:
                    seen += re.findall(r"\bregion ([0-9a-f]{16})\b", turn["reason"])
                    turn["reason"] = re.sub(r"\bregion [0-9a-f]{16}\b", "region of this round", turn["reason"])
    return dict(answer, functions=functions), seen


def verdicts(rows):
    """(command, function or position, direction) to (status, reason), for the counts."""
    found = {}
    for name, row in rows.items():
        answer = row["answer"]
        items = (answer.get("functions") or dict(enumerate(answer.get("results", ())))) if isinstance(answer, dict) else None
        for f, x in (items or {name: answer}).items():
            for k, y in enumerate(directions(x) if isinstance(x, (dict, list)) else [{}]):
                found[name, f, k] = (y.get("status"), y.get("reason"))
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
            if path in a and path in b and a[path] == b[path] or field(path) in VOLATILE:
                continue
            if path in a and path in b and field(path) in IDENTITY:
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
    p = sub.add_parser("commands")
    p.add_argument("inputs", type=Path)
    p.add_argument("commands", type=Path)
    p.add_argument("--only", default="")
    p.add_argument("--replay", action="store_true")
    p.set_defaults(run=commands)
    p = sub.add_parser("read")
    for name in ("inputs", "outputs", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--only", default="")
    p.add_argument("--replay", action="store_true")
    p.add_argument("--checkout", type=Path, default=ROOT, help="the checkout that made OUTPUTS")
    p.set_defaults(run=read)
    p = sub.add_parser("compare")
    p.add_argument("old", type=Path)
    p.add_argument("new", type=Path)
    p.add_argument("--identities", type=Path)
    p.set_defaults(run=compare)
    args = ap.parse_args()
    return args.run(args)


if __name__ == "__main__":
    sys.exit(main())
