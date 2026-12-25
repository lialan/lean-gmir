"""Read saved comparisons. No process invocation, file writes or proof search."""
from collections import Counter
import hashlib
import json
import re
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "phase26"))
import report  # noqa: E402


def load(file):
    return json.loads(file.read_bytes())


def check(condition, where):
    if not condition:
        raise ValueError(str(where))


def answer(folder):
    code = int((folder / "code").read_text())
    out, err = [(folder / name).read_text() for name in ("stdout", "stderr")]
    for text in ((err, out) if code else (out, err)):
        for line in reversed(text.splitlines()):
            if line.startswith("{"):
                return code, json.loads(line)
    return code, {}


def comparison(out, name, expected, replay="ACCEPTED"):
    """Check one capture and every function claim against the strict replay of this output."""
    folder = out / name
    code, doc = answer(folder)
    path = folder / "out/report.json"
    if expected is None:
        check(code and not path.exists() and any((folder / s).read_text().strip() for s in ("stdout", "stderr")), name)
        return {}
    if isinstance(expected, str):
        check(doc.get("status") == expected, name)
        saved = load(path)
        check({k: v for k, v in doc.items() if k != "output"} == saved, path)
        files = list((folder / "out/evidence").glob("*/manifest.json"))
        check(len(files) == len(saved["results"]) == 1, name)
        manifest = load(files[0])
        check(manifest["claim"]["status"] == saved["results"][0]["status"] == expected, files[0])
        if expected in report.BASES:
            cert = path.parent / manifest["certificate"]
            check(not code and cert.is_file() and hashlib.sha256(cert.read_bytes()).hexdigest() == manifest["certificateHash"], cert)
        else:
            check(code and not manifest["certificate"], name)
        return {}
    check(code in (0, 1) and path.is_file(), folder)
    rows = load(path)["functions"]
    check(rows and (not expected or {n: r["status"] for n, r in rows.items()} == expected), (name, expected))
    check(not any(r["status"] in ("TOOL_ERROR", "INVALID_INPUT") for r in rows.values()), name)
    code, again = answer(out / (name + ".replay"))
    accepted = code == 0 and again.get("status") == "ACCEPTED"
    check(accepted if replay == "ACCEPTED" else code and again.get("reason"), (name, again.get("reason")))
    checked = {Path(m["evidence"]).name: m for m in again.get("manifests", [])}
    index = load(folder / "out/run.json")["manifests"]
    check(len(checked) == len(again.get("manifests", [])), name)
    check(len(index) == len({r["function"] for r in index}), name)
    claims = {r["function"]: r for r in index if r["status"] in report.BASES}
    check(set(claims) == {n for n, r in rows.items() if r["status"] in report.BASES}, name)
    for n, row in rows.items():
        verdict = row["status"]
        f = row.get("function") or {}
        if verdict not in report.BASES:
            check(f.get("status") not in report.BASES, (name, n))
            continue
        manifest = folder / "out" / claims[n]["path"] / "manifest.json"
        m = checked.get(manifest.parent.name, {})
        g = m.get("function") or {}
        check(accepted and manifest.is_file() and m.get("status") == "ACCEPTED" and
              row["scope"] == "Function" and row["basis"] == report.BASES[verdict] and
              row["direction"] == "new_refines_old" and f["theorem"] == g.get("theorem") and
              f["status"] == verdict == claims[n]["status"] == m["claim"]["status"] == g["status"] and
              f.get("inputs") == g.get("inputs") and row.get("assumptions") == g.get("assumptions") and
              load(manifest)["checkerDeps"] == again["checkerDeps"], (name, n, verdict))
    return rows


def denominators(inputs, reports):
    """Count each function once. Include gaps and ambiguous types in the workload denominator."""
    inventory = load(Path(__file__).with_name("forms.json"))
    ops = {k for k, op in inventory["opcodes"].items() if any(f["status"] == "mandatory" for f in op["forms"])}
    operation = re.compile(r"\b(?:" + "|".join(sorted(ops)) + r")\b")
    changed, scope = Counter(), Counter()
    for n, data in reports.items():
        sides = [report.bodies(inputs / n / (a + ".mir"), data[b]["sha256"]) for a, b in (("before", "base"), ("after", "head"))]
        for f, row in data["functions"].items():
            status = row["status"]
            if status in ("NO_GMIR_CHANGE", "NO_COMPARABLE_GMIR"):
                continue
            changed[status] += 1
            if any(operation.search(line) for side in sides for line in side.get(f, [])):
                scope[status] += 1

    def totals(group):
        decided = sum(group[k] for k in report.BASES)
        total = sum(group.values())
        return dict(byStatus=group, denominator=total, functionClaims=decided, share=decided / total if total else "N/A")

    return dict(changed=totals(changed), withMandatoryOpcode=totals(scope),
                outsideFloatingWorkload=sum(changed.values()) - sum(scope.values()))


def historical(old, raw, inputs, *, pairs=81):
    runs, base = report.load(old)
    current, by_status, checked = {}, Counter(), Counter()
    for name in base:
        folder = raw / name
        code, again = answer(raw / (name + ".replay"))
        rows = comparison(raw, name, {}, "REJECTED" if code else "ACCEPTED")
        current[name] = load(folder / "out/report.json")
        if code:
            manifests = [load(p) for p in (folder / "out").rglob("manifest.json")]
            check(manifests and code == 1 and again.get("diagnostic") == "REPLAY_REJECTED" and
                  again["reason"].startswith("no region evidence below ") and
                  all(r["status"] in report.NO_CLAIM for r in rows.values()) and
                  all(m["schema"] != "RegionStatement/v1" and m.get("contractHash") is None for m in manifests), name)
        for row in rows.values():
            by_status[row["status"]] += 1
            if row["status"] in report.BASES:
                checked[row["status"]] += 1
    check(len(base) == runs["pairs"] == pairs, "corpus denominator")
    equal, legacy = report.input_facts(inputs, current)
    changes = []
    for n, f, x, y in report.functions(base, current):
        if (x["status"], report.reason(x)) == (y["status"], report.reason(y)):
            continue
        same = (n, f) in equal
        opaque = same and y["status"] == "UNSUPPORTED" and report.reason(y) == "nondeterministic-value" and report.opaque_afn(raw / n / "out", f)
        kind = report.classify(x, y, same, opaque, legacy_target=(n, f) in legacy)
        changes.append(dict(fixture=n, function=f, before=x["status"], after=y["status"], reason=y.get("reason"),
                            theorem=(y.get("function") or {}).get("theorem"), investigation=kind))
    print(json.dumps(dict(base=report.metrics([x for r in base.values() for x in r["functions"].values()]),
                          candidate=report.metrics([x for r in current.values() for x in r["functions"].values()]),
                          before=denominators(inputs, base), after=denominators(inputs, current),
                          verdicts=by_status, strict=checked, changes=changes), indent=1))
    check(not any("investigate" in c["investigation"] for c in changes), "unexplained change")


def targets(expected, raw, *, shape=(8, 12)):
    want = load(expected / "expected.json")
    check((len(want), sum(map(len, want.values()))) == shape, "targets and demos")
    for n, names in want.items():
        rows = comparison(raw, n, names)
        data = load(raw / n / "out/report.json")
        for side, k in (("before", "base"), ("after", "head")):
            check(data[k]["sha256"] == hashlib.sha256((expected / f"{n}.{side}.mir").read_bytes()).hexdigest(), (n, side))
        print(json.dumps(dict(pair=n, verdicts={f: x["function"] for f, x in rows.items()})))


if __name__ == "__main__":
    targets(*map(Path, sys.argv[1:3]))
    historical(*map(Path, sys.argv[3:]))
