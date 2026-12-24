#!/usr/bin/env python3
"""F1 of Phase 2.7: the evidence of each form of the inventory docs/phase26/coverage.json, and the tracker issues (27D09, 27D12).

    form_evidence.py record BATCHES ACCOUNT..     write `f1` of the inventory from the outputs of the batches and the accounts
    form_evidence.py check BATCHES ACCOUNT..      compare a new run with `f1`
    form_evidence.py export                       print one JSON row for each form and each issue, for a tracker
    form_evidence.py trace ISSUE                  print the way from an issue to its cases, theorems and tests

BATCHES has a/, b/ and c/, each with `in`, `out` and `read` of batch_a.py, batch_b.py and batch_c.py. Each ACCOUNT is the output of
docs/phase27/workloads.py for one corpus, and its file name is the name of the corpus.

Nobody writes a state by hand. A case belongs to a form if the MIR text of the case has the form (form_index.py). The result of a case is
the one that the batch reader took from the output of the product, after strict replay accepted it. ISSUES has the only human text:
the scope of an issue, what is open, and the recommendation. `faults` refuses a recommendation to close without the evidence.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

import form_index

ROOT = Path(__file__).resolve().parents[1]
BATCHES = "abc"
CLAIMS = ("PROVED", "REFUTED")
# The cases of these IDs are about poison, exceptional operands, undefined behavior or a free choice.
DEFINEDNESS = "27A07 27A10 27A15 27A16 27B03 27B06 27B10 27B15 27C01 27C03 27C06 27C09 27C11 27C12 27C13 27C14 27C15".split()
# The first of these without evidence is the first failing stage of a form.
STAGES = dict(parsing="The function reader accepts a probe or a case of the form.", modeling="The function model has the form: a function result, or a result for a region.",
              definedness="A decided case of an ID about poison, exceptional operands or choices has the form.",
              evaluation="A refutation has an input, and Lean and an interpreter of the tests evaluated both sides.",
              composition="A function theorem composes a function with the form.", proof="A function proof has the form.",
              refutation="A function refutation has the form.", replay="Strict replay accepted each claim above.",
              corpus="A changed function of a real compiler output has the form, and it has a claim.")
ISSUES = dict(
    A01=dict(title="Contextual integer assertions and the constant barrier", forms=r"S\.ASSERT_\w+(\.int)?|S\.BARRIER", ids="27A01-27A18 27B15",
             open="G_ASSERT_ALIGN on a pointer needs the pointer model. Phase 2.8 (28A) has its records in `memory`.",
             recommendation="Close the integer part. Keep the part with pointers open or split it."),
    I03=dict(title="Dynamic fields, bit insertion, fixed point", forms=r"S\.(BFX|EXTRACT|INSERT|MULFIX|DIVFIX|MULFIXSAT|DIVFIXSAT)", ids="27B02-27B07",
             open="A field or a scale without a proof of its range has no result in the pin, so it has no claim.", recommendation="Close."),
    V01=dict(title="Fixed-length integer vectors", forms=r"V\..*", ids="27C01-27C20",
             open="Scalable vectors, vectors of pointers and floating-point lanes. A byte order other than little-endian is refused.",
             recommendation="Close for fixed-length integer vectors. Keep DEF.SCALABLE open."),
    X02=dict(title="The pin, the upstream difference and G_ORC_B", forms=r"INAPP\..*", ids="",
             open="None. `upstream` and `outsideUniverse` have the records: G_SMULL and G_UMULL are not in the pin, and G_ORC_B is no generic opcode there.",
             recommendation="Close. test_forms.Pinned checks the LLVM revision."),
    D01=dict(title="Memory", forms=r"DEF\.(MEMORY|ATOMIC|ADDRESS).*", ids="", open="Phase 2.8 owns it.", recommendation="Keep open."),
    D02=dict(title="Memory in historical combines", forms=r"DEF\.MEMORY.*", ids="", open="Phase 2.8 owns it.", recommendation="Keep open."),
    F01=dict(title="Floating point", forms=r"DEF\.FP.*|PRES\.FP.*", ids="",
             open="29D04 retains the ambiguous s16 refusal. See docs/phase29/acceptance.md for both typed directions.",
             recommendation="Check the historical capture and strict replay in 29D04 before closing the typed case."),
    X01=dict(title="Other effects and target instructions", forms=r"PRES\.INTRINSIC.*|DEF\.(TRAP|CONTROL|EFFECT).*", ids="",
             open="No stage of this phase has it.", recommendation="Keep open."))


def acceptance_ids(text):
    """`27A01-27A03 27B15` as a list."""
    out = []
    for part in text.split():
        first, _, last = part.partition("-")
        out += [f"{first[:3]}{k:02}" for k in range(int(first[3:]), int((last or first)[3:]) + 1)]
    return out


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


class Texts:
    """The two bodies of a case, from the files that the product read or, for a real pass, from its capture."""

    def __init__(self, folder):
        self.folder, self.known = folder, {}
        self.jobs, self.places = (json.loads((folder / "in" / n).read_text()) for n in ("jobs.json", "cases.json"))

    def functions(self, path):
        if path not in self.known:
            self.known[path] = form_index.functions(path.read_text()) if path.is_file() else {}
        return self.known[path]

    def of(self, case):
        job, at = self.places[case]
        kind, inputs, name = self.jobs[job]["command"][0], self.folder / "in" / job, str(at)
        if kind == "diff":
            files = [inputs / f"{s}.mir" for s in ("before", "after")]
        elif kind == "offline" and name.startswith("base.after_refines_base.before:"):
            files, name = [inputs / f"base.{s}.mir" for s in ("before", "after")], name.partition(":")[2]
        elif kind == "pass":
            run, _, name = name.partition(":functions:")
            files = [self.folder / "out" / job / "out" / f"{run}-{s}.mir" for s in ("base", "head")]
        else:
            return None
        sides = [self.functions(f).get(name) for f in files]
        return sides if all(sides) else None


def batch(folder, which, index):
    """Yield (case, its row, its forms, the size and the digests of its two bodies) of one batch."""
    rows, texts = json.loads((folder / which / "read/cases.json").read_text()), Texts(folder / which)
    for case, row in rows.items():
        sides = texts.of(case)
        if sides is None:
            yield case, row, None, 0, None
        else:
            yield case, row, index.scope(*sides)[2].keys(), sum(len(x.splitlines()) for x in sides), [*map(sha, sides)]


def numbered(records=ROOT / "docs/phase27"):
    """{case: its acceptance IDs}, {ID: its state} from the three records."""
    of, states = {}, {}
    for which in BATCHES:
        doc = json.loads((records / f"batch-{which}.json").read_text())
        for number, row in doc["ledger"].items():
            states[number] = row["state"]
            for case in row["cases"]:
                of.setdefault((which, case), []).append(number)
    return of, states


def measure(doc, folder, accounts, records=ROOT / "docs/phase27"):
    """`f1` of the inventory."""
    index, (ids, states) = form_index.Index(doc), numbered(records)
    forms = {f["id"]: dict(cases=Counter(), acceptance=set(), definedness=0, evaluated=0, corpus=Counter(), best={}) for f in doc["forms"]}
    absent, total = [], Counter()
    for which in BATCHES:
        for case, row, used, size, digests in batch(folder, which, index):
            total[row["status"]] += 1
            if used is None:
                if row["status"] in CLAIMS:
                    absent.append(f"{which}:{case}")
                continue
            for name in used:
                own, status = forms[name], row["status"]
                own["cases"][status if status in CLAIMS else "NO CLAIM"] += 1
                if status not in CLAIMS:
                    continue
                own["acceptance"] |= {*ids[which, case]}
                own["definedness"] += bool({*ids[which, case]} & {*DEFINEDNESS})
                own["evaluated"] += status == "REFUTED" and row["inputs"] is not None
                if status not in own["best"] or (size, case) < own["best"][status][0]:
                    found = dict(batch=which.upper(), case=case, acceptance=ids[which, case], expected=row["expected"], observed=status,
                                 theorem=row["theorem"], bodies=digests)
                    own["best"][status] = (size, case), found | (dict(inputs=row["inputs"]) if status == "REFUTED" and row["inputs"] is not None else {})
    for account in accounts.values():
        for name, row in account["forms"].items():
            forms[name]["corpus"].update(row)
    out = {}
    for f in doc["forms"]:
        own, probes = forms[f["id"]], f.get("now", {}).values()
        given = [row["function"].partition(" ")[0] for row in probes if "function" in row]
        read = [x for x in given if x not in ("UNSUPPORTED", "INVALID_INPUT")]
        cases, corpus = own["cases"], own["corpus"]
        claims = cases["PROVED"] + cases["REFUTED"]
        has = dict(parsing=bool(read or claims), modeling=bool(read or claims), definedness=own["definedness"] > 0, evaluation=own["evaluated"] > 0,
                   composition=cases["PROVED"] > 0, proof=cases["PROVED"] > 0, refutation=cases["REFUTED"] > 0, replay=claims > 0,
                   corpus=corpus["PROVED"] + corpus["REFUTED"] > 0)
        row = dict(stages=has, firstWithoutEvidence=next((k for k in STAGES if not has[k]), None), cases=dict(sorted(cases.items())),
                   corpus=dict(sorted(corpus.items())), acceptance=sorted(own["acceptance"]),
                   issues=[n for n, x in ISSUES.items() if re.fullmatch(x["forms"], f["id"])],
                   evidence={k: v[1] for k, v in sorted(own["best"].items())})
        why = sorted({row["function"].partition(" ")[2].strip("()") for row in probes if row.get("function", "").startswith("UNSUPPORTED")} - {""})
        out[f["id"]] = row | (dict(unsupported=why) if why else {})
    wanted = {n for f in doc["forms"] if f["classification"] == "mandatory" for n in f["acceptance"]}
    # An ID about refusals or about an independent comparison has no claim, and the inventory names its forms.
    named = {n for f in doc["forms"] for n in [*f["acceptance"], *out[f["id"]]["acceptance"]]}
    issues = {}
    for name, x in ISSUES.items():
        own = [f for f in doc["forms"] if re.fullmatch(x["forms"], f["id"])]
        numbers = acceptance_ids(x["ids"])
        issues[name] = dict(human={k: x[k] for k in ("title", "open", "recommendation")}, measured=dict(
            forms=[f["id"] for f in own], acceptance={n: states.get(n) for n in numbers},
            formsWithProof=sum(out[f["id"]]["stages"]["proof"] for f in own), formsWithRefutation=sum(out[f["id"]]["stages"]["refutation"] for f in own)))
    return dict(
        comment="F1, the result of Phase 2.7. tests/form_evidence.py writes it from the outputs of the product. `measured` and the classes stay F0. "
                "`human` is the opinion of a reviewer, and it changes no state.",
        stages=STAGES, totals=dict(sorted(total.items())), forms=out, issues=issues, casesWithoutText=sorted(absent),
        unmatched=dict(acceptanceWithoutLedger=sorted(wanted - states.keys()),
                       ledgerWithoutForm=sorted(states.keys() - named),
                       issuesWithoutForm=[n for n, x in issues.items() if not x["measured"]["forms"]]),
        corpora={n: {k: v for k, v in x.items() if k != "forms"} for n, x in accounts.items()})


def faults(doc, records=ROOT / "docs/phase27"):
    """What is wrong in the inventory itself. An issue cannot close because an instruction can be read."""
    f1, wrong = doc["f1"], []
    states = numbered(records)[1]
    for f in doc["forms"]:
        row = f1["forms"].get(f["id"])
        if row is None:
            wrong.append(f"{f['id']}: no evidence row")
            continue
        if f["classification"] == "mandatory":
            wrong += [f"{f['id']}: mandatory, and no {k}" for k in ("proof", "refutation", "replay") if not row["stages"][k]]
        if f["classification"] in ("ambiguous", "deferred", "version-inapplicable") and row["firstWithoutEvidence"] is None:
            wrong.append(f"{f['id']}: {f['classification']}, and it has all evidence")
        for status, x in row["evidence"].items():
            if x["observed"] != status or not x["theorem"] or not x["acceptance"] or any(states[n] != "PASS" for n in x["acceptance"]):
                wrong.append(f"{f['id']}: the {status} example has no accepted case")
    for name, x in f1["issues"].items():
        forms = [f for f in doc["forms"] if f["id"] in x["measured"]["forms"] and f["classification"] == "mandatory"]
        if x["measured"]["acceptance"] != {n: states.get(n) for n in x["measured"]["acceptance"]}:
            wrong.append(f"{name}: the states are not those of the ledger")
        if x["human"]["recommendation"].startswith("Close") and not x["measured"]["acceptance"] and \
                any(f["classification"] != "version-inapplicable" for f in doc["forms"] if f["id"] in x["measured"]["forms"]):
            wrong.append(f"{name}: a recommendation to close without evidence")
        if x["human"]["recommendation"].startswith("Close") and x["measured"]["acceptance"]:
            wrong += [f"{name}: a recommendation to close, and {n} is {s}" for n, s in x["measured"]["acceptance"].items() if s != "PASS"]
            wrong += [f"{name}: a recommendation to close, and {f['id']} has no proof" for f in forms
                      if not f1["forms"].get(f["id"], dict(stages=dict(proof=False)))["stages"]["proof"]]
    return wrong + [f"unmatched {k}: {v}" for k, v in f1["unmatched"].items() if v] + [f"no text: {x}" for x in f1["casesWithoutText"]]


def differences(a, b, at=""):
    if isinstance(a, dict) and isinstance(b, dict):
        for k in sorted(a.keys() | b.keys()):
            yield from differences(a.get(k), b.get(k), f"{at}/{k}")
    elif a != b:
        yield f"{at}: the inventory has {str(a)[:200]}, this run has {str(b)[:200]}"


def rows(doc):
    """The rows for a tracker. They repeat the inventory and add no state."""
    for f in doc["forms"]:
        yield dict(kind="form", id=f["id"], opcodes=f["opcodes"], classification=f["classification"], types=f.get("types"), flags=f.get("flags"),
                   semantics=f.get("result"), sources=f.get("evidence"), modelPin=doc["modelPin"], reason=f.get("reason"), **doc["f1"]["forms"][f["id"]])
    for name, x in doc["f1"]["issues"].items():
        yield dict(kind="issue", id=name, **x)


def trace(doc, issue):
    f1 = doc["f1"]
    x = f1["issues"][issue]
    yield f"{issue}: {x['human']['title']}. {x['human']['recommendation']} Open: {x['human']['open']}"
    yield "acceptance: " + (", ".join(f"{n} {s}" for n, s in x["measured"]["acceptance"].items()) or "none")
    for name in x["measured"]["forms"]:
        row = f1["forms"][name]
        yield f"{name}: cases {row['cases']}, corpus {row['corpus']}, first stage without evidence: {row['firstWithoutEvidence']}"
        for status, e in row["evidence"].items():
            yield f"  {status}: batch {e['batch']}, case {e['case']}, {', '.join(e['acceptance'])}, {e['theorem']}"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    for name in ("record", "check"):
        p = sub.add_parser(name)
        p.add_argument("batches", type=Path)
        p.add_argument("accounts", type=Path, nargs="+")
    sub.add_parser("export")
    sub.add_parser("trace").add_argument("issue", choices=ISSUES)
    args = ap.parse_args()
    doc = json.loads(form_index.INVENTORY.read_text())
    if args.command == "export":
        for row in rows(doc):
            print(json.dumps(row))
        return 0
    if args.command == "trace":
        print(*trace(doc, args.issue), sep="\n")
        return 0
    found = json.loads(json.dumps(measure(doc, args.batches, {p.stem: json.loads(p.read_text()) for p in args.accounts})))
    wrong = faults(dict(doc, f1=found))
    if args.command == "check":
        wrong += differences(doc.get("f1"), found)
    elif not wrong:
        doc["f1"] = found
        form_index.write(doc)
    print(*wrong[:60], f"{len(found['forms'])} forms, {sum(found['totals'].values())} cases, {len(wrong)} faults", sep="\n")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
