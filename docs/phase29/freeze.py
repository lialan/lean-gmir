#!/usr/bin/env python3
"""Check the frozen scope of Phase 2.9: forms.json, captures.json, assets.md, arith-build.json and ledger.json.

    python3 -I docs/phase29/freeze.py [--llvm DIR] [--arith DIR] [--drafts DIR]

Each cited file is read from the Git object of its pinned commit, not from a working tree. The program writes no file.
`--drafts` is a repository with the commit of the merged drafts. With it, the marker list of the ledger must be complete.
Exit 0: all checks pass. Exit 1: a check failed. Exit 2: an input is not available.
"""
import argparse
from collections import Counter
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LLVM = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
ARITH = "30ccaa4bfec9b91752ea7ec1a473c90ba8d68914"
BASE = "c7b6d980c8b2b49da5d8336c82a0f115148454dc"
# The historical stage label is absent from main. Pin the source citations
# separately to the reachable revision containing all cited declarations.
GMIR_SOURCES = "d900a6cc70e74c48dcc86fa75b5e76a9ad73e150"

# The coverage matrix of the assignment.
CORE = """G_FCONSTANT G_FNEG G_FABS G_FCOPYSIGN G_FCMP G_IS_FPCLASS G_FCANONICALIZE G_FADD G_FSUB G_FMUL G_FDIV G_FMA G_FMAD
G_FSQRT""".split()
CONVERSION = "G_FPEXT G_FPTRUNC G_FPTOSI G_FPTOUI G_SITOFP G_UITOFP G_FPTOSI_SAT G_FPTOUI_SAT".split()
EXTREMA = "G_FMINNUM G_FMAXNUM G_FMINNUM_IEEE G_FMAXNUM_IEEE G_FMINIMUM G_FMAXIMUM G_FMINIMUMNUM G_FMAXIMUMNUM".split()
MEMORY = "G_FPEXTLOAD G_FPTRUNCSTORE".split()
GROUPS = {**dict.fromkeys(CORE, "core"), **dict.fromkeys(CONVERSION, "conversion"), **dict.fromkeys(EXTREMA, "extrema"),
          **dict.fromkeys(MEMORY, "memory")}
DEFERRED = "G_FREM G_FMODF G_INTRINSIC_FPTRUNC_ROUND".split()
FORMATS, INTEGERS, LANES = ("f16", "f32", "f64", "bf16"), ("i8", "i16", "i32", "i64"), (1, 2, 3, 4)
EXTEND = [("f32", "f16"), ("f64", "f16"), ("f64", "f32"), ("f32", "bf16"), ("f64", "bf16")]
# The FP operand with the type s16 is the source of these opcodes. For the others it is the result.
FP_SOURCE = {"G_FPEXT", "G_FPTOSI", "G_FPTOUI", "G_FPTOSI_SAT", "G_FPTOUI_SAT", "G_FCMP", "G_IS_FPCLASS", "G_FPEXTLOAD"}
# What each operation reads from the environment: the rounding of the result, the side whose format gives the input mode, the
# side whose format gives the output mode, and the ieee bit. An operation on bits reads nothing.
NEAREST, ZERO = "nearest, ties to even", "toward zero in each environment"
ENVIRONMENT = {
    **dict.fromkeys("G_FCONSTANT G_FNEG G_FABS G_FCOPYSIGN G_IS_FPCLASS".split(), (None, None, None, False)),
    **dict.fromkeys("G_FADD G_FSUB G_FMUL G_FDIV G_FMA G_FSQRT".split(), (NEAREST, "dst", "dst", False)),
    "G_FMAD": (NEAREST + ", after the product and after the sum", "dst", "dst", False),
    "G_FCANONICALIZE": (None, "dst", "dst", False), "G_FCMP": (None, "src", None, False),
    "G_FPEXT": (None, "src", "dst", False), "G_FPEXTLOAD": (None, "src", "dst", False),
    "G_FPTRUNC": (NEAREST, "src", "dst", False), "G_FPTRUNCSTORE": (NEAREST, "src", "dst", False),
    **dict.fromkeys("G_SITOFP G_UITOFP".split(), (NEAREST, None, None, False)),
    **dict.fromkeys("G_FPTOSI G_FPTOUI G_FPTOSI_SAT G_FPTOUI_SAT".split(), (ZERO, None, None, False)),
    **dict.fromkeys("G_FMINNUM G_FMAXNUM G_FMINIMUMNUM G_FMAXIMUMNUM".split(), (None, "dst", "dst", True)),
    **dict.fromkeys("G_FMINNUM_IEEE G_FMAXNUM_IEEE G_FMINIMUM G_FMAXIMUM".split(), (None, "dst", "dst", False))}
DENORMAL = {"ieee": "modeled", "preservesign": "modeled", "positivezero": "modeled", "dynamic": "refused"}
VALUES = {
    "denormal input": DENORMAL, "denormal output": DENORMAL, "float pair": {"absent": "modeled", "present": "modeled"},
    "rounding": {NEAREST: "modeled", "changed or read in the function": "refused"}, "strictfp": {"absent": "modeled", "present": "refused"},
    "ieee": {"true": "modeled", "false": "modeled", "absent": "modeled"},
    "record": {"complete": "modeled"} | dict.fromkeys(("no IR function", "unknown spelling", "two sources that differ", "two sides that differ"),
                                                      "refused")}
# The questions that the sources of the pin leave open, or that have a decision here.
OPEN = {"truncstore-double-round", "bf16-fused", "minnum-zero", "minnum-snan", "extra-nan", "flush-widened", "flush-canonicalize", "flush-minmax"}
CLOSED = {"bf16-basic", "bf16-narrow", "fused-f16-widened"}
KINDS = {"input contract", "operation permission", "poison condition", "ambiguous"}
# The cited rule line must contain the builder call that has the action.
CALLS = dict(legal=r"legalFor|FPTypes", custom=r"customFor", lower=r"lower|FPTypes", split=r"clampMaxNumElements",
             widen=r"widenScalar|minScalar|clampScalar", narrow=r"narrowScalarFor", scalarize=r"scalarize",
             pad=r"moreElementsIf|clampMaxNumElementsStrict")
IDS = [f"29G{n:02}" for n in range(1, 6)] + [f"29{p}{n:02}" for p, last in dict(A=12, B=13, C=15, D=13).items() for n in range(1, last + 1)]
# The cases that the assignment asks for. A stage can add a case. It cannot remove one of these.
REQUIRED = {k: v.split() for k, v in {
    "29G01": "dependencies toolchain arithmetic_build classes owners",
    "29G02": "format_source format_missing width_ambiguous flags_lost flag_change attributes_lost",
    "29G03": "forms origin captures modes environment attributes",
    "29G04": "history references vectors", "29G05": "interface independent reuse",
    "29A01": "f32 f16 bf16 f64", "29A02": "typed untyped", "29A03": "bitcast zero", "29A04": "bridge target", "29A05": "narrow widen set",
    "29A06": "split merge", "29A07": "sign canonicalize math", "29A08": "format f16 bf16", "29A09": "ties near truncation",
    "29A10": "input output separate format_pairs", "29A11": "changed missing two_modes two_sources replay", "29A12": "strict rounding dynamic",
    "29B01": "neg abs copysign", "29B02": "all ordered relation i32", "29B03": "self guarded select", "29B04": "single union negated",
    "29B05": "exact minus_zero plus_zero cancel finite_cancel", "29B06": "one exact rounded zero nan_set limits",
    "29B07": "special exact self defined third", "29B08": "values nan normal negative", "29B09": "reference", "29B10": "fuse split",
    "29B11": "fmad equal different bf16", "29B12": "equal one_nan two_nans snan zeros pairs refinement", "29B13": "both second_use",
    "29C01": "trip reverse", "29C02": "f16 bf16 shared", "29C03": "twice bf16", "29C04": "values truncated limits poison new_poison",
    "29C05": "limits special modular to_sat from_sat half_i64", "29C06": "ties signed negative", "29C07": "bounded guarded unbounded",
    "29C08": "legal result removed beyond", "29C09": "legal poison removed beyond", "29C10": "legal removed beyond bitcast division",
    "29C11": "legal kept removed beyond", "29C12": "legal special flags removed beyond", "29C13": "legal special formats removed beyond",
    "29C14": "ignored removed beyond", "29C15": "fast no_union unknown replay",
    "29D01": "add mul compare_select convert values lane", "29D02": "unselected nan_not_poison flags", "29D03": "shared independent",
    "29D04": "forward reverse typed history", "29D05": "copy", "29D06": "equal wide zext format address environment",
    "29D07": "equal rounding wide masked", "29D08": "joint independent zero", "29D09": "f16 bf16 samples", "29D10": "reference",
    "29D11": "combiner legalizer mutant other_target replay", "29D12": "format source arithmetic nan rounding flags target layout address",
    "29D13": "regression cost trust"}.items()}
STATUS = {"PASS", "FAIL", "BLOCKED", "NOT RUN", "VERSION-INAPPLICABLE"}
LEAN = re.compile(r"`(thm|def) (arith|gmir) ([\w/]+\.lean):(\d+) ([^\s`]+)`")
MARK = re.compile(r"WAITS FOR (?:a source, )?(29G|a source|2\.\d(?: [A-D]\d?)?|27 C)")


class Repo:
    """Read-only access to one commit."""

    def __init__(self, path, commit):
        self.path, self.commit, self.cache = str(path), commit, {}
        self.git("cat-file", "-e", commit + "^{commit}")

    def git(self, *args):
        run = subprocess.run(["git", "--no-optional-locks", "-C", self.path, *args], capture_output=True)
        if run.returncode:
            raise OSError(f"git -C {self.path} {' '.join(args)}: {run.stderr.decode(errors='replace').strip()}")
        return run.stdout

    def lines(self, name):
        """The lines of a file, or [] if the commit does not have it."""
        if name not in self.cache:
            try:
                self.cache[name] = self.git("cat-file", "blob", f"{self.commit}:{name}").decode().splitlines()
            except OSError:
                self.cache[name] = []
        return self.cache[name]

    def blob(self, name):
        try:
            return self.git("rev-parse", f"{self.commit}:{name}").decode().strip()
        except OSError:
            return None


def required(name):
    """Type pairs (result, source) and lane counts that must have a status."""
    lanes = (1,) if name == "G_FCONSTANT" or GROUPS[name] == "memory" else LANES
    if name in ("G_FPEXT", "G_FPEXTLOAD"):
        pairs = EXTEND
    elif name in ("G_FPTRUNC", "G_FPTRUNCSTORE"):
        pairs = [(b, a) for a, b in EXTEND]
    elif name == "G_FCOPYSIGN":
        # GenericOpcodes.td:898: the sign operand has the type type1, and the result has type0.
        pairs = list(itertools.product(FORMATS, FORMATS))
    elif name.startswith("G_FPTO"):
        pairs = list(itertools.product(INTEGERS, FORMATS))
    elif name in ("G_SITOFP", "G_UITOFP"):
        pairs = list(itertools.product(FORMATS, INTEGERS))
    elif name == "G_FCMP":
        # AMDGPULegalizerInfo.cpp:1387: an i32 result is legal for f16 and f32. The vector forms become scalar.
        pairs = [("i1", x) for x in FORMATS] + [("i32", "f16"), ("i32", "f32")]
    else:
        pairs = [("i1", x) for x in FORMATS] if name == "G_IS_FPCLASS" else [(x, None) for x in FORMATS]
    return {(*pair, n) for pair in pairs for n in lanes}


def citations(node, where="forms"):
    """Yield each object that cites a line of LLVM. One of the three keys is sufficient, so an incomplete citation is an error."""
    if isinstance(node, dict):
        if {"file", "line", "text"} & set(node) and "lines" not in node:
            yield where, node
        for key, value in node.items():
            if key not in ("files", "lines"):
                yield from citations(value, f"{where}.{key}")
    elif isinstance(node, list):
        for n, value in enumerate(node):
            yield from citations(value, f"{where}[{n}]")


def check_citations(doc, repo):
    for name, blob in doc["files"].items():
        if repo.blob(name) != blob:
            yield f"{name}: the pin has not the blob {blob}"
    for where, cite in citations(doc):
        file, line, text = (cite.get(k) for k in ("file", "line", "text"))
        if not (isinstance(file, str) and type(line) is int and isinstance(text, str) and text):
            yield f"{where}: a citation needs file, line and text"
        elif file not in doc["files"]:
            yield f"{where}: {file} is not in the file table"
        elif not 1 <= line <= len(source := repo.lines(file)) or source[line - 1].strip() != text:
            yield f"{where}: {file}:{line} does not contain the cited text"
    source = repo.lines(doc["rules"]["file"])
    for number, text in doc["rules"]["lines"].items():
        if not number.isdigit() or not 1 <= int(number) <= len(source) or source[int(number) - 1].strip() != text:
            yield f"rules: line {number} does not contain the cited text"
    for name, op in doc["opcodes"].items():
        yield from (f"{name}: test {x} is not in the file table" for x in op["tests"] if x not in doc["files"])


def check_actions(label, form, doc):
    """Each subtarget must match one action, and `legalizes` must agree with the ends."""
    rules, terms = doc["featureImplications"], set()
    for action in form["actions"]:
        kind, line = action["action"], str(action.get("rule"))
        if kind not in doc["actionMeaning"] or action["end"] not in doc["endMeaning"]:
            yield f"{label}: unknown action or end"
        elif kind == "unsupported":
            if "rule" in action or action["end"] != "unsupported":
                yield f"{label}: an unsupported action has no rule and no other end"
        elif not re.search(CALLS[kind], doc["rules"]["lines"].get(line, "")):
            yield f"{label}: rule {line} does not have the action {kind}"
        terms |= {t.lstrip("!") for t in action["when"].split(" && ") if t != "always"}
    yield from (f"{label}: unknown predicate {t}" for t in sorted(terms - set(doc["predicates"])))
    while more := {x for t in terms for x in rules.get(t, {}).get("implies", [])} - terms:
        terms |= more
    order = sorted(terms)
    for values in itertools.product((False, True), repeat=len(order)):
        has = dict(zip(order, values))
        if any(has[t] and not all(has[x] for x in rules.get(t, {}).get("implies", [])) for t in order):
            continue
        hits = [a for a in form["actions"] if a["when"] == "always" or
                all(has[t.lstrip("!")] != t.startswith("!") for t in a["when"].split(" && "))]
        if len(hits) != 1:
            yield f"{label}: {len(hits)} actions match the features {[t for t in order if has[t]]}"
            break
    if "origin" in form and form["legalizes"] != ("complete" in {a["end"] for a in form["actions"]}):
        yield f"{label}: legalizes does not agree with the ends"


def check_environment(name, op, doc):
    """The use of the environment, and the pair of denormal_fpenv for each pair of types."""
    use = op["environment"]
    rounding, read, write, ieee = ENVIRONMENT[name]
    if {k: use.get(k, "missing") for k in ("rounding", "input", "output", "ieee")} != dict(rounding=rounding, input=read, output=write, ieee=ieee):
        yield f"{name}: the environment is not complete, expected {ENVIRONMENT[name]}"
    want = {}
    for form in op["forms"]:
        if "origin" in form:
            types = {"dst": form["dst"], "src": form.get("src") or form["dst"]}
            want["<-".join(x for x in (form["dst"], form.get("src")) if x)] = {
                k: None if side is None else "float" if types[side] == "f32" else "base" for k, side in (("input", read), ("output", write))}
    if use.get("modes") != want:
        yield f"{name}: the denormal modes of the type pairs differ from the formats"


def check_forms(doc):
    ops = doc["opcodes"]
    if doc["llvm"]["revision"] != LLVM or doc["stageBase"] != BASE:
        yield "forms.json: wrong revision"
    yield from (f"{x}: the matrix and the file differ" for x in sorted(set(GROUPS) ^ set(ops)))
    yield from (f"{x}: expected a deferred entry" for x in DEFERRED if doc["deferredOpcodes"].get(x, {}).get("status") != "deferred")
    for name in sorted(set(ops) & set(GROUPS)):
        op, seen, untyped = ops[name], {}, set()
        if op["group"] != GROUPS[name] or not re.match(rf"def {name}\b", op["definition"].get("text", "")):
            yield f"{name}: wrong group or definition"
        yield from (f"{name}: flag {x} has no class" for x in op["flags"]["accepted"] if x not in doc["flagClasses"])
        for form in op["forms"]:
            key = (form["dst"], form.get("src"), form["lanes"])
            label = f"{name} {key}"
            if key in seen:
                yield f"{label}: duplicate form"
            seen[key] = form["status"]
            if form["status"] not in doc["statusRule"] or not form["reason"]:
                yield f"{label}: needs a known status and a reason"
            if "s16" in key:
                untyped |= {side for side in ("dst", "src") if form.get(side) == "s16"}
                if form["status"] != "ambiguous":
                    yield f"{label}: s16 does not identify a format"
            elif form["actions"]:
                yield from check_actions(label, form, doc)
            elif not form.get("evidence") or (form["status"] == "mandatory") != (GROUPS[name] == "memory"):
                yield f"{label}: needs an action, or evidence for another status"
            # The end in the legalizer is no reason to leave a form out. An excluded form has no origin in LLVM IR.
            if key in required(name) and not (form.get("origin") in doc["originMeaning"] and type(form.get("legalizes")) is bool):
                yield f"{label}: needs an origin and legalizes"
            if form["status"] == "version-inapplicable" and not (
                    form.get("evidence") and form.get("origin") != "ir-translator" and not form.get("legalizes")):
                yield f"{label}: this form is legal and can occur, so it is mandatory"
        for key in sorted(required(name), key=str):
            if seen.get(key) not in ("mandatory", "version-inapplicable"):
                yield f"{name}: {key} is in the matrix and has the status {seen.get(key)}"
        if untyped != ({"dst", "src"} if name == "G_FCOPYSIGN" else {"src" if name in FP_SOURCE else "dst"}):
            yield f"{name}: the s16 case is on the wrong operand"
        yield from check_environment(name, op, doc)
    values = doc["environmentValues"]
    if {k: v["values"] for k, v in values.items()} != VALUES or not all(v["evidence"] and v["rule"] for v in values.values()):
        yield "forms.json: environmentValues is not complete"
    for name, entry in [*doc["flagClasses"].items(), *((e["name"], e) for e in doc["environment"])]:
        if entry["kind"] not in KINDS or not entry["evidence"]:
            yield f"{name}: needs a known kind and evidence"
    if sorted(p["id"] for p in doc["openPoints"] if p["decision"].startswith("OPEN. ")) != sorted(OPEN) or \
            {p["id"] for p in doc["openPoints"]} != OPEN | CLOSED:
        yield "forms.json: the open points differ"
    for point in doc["openPoints"]:
        if not point["sources"] or not point["decision"].startswith(("OPEN. ", "Closed: ")):
            yield f"{point['id']}: needs sources and a decision"


def check_captures(doc, forms):
    """The recorded answers of the compiler must agree with the frozen ends."""
    sys.path.insert(0, str(ROOT / "tests"))
    import float_captures as fc
    letters, rows = {v: k for k, v in doc["letters"].items()}, list(fc.forms(forms))
    if doc["subtargets"] != list(fc.CPUS) or set(doc["answers"]) != {n for n, _, _ in rows}:
        yield "captures.json: other subtargets or forms than forms.json"
        return
    if len(letters) != 4:
        yield "captures.json: unknown letters"
    for name, _, form in rows:
        for cpu, got in zip(fc.CPUS, doc["answers"][name], strict=True):
            if not fc.agrees(fc.expected(form, fc.CPUS[cpu]), doc["letters"][got]):
                yield f"{name}: {cpu} answers {doc['letters'][got]}, expected {fc.expected(form, fc.CPUS[cpu])}"
    if [m[:4] for m in doc["modes"]] != [list(m[:4]) for m in fc.MODES] or [m[4] for m in doc["modes"]] != [m[4] for m in fc.MODES]:
        yield "captures.json: the modes differ"
    if doc["attributes"] != [[a, list(off)] for a, off in fc.ATTRIBUTES]:
        yield "captures.json: the printed modes differ"


def check_sources(doc, repo):
    """The compiler of the captures is not the pin, so each source with a difference needs a reason."""
    for name, row in doc["compiler"]["sources"].items():
        if repo.blob(name) != row["pin"] or repo.git("rev-parse", f"{doc['compiler']['revision']}:{name}").decode().strip() != row["pin"] and (
                row["same"] or not row.get("difference")):
            yield f"captures.json: {name}: wrong blob, or a difference without a reason"


def check_assets(text, build, repos):
    found = LEAN.findall(text)
    if len(found) != len(re.findall(r"`(?:thm|def) (?:arith|gmir)", text)):
        yield "assets.md: a citation has a wrong form"
    for kind, repo, path, line, name in found:
        source = repos[repo].lines(path)
        words = "theorem|lemma" if kind == "thm" else "def|abbrev|structure|inductive"
        here = source[int(line) - 1] if 1 <= int(line) <= len(source) else ""
        if not re.search(rf"^(?:@\[\w+\] )?(?:private )?(?:{words}) {re.escape(name)}(?=[\s:({{]|$)", here):
            yield f"assets.md: {repo} {path}:{line} does not declare {kind} {name}"
    if (build["commit"], build["build"]["exit"], build["build"]["sorryWarnings"], build["audit"]["exit"]) != (ARITH, 0, 0, 0):
        yield "arith-build.json: another commit, a failed build or a failed audit"
    audited = {(x["kind"], x["module"], n) for n, x in build["audit"]["declarations"].items() if x["axioms"] is not None}
    for kind, repo, path, _, name in found:
        module = path.removesuffix(".lean").replace("/", ".")
        if repo == "arith" and not any(k == kind and m == module and n.endswith("." + name) for k, m, n in audited):
            yield f"arith-build.json: no audit of {module} {name}. Run arith_build.py again"
    for name, run in build["references"].items():
        if run["exit"] or run["generatorExit"] or " 0 mismatches" not in run["last"][0]:
            yield f"arith-build.json: the reference {name} does not agree"


def check_ledger(doc):
    items, stages = doc["items"], doc["stages"]
    if doc["stageBase"] != BASE:
        yield "ledger.json: wrong stage base"
    if list(items) != IDS:
        yield f"ledger.json: the IDs differ from the assignment: {sorted(set(IDS) ^ set(items))}"
    for name, item in ((n, i) for n, i in items.items() if n in REQUIRED):
        if item["stage"] not in stages or not item["cases"]:
            yield f"{name}: needs a stage and cases"
        yield from (f"{name}.{c}: this case of the assignment is missing" for c in REQUIRED[name] if c not in item["cases"])
        for case, row in item["cases"].items():
            waits = row["status"].startswith("WAITS FOR ")
            if not row["expected"] or not set(row["kind"].split()) <= set("TPRGI") or not (waits or row["status"] in STATUS):
                yield f"{name}.{case}: needs an expected result, a kind and a known status"
            if row["status"] == "PASS" and not row["evidence"] or waits and row.get("closes") not in stages:
                yield f"{name}.{case}: PASS needs evidence, and WAITS FOR needs the stage that closes it"
            for x in row["evidence"]:
                m = re.fullmatch(r"(test_\w+)((?:\.\w+){0,2})", x)
                file = ROOT / "tests" / f"{m[1]}.py" if m else ROOT / x.split()[0]
                if not file.is_file() or m and not all(re.search(rf"^ *(?:class|def) {p}\b", file.read_text(), re.M) for p in m[2].split(".")[1:]):
                    yield f"{name}.{case}: the evidence {x} does not exist"
    cases = {f"{n}.{c}" for n, i in items.items() for c in i["cases"]}
    for x in [v[0] for v in doc["vectors"]] + [c for d in doc["demonstrations"] for c in d["cases"]]:
        if x not in cases:
            yield f"ledger.json: {x} is no case"
    memory = doc["memoryInterface"]
    if sorted(memory["independent"] + memory["dependent"] + ["29D11", "29D12", "29D13"]) != sorted(x for x in IDS if "G" not in x):
        yield "ledger.json: memoryInterface does not name each item once"
    for row in doc["waits"]:
        if not row["places"] or not row["state"] or row["closes"] not in stages and "not a part of this phase" not in row["closes"]:
            yield f"ledger.json: {row['marker']} needs places and the stage that closes it"


def check_drafts(doc, repo):
    """Each marker of the draft commit is in the ledger: the file, the line and the text, as many times as it occurs."""
    found = Counter()
    for row in repo.git("grep", "-n", "-I", "-F", "WAITS FOR", repo.commit).decode().splitlines():
        name, number, line = row.split(":", 3)[1:]
        if Path(name).suffix in (".md", ".py", ".lean", ".json", ".csv") and name != "docs/verification-scope.md":
            found.update((f"{name}:{number}", m[0]) for m in MARK.finditer(line))
    listed = Counter((place, row["marker"]) for row in doc["waits"] for place in row["places"])
    if found != listed:
        yield f"ledger.json: the markers differ from the drafts: {sorted((found - listed) + (listed - found))}"


def load():
    return {n: json.loads((HERE / f"{n}.json").read_text()) for n in ("forms", "captures", "arith-build", "ledger")} | {
        "assets": (HERE / "assets.md").read_text()}


def problems(docs, llvm, arith, gmir, drafts=None):
    """All failed checks. A test can give changed documents."""
    out = [*check_forms(docs["forms"]), *check_citations(docs["forms"], llvm), *check_captures(docs["captures"], docs["forms"]),
           *check_sources(docs["captures"], llvm), *check_assets(docs["assets"], docs["arith-build"], dict(arith=arith, gmir=gmir)),
           *check_ledger(docs["ledger"])]
    for name in docs["forms"]["llvm"]["pinnedBy"]:
        if LLVM not in "\n".join(gmir.lines(name)):
            out.append(f"{name}: does not contain the LLVM revision")
    return out + (list(check_drafts(docs["ledger"], drafts)) if drafts else [])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--llvm", type=Path, default="/home/nod/llvm-project")
    ap.add_argument("--arith", type=Path, default="/home/nod/lean-migration-4.37.0/lean-rj-arith")
    ap.add_argument("--drafts", type=Path, help="a repository with the draft commit of ledger.json")
    a = ap.parse_args()
    try:
        docs = load()
        drafts = a.drafts and Repo(a.drafts, docs["ledger"]["drafts"]["commit"])
        found = problems(docs, Repo(a.llvm, LLVM), Repo(a.arith, ARITH), Repo(ROOT, GMIR_SOURCES), drafts)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"freeze.py: input error: {type(error).__name__}: {error}", file=sys.stderr)
        return 2
    for x in found:
        print("FAIL", x, file=sys.stderr)
    rows = [f["status"] for op in docs["forms"]["opcodes"].values() for f in op["forms"]]
    print(f"opcodes {len(docs['forms']['opcodes'])}, forms {len(rows)}, mandatory {rows.count('mandatory')}, "
          f"captures {sum(map(len, docs['captures']['answers'].values()))}, IDs {len(docs['ledger']['items'])}, errors {len(found)}")
    return int(bool(found))


if __name__ == "__main__":
    sys.exit(main())
