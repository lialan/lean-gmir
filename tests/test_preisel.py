"""Pre-ISel verification input freeze and accounting controls. CI measures the product separately."""
from collections import Counter
import csv
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

import region_fixtures as fx

sys.path.insert(0, str(fx.ROOT / "docs/pre-isel"))
import benchmark
import diagnosis
import preisel
from docs.phase27 import workloads as integer
from docs.phase28 import workloads as memory

FROZEN = "7a10a2e6425e1c020d96999c5ce18ae2597814d2f40e7e19f3a2472f90700d75"


@fx.real_library_check
class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger, cls.rows = preisel.load()
        cls.doc = preisel.unpack(preisel.HERE / "captures.json.xz")

    def test_freeze(self):
        self.assertEqual(preisel.sha((preisel.HERE / "coverage.json").read_bytes()), FROZEN)
        self.assertEqual(self.ledger["functions"], len(self.rows))
        self.assertEqual(self.doc["compiler"], self.ledger["compiler"])
        self.assertEqual(self.ledger["llvm"], preisel.capture.PIN)
        self.assertEqual(self.ledger["target"], preisel.TARGET)
        self.assertEqual(self.doc["sources"]["docs/pre-isel/kernels.ll"], (preisel.HERE / "kernels.ll").read_text())
        self.assertEqual(list(preisel.requests(self.doc["sources"])), [(x["path"], x["stage"]) for x in self.doc["records"]])
        for actual, frozen in zip(preisel.inventory(self.doc), self.rows, strict=True):
            if actual["id"] in self.ledger["retained"]:
                actual["expected"] = self.ledger["retained"][actual["id"]]
            self.assertEqual(actual, frozen, frozen["id"])
        keys = [key for part in range(benchmark.SHARDS) for key in benchmark.partition(self.rows, part)]
        self.assertCountEqual(keys, map(str, range(len(self.rows))))

    def test_pinned_run_inventory(self):
        # Count the pinned lit spellings independently of the capture parser and its allowlist.
        boundary = "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize"
        counts = {
            "amdgpu-global-isel-divergence-lowering": (5, 29),
            "amdgpu-postlegalizer-combiner": (35, 327),
            "amdgpu-prelegalizer-combiner": (35, 408),
            "amdgpu-reg-bank-legalize": (3, 38),
            "amdgpu-reg-bank-select": (1, 17),
            boundary: (160, 1189),
            "amdgpu-regbank-combiner": (14, 136),
            "legalizer": (195, 2911),
            "legalizer,amdgpu-prelegalizer-combiner": (1, 2),
            "localizer": (1, 1),
            "reg-bank-select": (20, 226),
        }
        files, functions, quotes = [], [], Counter()
        sources = {p: t for p, t in self.doc["sources"].items() if p.endswith(".mir")}
        self.assertEqual(len(sources), 686)
        for path, text in sources.items():
            args = set(re.findall(r"^# RUN: .*?-run-pass(?:=|\s+)(\S+)", text, re.M))
            quotes.update(arg[0] if arg != boundary else "" for arg in args if arg.strip("'\"") == boundary)
            for stage in {arg.strip("'\"") for arg in args} & counts.keys():
                files.append((stage, path))
                functions.extend((stage, path, name) for name in re.findall(r"^name:\s+(\S+)", text, re.M))
        self.assertEqual(quotes, {"": 17, "'": 83, '"': 60})
        nf, nn = Counter(s for s, _ in files), Counter(s for s, _, _ in functions)
        self.assertEqual({s: (nf[s], nn[s]) for s in counts}, counts)
        self.assertCountEqual(files, [(r["stage"], r["path"]) for r in self.doc["records"] if r["path"].endswith(".mir")])
        self.assertCountEqual(functions, [(r["stage"], r["source"], r["function"]) for r in self.rows
                                          if r["population"] == "llvm"])

    def test_compiler_boundaries(self):
        llc = os.environ["GMIR_LLC"]
        current = preisel.capture.toolchain(llc, os.environ["GMIR_IR_TOOLS"])
        for tool, frozen in self.doc["compiler"].items():
            self.assertEqual(current[tool]["version"], frozen["version"])
        rejected = []
        for record in self.doc["records"]:
            path, stage = record["path"], record["stage"]
            for side in preisel.SIDES:
                snap = record[side]
                args = preisel.arguments(path, stage, side)
                self.assertEqual(args, snap["argv"])
                self.assertEqual(snap["repeatSHA256"], preisel.sha(snap["text"].encode()))
                fresh, log = preisel.compiler(llc, args, self.doc["sources"][path])
                self.assertEqual(log["exit"], 0, (path, stage, side, log))
                self.assertEqual(preisel.capture.bodies(fresh.encode()), preisel.capture.bodies(snap["text"].encode()), path)
                parts = preisel.split(snap["text"])
                self.assertEqual(parts.keys(), snap["verifier"].keys())
                for name, text in parts.items():
                    check = preisel.machine(llc, text)
                    self.assertEqual(check["exit"], snap["verifier"][name]["exit"], (path, stage, side, name, check))
                    if check["exit"]:
                        self.assertIn("expected a floating point literal", check["reason"])
                        rejected.append((path, name, side))
        self.assertEqual(len(rejected), 7)

    def test_prior_populations(self):
        legalizer = [r for r in self.rows if r["population"] == "llvm" and r["stage"] == "legalizer"]
        counts = Counter(r["origin"] for r in legalizer)
        files = integer.SETS["amdgpu-legalizer"][2]["legalizer"]
        self.assertTrue(set(files) <= counts.keys())
        self.assertEqual(sum(counts[k] for k in files), 1058)
        sources = {r["source"]: r["sourceSHA256"] for r in legalizer}
        for workload in memory.registry():
            self.assertEqual(sources[workload["source"]], workload["capture"]["source"])
        self.assertEqual(sum(counts[w["name"]] for w in memory.registry()), 701)
        history = preisel.unpack(preisel.HERE / "history.json.xz")
        self.assertCountEqual([(r["origin"], r["function"]) for r in self.rows if r["population"] == "history"],
                              [(r["file"], r["name"]) for r in history["measurements"]])
        required = {"combine-shift-imm-chain-shlsat", "combine-binop-s64-with-s32-mask",
                    "postlegalizer-combiner-buildvector-identities", "postlegalizercombiner-select",
                    "combine-shl-from-extend-narrow.prelegal", "postlegalizer-combiner-trunc-bitcast-buildvector"}
        self.assertTrue(required <= history["runs"].keys())
        cases = json.loads((preisel.capture.DOCS / "cases.json").read_bytes())
        self.assertCountEqual([(r["origin"], r["expected"]) for r in self.rows if r["population"] == "opcode-cases"],
                              [(r["id"], r["expected"]) for r in cases["cases"]])
        self.assertEqual(len({x["opcode"] for x in cases["cases"]}), 16)

    def test_gfx1250_package_c(self):
        groups = [f"{letter}{n}" for letter, start in (("C", 1), ("D", 0), ("E", 1)) for n in range(start, start + 4)]
        expected = {("opcode-cases", f"{group}-{kind}") for group in groups for kind in "PRB"}
        expected.update(("opcode-companions", f"shift{k}-P") for k in range(1, 4))
        self.assertEqual(benchmark.PACKAGE_C.keys(), expected)
        rows = [r.copy() for r in self.rows if (r["population"], r["origin"]) in expected]
        self.assertEqual(len(rows), 39)
        signatures = set()
        for row in rows:
            pair = benchmark.PACKAGE_C[row["population"], row["origin"]]
            snapshots = [benchmark.OPCODES["snapshots"][pair[s]] for s in preisel.SIDES]
            self.assertEqual(row["inputSHA256"], [s["sha256"] for s in snapshots])
            self.assertEqual(row["command"], [s["runPass"] for s in snapshots])
            for field in ("function", "expected", "refusal", "stage"):
                self.assertEqual(row[field], pair[field])
            if row["expected"] == "PROVED":
                ins, = [i for i in row["after"]["instructions"] if i["opcode"].startswith("G_AMDGPU_")]
                self.assertEqual(ins["opcode"], pair["opcode"])
                signatures.add((ins["opcode"], tuple(ins["inputs"]), tuple(ins["outputs"])))
            # Synthetic reader controls only. Exercise each frozen boundary reason.
            reason = {"target": "required target capability unavailable", "implicit operand": "unmodeled operand or effect",
                      "flags": "unmodeled flag", None: None}.get(row["refusal"], "unsupported operand shape")
            row.update(verdict=row["expected"], scope=pair["scope"], exit=0, direction="new_refines_old",
                       replay="ACCEPTED", replayExit=0, firstBlocker=reason)
        self.assertEqual(signatures, {
            *((op, (ty,), ("s32",)) for op in ("G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32") for ty in ("s32", "s64")),
            *((f"G_AMDGPU_CVT_F32_UBYTE{k}", ("s32",), ("s32",)) for k in range(4)),
            *((op, (ty,) * 3, (ty,)) for op in ("G_AMDGPU_SMED3", "G_AMDGPU_UMED3") for ty in ("s16", "s32"))})
        report = benchmark.package_c(rows)
        required = json.loads((preisel.HERE / "results-C.json").read_bytes())["required"]
        self.assertEqual(report["state"], "PASS")
        self.assertEqual(report["combinations"], groups)
        self.assertEqual(report["combinations"], required["combinations"])
        self.assertEqual(report["core"], dict(PROVED=12, REFUTED=12, UNSUPPORTED=12))
        self.assertEqual(report["core"], required["core"])
        self.assertEqual(report["realPasses"].keys(), {op for op, _, _ in signatures})
        self.assertCountEqual([uid.split("/")[1] for ids in report["realPasses"].values() for uid in ids],
                              required["realPassProofs"])
        self.assertEqual(benchmark.package_c(rows[:-1])["state"], "FAIL")
        for name, change in (("D1-P", dict(verdict="UNKNOWN")), ("E1-P", dict(scope="ValueSlice")),
                             ("C2-R", dict(verdict="PROVED")), ("C3-B", dict(exit=3)),
                             ("E4-B", dict(firstBlocker="unsupported operand shape")),
                             ("shift1-P", dict(replay="REPLAY_REJECTED")), ("D3-R", dict(replayExit=1)),
                             ("C4-P", dict(verdict="TOOL_ERROR", exit=None))):
            with self.subTest(name=name):
                bad = [r | change if r["origin"] == name else r for r in rows]
                report = benchmark.package_c(bad)
                self.assertEqual(report["state"], "FAIL")
                self.assertEqual(set(report["failures"]), {name})

    def test_named_classifications(self):
        rows = {r["id"]: r for r in self.rows}
        kernel = rows["kernels/kernels/amdgpu-postlegalizer-combiner/affine_u8"]
        byte, = [i for i in kernel["after"]["instructions"] if i["opcode"] == "G_AMDGPU_CVT_F32_UBYTE3"]
        self.assertEqual((byte["inputs"], byte["outputs"]), (["i32"], ["f32"]))
        scan = rows["llvm/legalize-ctlz/legalizer/ctlz_s32_s64"]
        self.assertEqual(scan["scopes"], ["integer"])
        for side in preisel.SIDES:
            self.assertEqual(scan[side]["observations"], ["$vgpr0 = COPY %1(s32)"])
        self.assertEqual([i["opcode"] for i in scan["after"]["instructions"] if i["opcode"] != "COPY"],
                         ["G_AMDGPU_FFBH_U32", "G_CONSTANT", "G_UMIN"])
        self.assertEqual(rows["llvm/legalize-fadd/legalizer/test_fadd_v3f16"]["scopes"], ["fixed-vector", "exact-fp"])
        ordered = rows["llvm/legalize-atomic-cmpxchg/legalizer/atomic_cmpxchg_flat_i32"]
        self.assertEqual((ordered["group"], ordered["scopes"], ordered["exclusions"]), ("changed", [], ["ordered effect"]))
        for name in memory.PACKED_STORES:
            store = rows["llvm/legalize-store/legalizer/" + name]
            self.assertEqual(store["expected"], "PROVED")
            self.assertEqual(store["scopes"], ["fixed-vector", "ordinary-memory-pointer"])
        bug = rows["history/combine-shift-of-shifted-logic-shlsat/amdgpu-prelegalizer-combiner/ushlsat_and_2"]
        self.assertEqual((bug["group"], bug["expected"]), ("changed", "REFUTED"))

    def test_intrinsic_scopes(self):
        # Read IDs from the frozen source operands independently of the scope classifier.
        by_id = {}
        for row in self.rows:
            if row["population"] != "llvm":
                continue
            for inst in row["before"]["instructions"]:
                for arg in inst["arguments"]:
                    if arg.startswith("intrinsic(@llvm.amdgcn."):
                        name = arg.removeprefix("intrinsic(@llvm.amdgcn.").removesuffix(")")
                        if name.startswith(("mfma.", "smfmac.")):
                            name = ".".join(name.split(".")[:2])
                        by_id.setdefault(name, []).append(row)

        def check(counts, scopes, exclusions):
            for name, count in counts.items():
                self.assertEqual(len(by_id[name]), count, name)
                for row in by_id[name]:
                    self.assertEqual((row["scopes"], row["exclusions"]), (scopes, exclusions), row["id"])

        check({"class": 4, "div.fmas": 4, "div.scale": 4, "interp.mov": 2, "interp.p1": 4, "interp.p2": 2,
               "interp.p1.f16": 2, "interp.p2.f16": 2, "lds.param.load": 2}, ["exact-fp"], [])
        check({"cvt.pkrtz": 4, "mfma.f32": 37, "mfma.f64": 2, "smfmac.f32": 4}, ["fixed-vector", "exact-fp"], [])
        check({"mfma.i32": 12, "smfmac.i32": 2}, ["integer", "fixed-vector"], [])
        check({"ds.gws.init": 4, "ds.gws.sema.v": 2, "ds.ordered.add": 4, "ds.ordered.swap": 4},
              [], ["ordered effect"])
        for name in ("ds.ordered.add", "ds.ordered.swap"):
            for row in by_id[name]:
                for side in preisel.SIDES:
                    measured = diagnosis.ordered_accesses(row[side])
                    self.assertIn(2, measured["addressSpaces"])
                    effect, = measured["observations"]
                    self.assertIn(f"llvm.amdgcn.{name} ordered read/write AS2 M0 ", effect)
                    self.assertEqual(row[side]["observations"], [])
        check({"exp": 2, "exp.compr": 2, "exp.row": 2}, [], ["export to inaccessible memory"])
        check({"exp2": 5}, [], ["approximate math"])
        check({"kill": 4, "live.mask": 1, "wqm.demote": 4, "s.get.waveid.in.workgroup": 1, "s.getreg": 1,
               "s.memrealtime": 1, "s.memtime": 1, "s.sendmsg": 4, "s.sendmsghalt": 2},
              [], ["hardware state or message effect"])
        check({"lds.direct.load": 2}, ["ordinary-memory-pointer"], [])
        for row in by_id["lds.direct.load"]:
            for side in preisel.SIDES:
                self.assertEqual(row[side]["addressSpaces"], [3])

    def test_field_diagnostics_and_intrinsic_owners(self):
        for k, reason in ((1932, "pointer and vector"), (1935, "aligned single element"),
                          (1939, "field and lane widths differ"), (1901, "offset splits an element")):
            row = self.rows[k]
            field, = (i for i in row["before"]["instructions"] if i["opcode"] == "G_INSERT")
            cause = diagnosis.cause(dict(row, verdict="UNSUPPORTED", firstBlocker="unmodeled-type"))
            self.assertIn(reason, cause)
            self.assertIn(f"field {field['inputs'][1]} at bit {field['arguments'][-1]}", cause)
        keys = {diagnosis.family_key(i) for i in self.rows[0]["before"]["instructions"] if i["opcode"] == "G_INTRINSIC"}
        self.assertEqual(keys, {"amdgpu_gmir", "G_INTRINSIC intrinsic(@llvm.amdgcn.kernarg.segment.ptr)"})

    def test_post_g_diagnosis(self):
        record = json.loads((preisel.HERE / "results-Close.json").read_bytes())["measurement"]
        for name, expected in record["derivedSHA256"].items():
            self.assertEqual(preisel.sha((preisel.HERE / name).read_bytes()), expected)
        totals, primary, seen = Counter(), Counter(), set()
        with (preisel.HERE / "undecided-Close.tsv").open() as stream:
            for result in csv.DictReader(stream, delimiter="\t"):
                row = self.rows[int(result["row"])]
                self.assertEqual((row["id"], row["group"]), (result["id"], "changed"))
                self.assertNotIn(row["id"], seen)
                seen.add(row["id"])
                self.assertNotIn(result["verdict"], benchmark.DECISIONS)
                self.assertTrue(result["firstBlocker"] and result["cause"])
                self.assertEqual(diagnosis.cause(dict(row, **result)), result["cause"])
                totals[row["population"]] += 1
                if row["population"] in ("llvm", "kernels"):
                    primary[result["verdict"]] += 1
        self.assertEqual(primary, dict(UNSUPPORTED=2316, UNKNOWN=282, NO_GMIR_CHANGE=221, INVALID_INPUT=17,
                                       REGIONS_PROVED=12, REGIONS_REFUTED=12))
        self.assertEqual(totals, record["undecided"])
        self.assertTrue(seen.isdisjoint(self.ledger["retained"]))
        empty = Counter()
        pure = Counter()
        for row in self.rows:
            if row["population"] not in ("llvm", "kernels") or row["group"] != "changed":
                continue
            sides = [row[k] for k in preisel.SIDES]
            if all(len(s["blocks"]) == 1 and not s["observations"] for s in sides):
                self.assertIn(row["id"], seen)
                empty.update(row["scopes"])
                if all(not i["opcode"].startswith("G_INTRINSIC") and not i["memory"]
                       and not any(t.startswith("$") for t in i["outputs"]) for s in sides for i in s["instructions"]):
                    pure.update(row["scopes"])
        for scope, counts in record["targets"].items():
            self.assertEqual(empty[scope], counts["emptySingleBlock"])
            self.assertEqual(pure[scope], counts["withoutIntrinsicsOrPhysicalWrites"])

    def test_rate(self):
        common = dict(population="llvm", scopes=["integer"], group="changed", scope="Function", replay="ACCEPTED")
        rows = [dict(common, verdict="PROVED"), dict(common, verdict="REFUTED"),
                dict(common, verdict="REGIONS_PROVED", scope="ValueSlice"), dict(common, verdict="UNKNOWN"),
                dict(common, verdict="REFUTED", replay="REPLAY_REJECTED"),
                dict(common, verdict="UNSUPPORTED", scopes=[]), dict(common, verdict="NO_GMIR_CHANGE", group="unchanged")]
        table = benchmark.summarize(rows, preisel.denominators(rows))["gfx1250"]
        self.assertEqual(table["integer"], dict(decisions=2, denominator=5, rate=2 / 5))
        self.assertEqual(table["unfiltered"], dict(decisions=2, denominator=6, rate=2 / 6))

    def test_retained_claim_lost(self):
        lost = {"llvm/legalize-store/legalizer/test_store_global_v4s8_align1": "UNKNOWN",
                "llvm/legalize-store/legalizer/test_store_global_v4s8_align2": "REFUTED",
                "history/combine-shift-of-shifted-logic-shlsat/amdgpu-prelegalizer-combiner/sshlsat_and_1": "PROVED",
                "history/combine-shift-of-shifted-logic-shlsat/amdgpu-prelegalizer-combiner/ushlsat_and_2": "UNSUPPORTED"}
        rows = [r.copy() for r in self.rows if r["id"] in lost]
        ledger = dict(self.ledger, denominators=preisel.denominators(rows),
                      retained={key: self.ledger["retained"][key] for key in lost})
        with tempfile.TemporaryDirectory() as tmp, patch.object(preisel, "load", return_value=(ledger, rows)):
            folder = Path(tmp)
            for part in range(benchmark.SHARDS):
                results = {}
                for k, row in benchmark.partition(rows, part).items():
                    status = lost[row["id"]]
                    blocker = None if status in benchmark.DECISIONS else "missing proof"
                    results[k] = dict(id=row["id"], verdict=status, firstBlocker=blocker,
                                      scope="Function", replay="ACCEPTED")
                benchmark.save(folder / f"part-{part}.json", dict(identity=ledger["product"], results=results))
            with self.assertRaisesRegex(SystemExit, "2 conflicting decisions.*4 retained regressions"):
                benchmark.merge(folder)
            summary = json.loads((folder / "summary.json").read_bytes())
            self.assertEqual({k: r["actual"] for k, r in summary["retainedRegressions"].items()}, lost)
            for row in map(json.loads, (folder / "functions.jsonl").read_text().splitlines()):
                self.assertEqual(row["verdict"], lost[row["id"]])
                if row["verdict"] in benchmark.DECISIONS:
                    self.assertEqual(row["expectationError"], f'expected {row["expected"]}, got {row["verdict"]}')
                    self.assertEqual(summary["populations"][row["population"]]["unfiltered"]["decisions"], 0)

    def test_evidence_required(self):
        with tempfile.TemporaryDirectory() as tmp:
            where, replay = Path(tmp) / "0", Path(tmp) / "0.replay"
            for path, code in ((where, 2), (replay, 1)):
                path.mkdir()
                (path / "code").write_text(str(code))
                (path / "stdout").touch()
                (path / "stderr").touch()
            benchmark.save(where / "stdout", dict(status="INVALID_INPUT", reason="invalid MIR"))
            (replay / "stderr").write_text(json.dumps(dict(diagnostic="REPLAY_REJECTED", reason="missing run.json")))
            self.assertEqual(benchmark.result_of({"function": "f"}, where, [])["firstBlocker"], "invalid MIR")
            (where / "code").write_text("0")
            benchmark.save(where / "stdout", dict(functions={"f": dict(status="PROVED")}))
            with self.assertRaisesRegex(ValueError, "claims without a report"):
                benchmark.result_of({"function": "f"}, where, [])
