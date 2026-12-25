"""Pre-ISel verification input freeze and accounting controls. CI measures the product separately."""
from collections import Counter
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

import region_fixtures as fx

sys.path.insert(0, str(fx.ROOT / "docs/pre-isel"))
import benchmark
import preisel
from docs.phase27 import workloads as integer
from docs.phase28 import workloads as memory

FROZEN = "4665fa24e2e4a34bb38da32ecc5ac0e5d58d6d09407e0a5803bd51403276a365"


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

    def test_named_classifications(self):
        rows = {r["id"]: r for r in self.rows}
        scan = rows["llvm/legalize-ctlz/legalizer/ctlz_s32_s64"]
        self.assertEqual(scan["scopes"], ["integer"])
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

    def test_rate(self):
        common = dict(population="llvm", scopes=["integer"], group="changed", scope="Function", replay="ACCEPTED")
        rows = [dict(common, verdict="PROVED"), dict(common, verdict="REFUTED"),
                dict(common, verdict="REGIONS_PROVED", scope="ValueSlice"), dict(common, verdict="UNKNOWN"),
                dict(common, verdict="REFUTED", replay="REPLAY_REJECTED"),
                dict(common, verdict="UNSUPPORTED", scopes=[]), dict(common, verdict="NO_GMIR_CHANGE", group="unchanged")]
        table = benchmark.summarize(rows, preisel.denominators(rows))["gfx1250"]
        self.assertEqual(table["integer"], dict(decisions=2, denominator=5, rate=2 / 5))
        self.assertEqual(table["unfiltered"], dict(decisions=2, denominator=6, rate=2 / 6))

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
