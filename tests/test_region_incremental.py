"""The chunk mode (GMIR_CHUNK_CACHE) with many distinct regions and with one region that others read.

Fields of report.json that carry the numbers of these tests:

  report["cache"]["hits"], report["cache"]["misses"]   lookups in the region proof cache (GMIR_CACHE)
  report["rewrites"]["local"]["submitted"]             local statements sent to a new proof search
  row["function"]["transport"]["modules"|"built"|"reused"]
                                                       Lean modules of the function theorem in the chunk mode
  row["function"]["transport"]["invalidated"]          each built module and its reason
  row["regions"][k]["id"|"status"|"statementKey"]      the regions, their status and their local statement

The dependency structure comes from the evidence: regions.json (entry inputs and exit outputs of each region)
and graph.old.json / graph.new.json (the operands of each instruction). The module of each region comes from
composition.json, instances.json and the module texts of `region_chunks.split`.
"""
import json
import os
from pathlib import Path
import re
import tempfile
import unittest

import region_fixtures as fx
import region_chunks
import region_program
import region_replay
from region_core.canon import loads
from test_regions import gmir
from test_region_chunks import SIZE, ChunkRun

NAME = "f"
COUNT = 32


def independent(constants):
    """One fragment for each constant. Fragment k reads only the inputs %x and %y and writes output k.
    Old: ((x & 255) & c) + 0. New: x & c. Then a shared XOR with %y. No fragment reads another."""
    old, new, outs = [], [], []
    for k, c in enumerate(constants):
        old += [f"%a{k} = G_AND %x, #255", f"%b{k} = G_AND %a{k}, #{c}", f"%c{k} = G_ADD %b{k}, #0",
                f"%r{k} = G_XOR %c{k}, %y"]
        new += [f"%b{k} = G_AND %x, #{c}", f"%r{k} = G_XOR %b{k}, %y"]
        outs.append(f"%r{k}")
    return [fx.block("\n".join(s), " ".join(outs)) for s in (old, new)]


def fan(mask=15, new_mask=None, consumers=(1, 3, 29), others=(9, 11)):
    """One upstream fragment U, three consumers of its output and two fragments that do not read it.

    U: old ((x & 255) & mask) + 0, new x & new_mask. An unchanged XOR %m = U ^ %y separates U from its
    consumers: when a consumer reads U directly, the pipeline puts the first AND of each consumer into the
    region of U and the function theorem fails (see the report). Consumer i: old ((m & 255) & c_i) + 0,
    new m & c_i, then an unchanged XOR with %y. The other fragments do the same with %y and %x."""
    new_mask = mask if new_mask is None else new_mask
    old = ["%ua = G_AND %x, #255", f"%ub = G_AND %ua, #{mask}", "%u = G_ADD %ub, #0", "%m = G_XOR %u, %y"]
    new = [f"%u = G_AND %x, #{new_mask}", "%m = G_XOR %u, %y"]
    outs = []
    for i, c in enumerate(consumers):
        old += [f"%p{i} = G_AND %m, #255", f"%q{i} = G_AND %p{i}, #{c}", f"%s{i} = G_ADD %q{i}, #0",
                f"%r{i} = G_XOR %s{i}, %y"]
        new += [f"%s{i} = G_AND %m, #{c}", f"%r{i} = G_XOR %s{i}, %y"]
        outs.append(f"%r{i}")
    for j, d in enumerate(others):
        old += [f"%e{j} = G_AND %y, #255", f"%f{j} = G_AND %e{j}, #{d}", f"%g{j} = G_ADD %f{j}, #0",
                f"%h{j} = G_XOR %g{j}, %x"]
        new += [f"%g{j} = G_AND %y, #{d}", f"%h{j} = G_XOR %g{j}, %x"]
        outs.append(f"%h{j}")
    return [fx.block("\n".join(s), " ".join(outs)) for s in (old, new)]


def instruction(value):
    return value.partition("#")[0]


@fx.real_library_check
@unittest.skipIf(os.environ.get("GMIR_MIR_ENGINE") == "paired", "native reports")
class NativeIncremental(unittest.TestCase):
    def test_one_cut_with_two_returns(self):
        def chain(count, mask):
            # The first result is independent of the cut. Only the second
            # can reveal a bad mask, even across several context chunks.
            rest = ["%v0 = G_XOR %c, %y", *(f"%v{i+1} = G_XOR %v{i}, %y" for i in range(count))]
            return [fx.block("\n".join([code, *rest]), f"%y %v{count}")
                    for code in (fx.MASK.format(x="%x"), f"%c = G_AND %x, #{mask}")]

        pairs = {"medium": chain(80, 15), "huge": chain(530, 15), "wrong": chain(80, 14)}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            left, right, out = root / "left.mir", root / "right.mir", root / "evidence"
            for side, path in enumerate((left, right)):
                path.write_text(fx.module({name: pair[side] for name, pair in pairs.items()}))
            run = gmir("diff", left, right, "--no-cache", "--strict-ci", "--output", out,
                       timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            report = json.loads(run.stdout)
            self.assertEqual(report["engine"], "llvm-cpp")
            rows = report["runs"][0]["functions"]
            for name in pairs:
                row = rows[name]
                status = "REFUTED" if name == "wrong" else "PROVED"
                self.assertEqual(row["forwardStatus"], status)
                self.assertEqual(row["reverse"]["status"], status)
                self.assertEqual(row["scope"], "Function")
                binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
                self.assertEqual(binding["slice"]["suffix"] > 512, name == "huge")
                for program in binding["programs"]:
                    self.assertEqual(len(program["observations"]), 2)
                if name == "huge":
                    claim = (out / row["claim"]).read_text()
                    self.assertIn("theorem closeProgram", claim)
                    self.assertEqual(claim.count('.ret "fallthrough" [(32,1048576),(32,1048577)]'), 4)
            self.assertEqual(rows["wrong"]["witness"], [[1, 2], [[2, 2], [3, 2]]])
            self.assertEqual(rows["wrong"]["reverse"]["witness"], [[1, 2], [[2, 2], [2, 3]]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            checked = json.loads(replay.stdout)
            self.assertEqual(checked["status"], "ACCEPTED")
            self.assertEqual(checked["summary"], report["summary"])

    def test_all_outputs(self):
        pair = independent([2 * i + 1 for i in range(COUNT)])
        changed = [s.replace("G_CONSTANT i32 63", "G_CONSTANT i32 62") for s in pair[1]]
        self.assertNotEqual(changed, pair[1])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            left, right, out = root / "left.mir", root / "right.mir", root / "evidence"
            left.write_text(fx.module({"many": pair[0], "last": pair[0]}))
            right.write_text(fx.module({"many": pair[1], "last": changed}))
            run = gmir("diff", left, right, "--no-cache", "--strict-ci", "--output", out,
                       timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            report = json.loads(run.stdout)
            self.assertEqual(report["engine"], "llvm-cpp")
            rows = report["runs"][0]["functions"]
            for name, status in (("many", "PROVED"), ("last", "REFUTED")):
                row = rows[name]
                self.assertEqual(row["forwardStatus"], status)
                self.assertEqual(row["reverse"]["status"], status)
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["uniqueGoals"], COUNT)
                binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
                self.assertEqual(len(binding["slice"]["segments"]), COUNT)
                for program in binding["programs"]:
                    self.assertEqual(len(program["observations"]), COUNT)
                expected = ["REGION_PROVED"] * COUNT
                if name == "last":
                    expected[-1] = "REGION_REFUTED"
                self.assertEqual([r["status"] for r in row["regions"]], expected)
            self.assertEqual(rows["many"]["basis"], "two-function-theorems")
            self.assertEqual(rows["last"]["witness"], [[1, 2], [[3, 3]] * 31 + [[3, 2]]])
            self.assertEqual(rows["last"]["reverse"]["witness"], [[1, 2], [[3, 3]] * 31 + [[2, 3]]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            checked = json.loads(replay.stdout)
            self.assertEqual(checked["status"], "ACCEPTED")
            self.assertEqual(checked["summary"], report["summary"])


@fx.real_library_check
class Incremental(ChunkRun):
    def run_pair(self, pair, proofs, cache):
        report = {}
        row, path = self.diff(pair, cache, name=NAME, proofs=proofs, report=report)
        return row, path, report

    def reads(self, path):
        """For each region id: the ids of the other regions whose outputs reach its entry inputs, on either
        side. The search follows the operands of all instructions back from each entry input."""
        regions = loads((path / "regions.json").read_bytes())["regions"]
        found = {r["id"]: set() for r in regions}
        for side in ("old", "new"):
            graph = loads((path / f"graph.{side}.json").read_bytes())
            operands = {x["id"]: {instruction(a["def"]) for a in x["reads"] if a.get("def")} for x in graph["instrs"]}
            owner = {instruction(o[side]): r["id"] for r in regions for e in r["exits"] for o in e["outputs"]}
            for r in regions:
                todo, seen = [instruction(x[side]) for x in r["entry"]["inputs"]], set()
                while todo:
                    at = todo.pop()
                    if at in seen:
                        continue
                    seen.add(at)
                    if owner.get(at, r["id"]) != r["id"]:
                        found[r["id"]].add(owner[at])
                    todo += operands.get(at, ())
        return found

    def placement(self, path):
        """The Lean modules of the chunk mode. Return {module: text} and, for each region id, its
        certificate module and the chunk modules that import it."""
        doc, graphs, jobs, contract = self.load(path)
        source, _, _ = region_program.render(doc, graphs, jobs, contract=contract)
        modules = region_chunks.split(source, region_chunks.plan(source, int(SIZE)))
        used = sorted({s["certificate"] for b in doc["blocks"] for s in b["steps"] if s["kind"] == "region"})
        head = source.partition("namespace Composition\n")[0]
        case = {used[int(m[1])]: "FnCase_" + region_chunks.sha(m[2])[:12]
                for m in re.finditer(r"^namespace Case(\d+)\n(.*?)^end Case\1\n", head, re.M | re.S)}
        records = loads((path / "instances.json").read_bytes())["instances"]
        where = {}
        for x in records:
            name = case[x["certificate"]]
            where[x["regionId"]] = {name} | {n for n, t in modules.items()
                                             if n.startswith("FnChunk_") and re.search(f"^import {name}$", t, re.M)}
        return modules, where

    def affected(self, transport, before, after, changed):
        """Assert that the built modules are FnTop, the new certificate modules of `changed` and the modules
        that import them, and that each other module has the same text as before and was reused."""
        new_cases = {n for n in after if n.startswith("FnCase_") and n not in before}
        self.assertEqual(len(new_cases), len(changed))
        expected = {"FnTop"} | new_cases | {n for n, t in after.items() if n != "FnTop" and any(
            re.search(f"^import {c}$", t, re.M) for c in new_cases)}
        self.assertEqual(self.rebuilt(transport), expected)
        for name in after.keys() - expected:
            self.assertEqual(after[name], before.get(name), name)
        self.assertEqual(transport["reused"], len(after) - len(expected))
        self.follows_the_rule(transport, before, after)
        return expected

    def strict(self, path, *caches):
        """Strict replay with every cache unreadable. Return its answer for the one function."""
        saved = {k: os.environ.get(k) for k in ("GMIR_CACHE", "GMIR_CHUNK_CACHE")}
        for c in caches:
            os.chmod(c, 0)
        try:
            os.environ["GMIR_CACHE"], os.environ["GMIR_CHUNK_CACHE"] = map(str, caches)
            answer, = region_replay.strict(path)["manifests"]
        finally:
            for c in caches:
                os.chmod(c, 0o700)
            for k, v in saved.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v
        return answer

    def test_one_of_32_independent_distinct_regions_changes(self):
        """32 independent fragments with 32 distinct statements. Then one fragment gets a new constant.

        Numbers and their fields (report.json):
          regions, distinct statements   len(row["regions"]), len({r["statementKey"]})        32, 32
          cold   cache misses / hits     report["cache"]["misses"] / ["hits"]                  32 / 0
                 new searches            report["rewrites"]["local"]["submitted"]              32
                 modules built           row["function"]["transport"]["built"] == ["modules"]
          warm   cache hits / misses     report["cache"]                                       32 / 0
                 new searches            report["rewrites"]["local"]["submitted"]              0
                 modules built / reused  transport["built"] / ["reused"]                       1 (FnTop) / modules - 1
          edit   cache hits / misses     report["cache"]                                       31 / 1
                 new searches            report["rewrites"]["local"]["submitted"]              1
                 modules built           transport["invalidated"]: FnTop, the new FnCase and the chunks that
                                         import it. Every other module keeps its text and is reused.
          strict replay                  region_replay.strict: regions, proved, bindingChecks and
                                         uniqueCertificates are 32, function PROVED, caches mode 000.
        """
        proofs, cache = self.root / "p1-proofs", self.root / "p1-chunks"
        constants = [2 * k + 1 for k in range(COUNT)]
        pair = independent(constants)
        row, path, report = self.run_pair(pair, proofs, cache)
        # The dependency structure first.
        self.assertEqual(len(row["regions"]), COUNT)
        keys = {r["id"]: r["statementKey"] for r in row["regions"]}
        self.assertEqual(len(set(keys.values())), COUNT)
        self.assertEqual(self.reads(path), {r: set() for r in keys})
        before, where = self.placement(path)
        self.assertEqual(len({min(m) for m in where.values()}), COUNT)
        # Cold.
        cold = self.proved(row)
        self.same_counts(cold)
        self.assertEqual((report["cache"]["hits"], report["cache"]["misses"]), (0, COUNT))
        self.assertEqual(report["rewrites"]["local"]["submitted"], COUNT)
        self.assertEqual((cold["built"], cold["reused"]), (cold["modules"], 0))
        # Warm: no search and no module but FnTop.
        row, _, report = self.run_pair(pair, proofs, cache)
        warm = self.proved(row)
        self.same_counts(warm)
        self.assertEqual((report["cache"]["hits"], report["cache"]["misses"]), (COUNT, 0))
        self.assertEqual(report["rewrites"]["local"]["submitted"], 0)
        self.assertEqual((warm["built"], warm["reused"], warm["invalidated"]),
                         (1, warm["modules"] - 1, [dict(module="FnTop", reason="always")]))
        # One fragment gets a new constant on both sides: 99 & 255 == 99, so its statement is still true.
        constants[16] = 99
        row, path, report = self.run_pair(independent(constants), proofs, cache)
        edit = self.proved(row)
        self.same_counts(edit)
        new_keys = {r["statementKey"] for r in row["regions"]}
        self.assertEqual((len(row["regions"]), len(new_keys), len(new_keys & set(keys.values()))),
                         (COUNT, COUNT, COUNT - 1))
        self.assertEqual(self.reads(path), {r["id"]: set() for r in row["regions"]})
        self.assertEqual((report["cache"]["hits"], report["cache"]["misses"]), (COUNT - 1, 1))
        self.assertEqual(report["rewrites"]["local"]["submitted"], 1)
        after, where = self.placement(path)
        changed = {r["id"] for r in row["regions"] if r["statementKey"] not in keys.values()}
        self.assertEqual(len(changed), 1)
        built = self.affected(edit, before, after, changed)
        rid, = changed
        self.assertEqual(built - {"FnTop"}, where[rid])
        self.assertEqual(sum(n.startswith("FnChunk_") for n in built), 1)
        # Strict replay checks the single file again and reads neither cache.
        answer = self.strict(path, proofs, cache)
        self.assertEqual(answer["status"], "ACCEPTED")
        self.assertEqual((answer["function"]["status"], answer["function"]["scope"]), ("PROVED", "Function"))
        self.assertEqual([answer[k] for k in ("regions", "proved", "bindingChecks", "uniqueCertificates", "refuted")],
                         [COUNT, COUNT, COUNT, COUNT, 0])
        self.assertIn("composition", answer["rechecked"])

    def test_an_upstream_change_with_three_consumers(self):
        """U feeds three consumers through an unchanged XOR. Two other fragments do not read U.

        Numbers and their fields (report.json):
          regions, distinct statements   len(row["regions"]), len({r["statementKey"]})        6, 6
          (a) U masks with 7 instead of 15 on both sides. U has a new true statement. The statements of the
              consumers do not change: a local statement has no assumption about its inputs (regions.json
              `constraints` is empty), so no consumer proof depends on U.
                 cache hits / misses     report["cache"]                                       5 / 1
                 new searches            report["rewrites"]["local"]["submitted"]              1
                 modules built           transport["invalidated"]: FnTop, the new FnCase of U and the chunks
                                         that import it. The modules of the consumers and of the other
                                         fragments are reused unless they share the chunk of U.
          (b) U masks with 31 on the new side only. Consumer 2 masks with 29 and sees bit 4.
                 row["status"]           REFUTED, not PROVED
                 failed region           row["regions"][k]: the region of U is REGION_REFUTED with
                                         failingOutputs [0]. Its id is the id that reads() names as the
                                         producer of the consumers. All other regions are REGION_PROVED.
        """
        proofs, cache = self.root / "p2-proofs", self.root / "p2-chunks"
        row, path, report = self.run_pair(fan(), proofs, cache)
        self.proved(row)
        self.assertEqual(len(row["regions"]), 6)
        keys = {r["id"]: r["statementKey"] for r in row["regions"]}
        self.assertEqual(len(set(keys.values())), 6)
        found = self.reads(path)
        upstream, = {u for v in found.values() for u in v}
        consumers = {r for r, v in found.items() if v == {upstream}}
        self.assertEqual(len(consumers), 3)
        others = set(keys) - consumers - {upstream}
        self.assertEqual({r: found[r] for r in others | {upstream}}, {r: set() for r in others | {upstream}})
        old_key = keys[upstream]
        before, _ = self.placement(path)

        # (a) A different mask on both sides: still true.
        row, path, report = self.run_pair(fan(mask=7), proofs, cache)
        edit = self.proved(row)
        self.same_counts(edit)
        self.assertEqual((report["cache"]["hits"], report["cache"]["misses"]), (5, 1))
        self.assertEqual(report["rewrites"]["local"]["submitted"], 1)
        found = self.reads(path)
        new_keys = {r["id"]: r["statementKey"] for r in row["regions"]}
        upstream, = {u for v in found.values() for u in v}
        consumers = {r for r, v in found.items() if v == {upstream}}
        self.assertEqual(len(consumers), 3)
        self.assertNotIn(new_keys[upstream], keys.values())
        self.assertEqual(set(new_keys.values()) - {new_keys[upstream]}, set(keys.values()) - {old_key})
        after, where = self.placement(path)
        built = self.affected(edit, before, after, {upstream})
        self.assertEqual(built - {"FnTop"}, where[upstream])
        for r in set(new_keys) - {upstream}:
            # Measured: U has a chunk of its own, so no module of a consumer or of another fragment is built.
            self.assertFalse(where[r] & built, r)

        # (b) The new side of U keeps bit 4. Consumer 2 masks with 29 and sees it.
        row, path, report = self.run_pair(fan(new_mask=31), proofs, cache)
        self.assertEqual(row["status"], "REFUTED")
        self.assertNotEqual((row.get("function") or {}).get("status"), "PROVED")
        found = self.reads(path)
        upstream, = {u for v in found.values() for u in v}
        states = {r["id"]: r for r in row["regions"]}
        self.assertEqual((states[upstream]["status"], states[upstream]["failingOutputs"]), ("REGION_REFUTED", [0]))
        self.assertEqual({r["status"] for k, r in states.items() if k != upstream}, {"REGION_PROVED"})
        self.assertEqual((report["cache"]["hits"], report["cache"]["misses"]), (5, 1))


if __name__ == "__main__":
    unittest.main()
