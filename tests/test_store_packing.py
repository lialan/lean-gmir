"""Phase 2.10.3 vector-to-word store proofs and legal counterexamples in one sequential context."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import legal_mir
import native_report
import region_fixtures as fx
import region_graph
import region_memory
import region_replay
import test_memory
from docs.phase28 import workloads
from families import _packing
from region_core import proofplan, schema
from region_core.canon import RegionError, canonical, digest
from test_region_replay import edit, reseal
from test_regions import gmir

FIXTURES = fx.ROOT / "tests/gmir/fixtures/memory/packing"
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
SOURCE = "llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-store.mir"
REAL = {f"test_store_global_v4s8_align{a}": "PROVED" for a in (1, 2, 4)}
CONTROLS = {
    "shift9": ("REFUTED", dict(second=9)),
    "swap01": ("REFUTED", dict(swap=True)),
    "mask254": ("REFUTED", dict(mask=254)),
    "strict_nsw": ("REFUTED", dict(nsw=True)),
    "freeze_lanes": ("PROVED", dict(nsw=True, early=True)),
    "freeze_word": ("REFUTED", dict(nsw=True, late=True)),
}


def control(after, *, second=8, swap=False, mask=255, nsw=False, early=False, late=False):
    """Build a pair before legalization. Only the target packs or freezes."""
    code = ["%ptr:_(p1) = COPY $vgpr0_vgpr1", *[f"%x{i} = COPY $vgpr{i + 2}" for i in range(4)]]
    lanes = [f"%x{i}" for i in range(4)]
    if nsw:
        code.append("%sum = nsw G_ADD %x1, #1")
        lanes[1] = "%sum"
    if not after:
        operands = ", ".join(x + "(i32)" for x in lanes)
        return fx.number([*code, "%v:_(<4 x i32>) = G_BUILD_VECTOR " + operands,
                          "%b:_(<4 x i8>) = G_TRUNC %v(<4 x i32>)",
                          "G_STORE %b(<4 x i8>), %ptr(p1) :: (store (<4 x i8>), align 1, addrspace 1)"])
    if swap:
        lanes[0], lanes[1] = lanes[1], lanes[0]
    if early:
        code.extend(f"%f{i} = G_FREEZE {x}" for i, x in enumerate(lanes))
        lanes = [f"%f{i}" for i in range(4)]
    code.append(f"%p0 = G_AND {lanes[0]}, #{mask}")
    for i, shift in enumerate((second, 16, 24), 1):
        code.extend([f"%b{i} = G_AND {lanes[i]}, #255", f"%s{i} = G_SHL %b{i}, #{shift}",
                     f"%p{i} = G_OR %p{i - 1}, %s{i}"])
    if late:
        code.append("%word = G_FREEZE %p3")
    value = "%word" if late else "%p3"
    return fx.number([*code, f"G_STORE {value}(i32), %ptr(p1) :: (store (i32), align 1, addrspace 1)"])


def controls(after):
    return fx.module({name: control(after, **opts) for name, (_, opts) in CONTROLS.items()})


def capture(llc, llvm, run_pass):
    """Follow workloads.inputs with a stable input filename and the same document split."""
    source = subprocess.check_output(["git", "-C", llvm, "show", f"{PIN}:{SOURCE}"])
    data = subprocess.check_output([llc, *workloads.TARGET, "-global-isel-abort=0",
                                    f"-run-pass={run_pass}", "-x", "mir", "-", "-o", "-"], input=source)
    header, docs = workloads.functions(data.decode())
    return header + "".join(docs[k] for k in REAL)


class Stores(unittest.TestCase):
    def test_controls(self):
        for side in ("before", "after"):
            self.assertEqual((FIXTURES / f"controls.{side}.mir").read_text(), controls(side == "after"))

    def test_store_theorems(self):
        subprocess.run(["lake", "env", "lean", "tests/packing/Store.lean"], cwd=fx.ROOT, check=True)

    def test_real_captures(self):
        for side, sha in (("before", "17e7ec5ccd19fc9e05c62c60664ca682e138452ffcc2d96aa2ca512bf24e4cdf"),
                          ("after", "7b4b527ebc867c166c64e17c81cace8475c99a2b13a5d68a0553f1b2686f8798")):
            self.assertEqual(hashlib.sha256((FIXTURES / f"real.{side}.mir").read_bytes()).hexdigest(), sha)
        if not os.environ.get("LLVM_SRC") or not fx.LLC:
            if os.getenv("GMIR_LONG") or os.getenv("GITHUB_ACTIONS"):
                self.fail("requires LLVM_SRC and LLC")
            self.skipTest("capture regeneration needs LLVM_SRC and LLC")
        header = Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        self.assertIn(PIN, header.read_text())
        for side, run_pass in (("before", "none"), ("after", "legalizer")):
            expected = capture(fx.LLC, os.environ["LLVM_SRC"], run_pass)
            self.assertEqual((FIXTURES / f"real.{side}.mir").read_bytes(), expected.encode())

    def test_machine_verifier(self):
        self.assertTrue(fx.LLC, "requires LLC")
        for group, names in (("real", REAL), ("controls", CONTROLS)):
            for side in ("before", "after"):
                with self.subTest(group=group, side=side):
                    text = (FIXTURES / f"{group}.{side}.mir").read_text()
                    self.assertEqual(set(workloads.functions(text)[1]), set(names))
                    self.assertIsNone(legal_mir.errors(fx.LLC, text))

    def test_imported_stores(self):
        """Check the production readers, including the implicit alignment of a four-byte MMO."""
        for group, names in (("real", REAL), ("controls", CONTROLS)):
            for side, role in (("before", "old"), ("after", "new")):
                text = (FIXTURES / f"{group}.{side}.mir").read_text()
                self.assertEqual(set(region_graph.read_functions(text)), set(names))
                for name in names:
                    with self.subTest(name=name, side=side):
                        ins = region_graph.graph_of(text, name, role).doc["instrs"]
                        stores = [i for i in ins if i["opKey"].startswith("G_STORE ")]
                        self.assertEqual(stores, [ins[-1]])
                        effect = region_memory.access(stores[0], {}, ())
                        align = int(name[-1]) if group == "real" else 1
                        self.assertEqual((effect["place"], effect["size"], effect["align"]), (("space", 1), 4, align))
                        self.assertEqual(effect["address"]["type"], "i64")
                        self.assertEqual(len(effect.get("lanes", ())), 4 if role == "old" else 0)
                        opts = CONTROLS[name][1] if group == "controls" else {}
                        constants = [1] if opts.get("nsw") else []
                        self.assertEqual([i["flags"] for i in ins if i["opKey"] == "G_ADD"], [["nsw"]] * len(constants))
                        if role == "new":
                            if "mask" in opts:
                                constants.append(opts["mask"])
                            constants.extend([255, opts.get("second", 8), 16, 24])
                        self.assertEqual([i["reads"][0] for i in ins if i["opKey"] == "const"],
                                         [dict(imm=f"{n:08x}", type="i32") for n in constants])

    def test_expected_results(self):
        rows = json.loads((fx.ROOT / "docs/phase210/ledger.json").read_text())["rows"]
        self.assertEqual(len(rows), len({r["id"] for r in rows}))
        owned = [x for x in rows if x["owner"] == "C"]
        self.assertCountEqual([x["id"] for x in owned], [f"210-L{n}" for n in (17, 69, 210, 212, *range(216, 223))])
        pairs = [(name, row["expected"]) for row in owned for name in row.get("packingCases", [])]
        self.assertCountEqual(pairs, [*REAL.items(), *((name, want) for name, (want, _) in CONTROLS.items())])


@fx.real_library_check
class Production(unittest.TestCase):
    def check_unread(self, texts, forward, padded, reverse=None):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        paths = [root / "before.mir", root / "after.mir"]
        for path, text in zip(paths, texts, strict=True):
            path.write_text(text)
        out = root / "out"
        run = gmir("diff", *paths, "--output", out)
        native_report.completed(run)
        rows = native_report.functions(out)
        replay = region_replay.strict(out)
        self.assertEqual(replay["status"], "ACCEPTED")
        self.assertEqual(set(rows), set(padded))
        answers = {Path(x["evidence"]): x for x in replay["manifests"]}
        claims = json.loads((out / "run.json").read_bytes())["manifests"]
        directions = {"base.after_refines_base.before": "forward", "base.before_refines_base.after": "reverse"}
        self.assertCountEqual([(x["function"], x["comparison"]) for x in claims],
                              [(n, d) for n in padded for d in directions])
        for claim in claims:
            folder = out / claim["path"]
            answer = answers[folder]
            name = claim["function"]
            direction = directions[claim["comparison"]]
            expected = forward if direction == "forward" or reverse is None else reverse
            refute = expected == "REFUTED"
            row = rows[name][direction]
            self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", expected))
            self.assertEqual((row["scope"], row["status"]), ("Function", expected))
            self.assertEqual(answer["function"]["theorem"], ("¬ " if refute else "") + workloads.PACKED_THEOREM)
            request = json.loads((folder / "contract.json").read_bytes())
            graphs = {s: json.loads((folder / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
            sides, _ = region_memory.programs(graphs, request, refute=refute)
            record = "refutation.json" if refute else "function.json"
            doc = json.loads((folder / record).read_bytes())
            self.assertEqual(doc["programs"], {s: digest(p.echo()) for s, p in sides.items()})
            positions = padded[name] if direction == "forward" else padded[name][::-1]
            for program, count in zip((sides["old"], sides["new"]), positions, strict=True):
                picks = [i[1] for i in program.blocks[0][0] if i[0] == "pick"]
                self.assertEqual(picks, [16, 16] * count)
            yield direction, folder, request, sides, doc

    @native_report.retired(native_report.DOCUMENTS)
    def test_packing_with_unread_vector(self):
        # The alignments exercise source only, target only and both prefixes.
        padded = {f"test_store_global_v4s8_align{a}": (a != 2, a != 1) for a in (1, 2, 4)}
        texts = []
        for side, file in enumerate(("before", "after")):
            header, docs = workloads.functions((FIXTURES / f"real.{file}.mir").read_text())
            copy = "%0:_(p1) = COPY $vgpr0_vgpr1"
            for name in docs:
                if padded[name][side]:
                    docs[name] = docs[name].replace(copy, copy + "\n    %pad:_(<2 x s16>) = G_IMPLICIT_DEF")
            texts.append(header + "".join(docs.values()))
        for direction, folder, request, _, _ in self.check_unread(texts, "PROVED", padded):
            slots = request["entry"]["inputs"]
            self.assertEqual(len(slots), 5)
            self.assertEqual(request["admissible"], {"and": [{"defined": x["slot"]} for x in slots]})
            if direction == "forward":
                step, = json.loads((folder / "memory.json").read_bytes())["blocks"][0]["steps"]
                self.assertEqual(step["rule"], "packBytes")

    @native_report.retired(native_report.DOCUMENTS)
    def test_freeze_with_unread_vectors(self):
        texts = []
        for after in (False, True):
            body = control(after, nsw=True, early=True)
            body.insert(1, "%pad:_(<2 x i16>) = G_IMPLICIT_DEF")
            body.append("%tail:_(<2 x i16>) = G_IMPLICIT_DEF")
            texts.append(fx.module({"freeze_with_padding": body}))
        padded = {"freeze_with_padding": (2, 2)}
        for direction, folder, request, sides, doc in self.check_unread(texts, "PROVED", padded, reverse="REFUTED"):
            slots = request["entry"]["inputs"]
            self.assertEqual(len(slots), 5)
            self.assertTrue(all(x["origin"] == "physicalLiveIn" for x in slots))
            self.assertEqual(request["admissible"], {"and": [{"defined": x["slot"]} for x in slots]})
            for side, program in sides.items():
                body = program.blocks[0][0]
                self.assertEqual([k for k, i in enumerate(body) if i[0] == "pick"],
                                 [1, 2, len(body) - 2, len(body) - 1])
                packed = side == ("new" if direction == "forward" else "old")
                self.assertEqual([k for k, i in enumerate(body) if i[0] == "freeze"], [9, 10, 11, 12] if packed else [])
            if direction == "forward":
                step, = json.loads((folder / "memory.json").read_bytes())["blocks"][0]["steps"]
                self.assertEqual(step["rule"], "packBytes")
                self.reject(folder, "memory.json", lambda d: d["blocks"][0]["steps"][0].update(new=0))
            else:
                self.assertEqual(doc["ends"], dict(old=dict(kind="returns"), new=dict(kind="returns")))
                self.assertEqual(doc["inputs"].keys(), {x["location"] for x in slots})
                self.assertEqual(doc["inputs"]["$vgpr3"], 0x7fffffff)
                addr = doc["inputs"]["$vgpr0_vgpr1"]
                self.assertLessEqual(addr + 4, 1 << 64)
                for offset in range(4):
                    self.assertTrue(any(store == 0 and level == 2 and start <= addr + offset < start + size
                                        for store, start, size, level in doc["memory"]["rows"]))
                self.assertIn([0, addr + 1], doc["memory"]["probes"])
                coins, = doc["memory"]["coins"]
                self.assertEqual(len(coins), len(sides["new"].blocks[0][0]))
                self.reject(folder, "refutation.json", lambda d: d["memory"]["coins"][0].pop())
                self.reject(folder, "refutation.json", lambda d: d["memory"]["probes"].remove([0, addr + 1]))

    @native_report.retired(native_report.DOCUMENTS)
    def test_scalar_store_with_unread_vector(self):
        prefix = ["%p:_(p1) = COPY $vgpr2_vgpr3", "%x:_(i32) = COPY $vgpr0"]
        store = "G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)"
        old = [*prefix, "%pad:_(<2 x i16>) = G_IMPLICIT_DEF", store, "S_ENDPGM 0"]
        new = [*prefix, "%y:_(i32) = G_BSWAP %x", store.replace("%x", "%y"), "S_ENDPGM 0"]
        texts = [fx.module({"padded_store": body}) for body in (old, new)]
        for _, _, _, sides, doc in self.check_unread(texts, "REFUTED", {"padded_store": (True, False)}):
            self.assertEqual(doc["ends"], dict(old=dict(kind="returns"), new=dict(kind="returns")))
            coins, = doc["memory"]["coins"]
            self.assertEqual(len(coins), len(sides["new"].blocks[0][0]))
            addr = doc["inputs"]["$vgpr2_vgpr3"]
            data = doc["inputs"]["$vgpr0"].to_bytes(4, "little")
            self.assertTrue(any([0, addr + i] in doc["memory"]["probes"] and a != b
                                for i, (a, b) in enumerate(zip(data, reversed(data)))))

    @native_report.retired(native_report.DOCUMENTS)
    def test_gfx1250(self):
        self.check_group("real", REAL)

    @native_report.retired(native_report.DOCUMENTS)
    def test_control_verdicts(self):
        self.check_group("controls", {name: want for name, (want, _) in CONTROLS.items()})

    def test_two_bytes(self):
        """The prefix rule at another word width, with separate narrowings of physical copies."""
        before = ["%5:_(<2 x i16>) = G_BUILD_VECTOR %2(i16), %4(i16)",
                  "%6:_(<2 x i8>) = G_TRUNC %5(<2 x i16>)",
                  "G_STORE %6(<2 x i8>), %0(p1) :: (store (<2 x i8>), align 1, addrspace 1)"]
        after = ["%5:_(i16) = G_FREEZE %2", "%6:_(i16) = G_FREEZE %4",
                 "%7:_(i16) = G_CONSTANT i16 255", "%8:_(i16) = G_AND %5, %7", "%9:_(i16) = G_AND %6, %7",
                 "%10:_(i16) = G_CONSTANT i16 8", "%11:_(i16) = G_SHL %9, %10(i16)", "%12:_(i16) = G_OR %8, %11",
                 "G_STORE %12(i16), %0(p1) :: (store (i16), align 1, addrspace 1)"]
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / f"{side}.mir" for side in ("old", "new")]
            for path, code in zip(paths, (before, after)):
                body = ["%0:_(p1) = COPY $vgpr6_vgpr7",
                        "%1:_(i32) = COPY $vgpr9", "%2:_(i16) = G_TRUNC %1(i32)",
                        "%3:_(i32) = COPY $vgpr8", "%4:_(i16) = G_TRUNC %3(i32)", *code]
                lds = [line.replace("p1)", "p3)").replace("addrspace 1", "addrspace 3")
                       .replace("$vgpr6_vgpr7", "$vgpr6").replace("G_AND %5, %7", "G_AND %7, %5")
                       .replace("G_OR %8, %11", "G_OR %11, %8") for line in body]
                text = fx.module({"two": body, "lds": [*lds, "%13:_(i32) = G_CONSTANT i32 7"]})
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = Path(tmp) / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            rows = native_report.functions(out)
            self.assertEqual(set(rows), {"two", "lds"})
            for row in rows.values():
                self.assertEqual((row["scope"], row["status"]), ("Function", "PROVED"), row.get("function"))
            answers = region_replay.strict(out)["manifests"]
            self.assertEqual(len(answers), 2)
            for answer in answers:
                self.assertEqual(answer["status"], "ACCEPTED")
                self.assertEqual(answer["function"]["theorem"], workloads.PACKED_THEOREM)

    def check_group(self, group, expected):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out" / group / "out"
            out.parent.mkdir(parents=True)
            paths = [FIXTURES / f"{group}.{side}.mir" for side in ("before", "after")]
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            rows = native_report.functions(out)
            self.assertEqual({k: r["status"] for k, r in rows.items()}, expected)
            replay = region_replay.strict(out)
            self.assertEqual(replay["status"], "ACCEPTED")
            answers = {x["name"]: x for x in replay["manifests"]}
            self.assertCountEqual(answers, expected)
            for name, want in expected.items():
                with self.subTest(name=name):
                    row, answer = rows[name], answers[name]
                    folder, = out.glob(f"evidence/*-{name}")
                    request = json.loads((folder / "contract.json").read_bytes())
                    if name == "swap01":
                        graphs = {s: json.loads((folder / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                        sides, _ = region_memory.programs(graphs, request)
                        self.assertIsNone(_packing.plan(sides, request))
                    slots = request["entry"]["inputs"]
                    self.assertEqual(len(slots), 5)
                    self.assertTrue(all(x["origin"] == "physicalLiveIn" for x in slots))
                    self.assertEqual(request["admissible"], {"and": [{"defined": x["slot"]} for x in slots]})
                    self.assertEqual(answer["status"], "ACCEPTED")
                    self.assertEqual(answer["claim"]["status"], want)
                    self.assertEqual(row["scope"], "Function")
                    self.assertEqual(row["basis"], "function-theorem" if want == "PROVED" else "function-refutation")
                    for record in (row, answer):
                        self.assertEqual(record["entryPolicy"], "gmir-entry-v2")
                        self.assertEqual(record["direction"], "new_refines_old")
                        self.assertEqual(record["function"]["status"], want)
                        self.assertIn("memory-interference:no-other-agent", record["function"]["assumptions"])
                        self.assertEqual(record["function"]["theorem"], ("¬ " if want == "REFUTED" else "") +
                                         workloads.PACKED_THEOREM)
                    if want == "PROVED":
                        self.assertTrue(workloads.packed_proof(folder, row, answer, workloads.PACKED_STORES.get(name, 1)))
                        doc = json.loads((folder / "memory.json").read_bytes())
                        self.assertEqual(doc["blocks"][0]["steps"][0]["rule"], "packBytes")
                        self.assertEqual(doc["edgeProofs"], [[]])
                        self.reject(folder, "memory.json", lambda d: d["edgeProofs"].pop())
                        self.reject(folder, "memory.json", lambda d: d["blocks"][0]["steps"][0].update(new=0))
                        if group == "real":
                            self.withdrawn(name, folder, request)
                    else:
                        self.witness(name, folder, slots, answer["function"])
                        self.reject(folder, "refutation.json", lambda d: d["inputs"].pop("$vgpr3"))

            if group == "real":
                self.check_reader(out, paths, run, replay)

    def check_reader(self, out, paths, run, replay):
        """Read the same output in the Legalizer workload layout, then remove a required premise."""
        root = out.parents[2]
        part = out.parent.name
        captures = root / "captures/legalize-store"
        captures.mkdir(parents=True)
        for path, side in zip(paths, ("before", "after")):
            shutil.copyfile(path, captures / f"{part}.{side}.mir")
        meta = dict(source=SOURCE, before=paths[0].name, after=paths[1].name, parts=[dict(name=part, functions=list(REAL))])
        (root / "index.json").write_text(json.dumps(dict(files={"legalize-store": meta})))
        again = out.parents[1] / (part + ".replay")
        again.mkdir()
        (again / "stdout").write_text(json.dumps(replay))
        (again / "stderr").write_text("")
        (again / "code").write_text("0")
        (out.parent / "code").write_text(str(run.returncode))
        (out.parent / "stderr").write_text(run.stderr)
        rows, bad = workloads.judge(root)
        self.assertEqual(bad, [])
        self.assertEqual(rows[0]["replayed"], 3)
        edit(out, "report.json", lambda d: d["functions"][next(iter(REAL))].update(entryPolicy="gmir-entry-v1"))
        self.assertTrue(workloads.judge(root)[1])

    def withdrawn(self, name, folder, request):
        old = json.loads((FIXTURES / "withdrawn.json").read_text())[name]
        inputs = old["inputs"]
        self.assertEqual(inputs, {"$vgpr0_vgpr1": 1 << 63, "$vgpr2_vgpr3_vgpr4_vgpr5[0:4xi32]": 0})
        self.assertEqual(len({x["location"] for x in request["entry"]["inputs"]} - inputs.keys()), 3)
        # Try the archived execution under the current contract. Rebuild the plan without a proof.
        path = self.copy_evidence(folder)
        def read(name):
            return json.loads((path / f"{name}.json").read_bytes())
        proof = read("function")
        refutation = schema.stamp("FunctionRefutation/v1", **old, theorem="¬ " + proof["theorem"],
                                  **{k: proof[k] for k in ("conclusion", "contractHash", "graphs", "programs", "lean", "axioms")})
        plan = proofplan.build(read("alignment"), request, read("coverage"), read("regions")["regions"],
                               read("relations"), read("instances")["instances"])
        (path / "memory.json").unlink()
        (path / "function.json").unlink()
        (path / "refutation.json").write_bytes(canonical(refutation) + b"\n")
        (path / "proof-plan.json").write_bytes(canonical(plan) + b"\n")
        reseal(path)
        with self.assertRaisesRegex((RegionError, region_replay.proof.Rejected), "Lean did not confirm the counterexample"):
            region_replay.strict(path)

    def witness(self, name, folder, slots, answer):
        proof = json.loads((folder / "refutation.json").read_bytes())
        inputs, memory = proof["inputs"], proof["memory"]
        self.assertEqual(inputs, answer["inputs"])
        self.assertEqual(answer["ends"], dict(old="returns", new="returns"))
        self.assertEqual(inputs.keys(), {x["location"] for x in slots})
        for x in slots:
            v = inputs[x["location"]]
            self.assertTrue(type(v) is int and 0 <= v < 1 << int(x["type"][1:]))
        addr = inputs["$vgpr0_vgpr1"]
        self.assertLessEqual(addr + 4, 1 << 64)
        self.assertIn([0, addr, 4, 2], memory["rows"])
        probes = {a - addr for store, a in memory["probes"] if store == 0}
        lanes = [inputs[f"$vgpr{i}"] & 255 for i in range(2, 6)]
        if name in ("strict_nsw", "freeze_word"):
            self.assertEqual(inputs["$vgpr3"], 0x7fffffff)
            defined = probes & {0, 2, 3}
            self.assertTrue(defined)
            if name == "freeze_word":
                word = memory["coins"][0][-2]  # Last instruction before the store.
                self.assertTrue(any((word >> (8 * i)) & 255 != lanes[i] for i in defined))
        else:
            # Read back only the observed bytes of this certificate's single legal input.
            a, b, c, d = lanes
            if name == "swap01":
                a, b = b, a
            word = (a & (254 if name == "mask254" else 255)) | (b << (9 if name == "shift9" else 8)) | (c << 16) | (d << 24)
            self.assertTrue(any((word >> (8 * i)) & 255 != lanes[i] for i in probes & set(range(4))))

    def copy_evidence(self, folder):
        out = Path(tempfile.mkdtemp(dir=folder.parents[2])) / "forged"
        shutil.copytree(folder.parents[1], out)
        return out / "evidence" / folder.name

    def reject(self, folder, file, change):
        path = self.copy_evidence(folder)
        edit(path, file, change)
        test_memory.Forged.seal(path)
        with self.assertRaises((RegionError, region_replay.proof.Rejected)):
            region_replay.strict(path)
