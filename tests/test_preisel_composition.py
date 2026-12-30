"""Pre-ISel F. Whole AMDGPU functions and the edge evidence consumed by strict replay."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import native_report
import region_fixtures as fx
import join_cases
import legal_mir
import mode_cases
import proof
import region_replay
from control_cases import branch, graph
from region_core.canon import RegionError, digest
from test_flags import environment, gmir, replay
from test_region_replay import edit, reseal

INPUTS = """bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%p:_(p1) = COPY $vgpr2_vgpr3
"""
INVERT = """%true:_(i1) = G_CONSTANT i1 true
%inv:_(i1) = G_XOR %c, %true
"""
END = "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"


def loop(new, fault=None, count="%one"):
    """The latch exchanges two live values. Both old values must survive the transfer."""
    init = "%x" if fault == "init" else "%y"
    latch = "%b" if fault == "latch" else "%a"
    store = "%b" if fault == "exit" else "%a"
    phis = ["%a:_(i32) = G_PHI %x(i32), %bb.0, %b(i32), %bb.2",
            f"%b:_(i32) = G_PHI {init}(i32), %bb.0, {latch}(i32), %bb.2"]
    if new:
        phis.reverse()
    jump = INVERT + branch("%inv", 3, 2) if new else branch("%c", 2, 3)
    return graph(INPUTS + f"""%zero:_(i32) = G_CONSTANT i32 0
%one:_(i32) = G_CONSTANT i32 1
G_BR %bb.1
bb.1:
{phis[0]}
{phis[1]}
%i:_(i32) = G_PHI {count}(i32), %bb.0, %next(i32), %bb.2
%c:_(i1) = G_ICMP intpred(ne), %i(i32), %zero
{jump}bb.2:
%next:_(i32) = G_SUB %i, %one
G_BR %bb.1
bb.3:
G_STORE {store}(i32), %p(p1) :: (store (s32), addrspace 1)
$vgpr0 = COPY %a(i32)
$vgpr1 = COPY %b(i32)
{END}""")


def conditional(new, fault=None):
    """One successor already has PHIs. Its incoming value belongs to the edge from bb.0."""
    jump = branch("%c", 1, 2)
    if new:
        jump = INVERT + branch("%inv", 2, 1)
        if fault == "mask":
            jump = jump.replace("i1 true", "i1 false")
        if fault == "guard":
            jump = branch("%c", 2, 1)
    incoming = "%y" if fault == "phi" else "%x"
    return graph(INPUTS + f"""%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y
{jump}bb.1:
G_BR %bb.2
bb.2:
%z:_(i32) = G_PHI {incoming}(i32), %bb.0, %y(i32), %bb.1
G_STORE %z(i32), %p(p1) :: (store (s32), addrspace 1)
S_ENDPGM 0""")


def mixed(new, wrong=False):
    """Integer control selects a floating-point store. Forward the stored value to the join."""
    jump = INVERT + branch("%inv", 2, 1) if new else branch("%c", 1, 2)
    load = "" if new else "%read:_(f32) = G_LOAD %p(p1) :: (load (f32), addrspace 1)\n"
    return graph(f"""bb.0:
%x:_(f32) = COPY $vgpr0
%n:_(i32) = COPY $vgpr1
%p:_(p1) = COPY $vgpr2_vgpr3
%zero:_(i32) = G_CONSTANT i32 0
%c:_(i1) = G_ICMP intpred(ne), %n(i32), %zero
{jump}bb.1:
%sum:_(f32) = nnan G_FADD %x, %x
G_STORE {"%x" if wrong else "%sum"}(f32), %p(p1) :: (store (f32), addrspace 1)
{load}G_BR %bb.2
bb.2:
%out:_(f32) = G_PHI %x(f32), %bb.0, {"%sum" if new else "%read"}(f32), %bb.1
$vgpr0 = COPY %out(f32)
S_ENDPGM 0, implicit $vgpr0""")


def chain(new, wrong=False):
    """Two mask folds with a shared XOR between them. The first result is also live at return."""
    first = "%b = G_AND %x, #15" if new else "%a = G_AND %x, #255\n%b = G_AND %a, #15"
    second = "%e = G_AND %m, #7" if new else "%d = G_AND %m, #127\n%e = G_AND %d, #7"
    if wrong:
        first = "%b = G_AND %x, #7"
    return graph(f"""bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
{first}
%u = G_ADD %y, %x
%m = G_XOR %b, %y
G_BR %bb.1
bb.1:
{second}
%r = G_XOR %e, %u
$vgpr0 = COPY %r(i32)
$vgpr1 = COPY %b(i32)
{END}""")


def cases():
    base = join_cases.build()
    pairs = {n: base[n] for n in ("join_edge_and_mask", "join_edge_only", "arm_unreachable", "arm_reachable")}
    pairs.update(
        chain=(chain(False), chain(True), "PROVED"),
        live_bit=(chain(False), chain(True, wrong=True), "REFUTED"),
        conditional=(conditional(False), conditional(True), "PROVED"),
        mixed=(mixed(False), mixed(True), "PROVED"),
        wrong_store=(mixed(False), mixed(True, wrong=True), "REFUTED"),
        rotate=(loop(False, count="%x"), loop(True, count="%x"), "PROVED"),
        once=(loop(False), loop(True), "PROVED"))
    for fault in ("guard", "mask", "phi"):
        pairs["wrong_" + fault] = conditional(False), conditional(True, fault), "REFUTED"
    for fault in ("init", "latch", "exit"):
        pairs["wrong_" + fault] = loop(False), loop(True, fault), "REFUTED"
    return pairs


def snapshots(pairs):
    return [mode_cases.moded({n: (p[k], "preservesign" if n in ("mixed", "wrong_store") else None)
                              for n, p in pairs.items()}) for k in (0, 1)]


def read(path, name):
    return json.loads((path / name).read_bytes())


def evidence(out, name):
    folder, = out.glob("evidence/*-" + name)
    return folder


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.pairs = cases()
        cls.out = cls.root / "out"
        cls.report = cls.compare(cls.out, cls.pairs, "--no-cache")

    @classmethod
    def compare(cls, out, pairs, *options):
        paths = [cls.root / (out.name + suffix) for suffix in (".old.mir", ".new.mir")]
        for path, text in zip(paths, snapshots(pairs), strict=True):
            if failure := legal_mir.errors(fx.LLC, text):
                raise AssertionError(failure)
            path.write_text(text)
        env = environment({"GMIR_CACHE": str(cls.root / "proofs"), "GMIR_COMPOSERS": "4"})
        run = gmir("diff", *paths, "--forward", *options, "--output", out, env=env)
        native_report.completed(run)
        return read(out, "report.json")

    def test_strict_claims(self):
        code, checked, err = replay(self.out)
        self.assertEqual(code, 0, err)
        self.assertEqual(checked["status"], "ACCEPTED")
        answers = {x["name"]: x for x in native_report.manifests(self.out, checked)}
        self.assertEqual(len(native_report.manifests(self.out, checked)), len(self.pairs))
        self.assertEqual(answers.keys(), self.pairs.keys())
        rows = self.report["functions"]
        self.assertEqual(rows.keys(), self.pairs.keys())
        for name, (_, _, want) in self.pairs.items():
            with self.subTest(name=name):
                row, again = rows[name], answers[name]
                proved = want == "PROVED"
                basis = "function-theorem" if proved else "function-refutation"
                self.assertEqual((row["scope"], row["status"], row["basis"]), ("Function", want, basis), row)
                self.assertEqual(again["status"], "ACCEPTED")
                self.assertEqual(again["claim"], dict(status=want, basis=basis, conclusion="behavioral_refinement"))
                folder = evidence(self.out, name)
                contract = read(folder, "contract.json")
                record = read(folder, "function.json" if proved else "refutation.json")
                graphs = {s: read(folder, f"graph.{s}.json") for s in ("old", "new")}
                self.assertEqual(record["graphs"], {s: digest(g) for s, g in graphs.items()})
                self.assertEqual(row["semanticKey"], region_replay.function_key(contract, graphs))
                self.assertEqual(record["contractHash"], digest(contract))
                self.assertIn("GMIR.EntryContract.Holds", record["theorem"])
                self.assertLessEqual(set(record["axioms"]), {"propext", "Classical.choice", "Quot.sound"})
                self.assertIn("composition" if proved else "refutation", again["rechecked"])
                for view in (row, again):
                    self.assertEqual(view["direction"], "new_refines_old")
                    self.assertEqual(view["contractHash"], digest(contract))
                    fun = view["function"]
                    self.assertEqual((fun["status"], fun["theorem"]), (want, record["theorem"]))
                    if not proved:
                        self.assertEqual(fun["inputs"], record["inputs"])
                    if any(line.startswith("G_STORE ") for line in self.pairs[name][0]):
                        self.assertIn("memory-interference:no-other-agent", fun["assumptions"])
                        self.assertIn("MemoryProgram.", fun["theorem"])
                if name == "wrong_store":
                    self.assertIn("FPMemoryProgram.RefutedIdleOn", record["theorem"])
                if name == "mixed":
                    self.assertIn("FPMemoryProgram.RefinesOn", record["theorem"])

    def reject(self, name, file, change, reason):
        import test_memory

        source = evidence(self.out, name)
        path = shutil.copytree(source, Path(tempfile.mkdtemp(dir=source.parent)) / source.name)
        edit(path, file, change)
        if file == "memory.json":
            test_memory.Forged.seal(path)
        else:
            reseal(path)
        with self.assertRaisesRegex((RegionError, proof.Rejected), reason):
            region_replay.strict(path)

    @native_report.retired(native_report.DOCUMENTS)
    def test_predecessors_and_reachability(self):
        self.assertGreaterEqual(len(self.report["functions"]["chain"]["regions"]), 2)
        # The only differing bit of the first result is masked away in bb.1.
        # Its second user still observes it.
        witness = read(evidence(self.out, "live_bit"), "refutation.json")
        self.assertEqual(witness["inputs"]["$vgpr0"] & 8, 8)
        name = "join_edge_and_mask"
        doc = read(evidence(self.out, name), "composition.json")
        self.assertCountEqual([x["from"] for x in doc["joins"]], [1, 2])
        self.reject(name, "composition.json", lambda d: d["joins"][0].update({"from": 0}),
                    "composition fact without a reason")
        # The changed arm requires both x < 5 and x > 3. A local difference at x = 0 cannot refute it.
        witness = read(evidence(self.out, "arm_reachable"), "refutation.json")
        self.assertEqual(witness["inputs"]["$vgpr0"], 4)
        self.reject("arm_reachable", "refutation.json", lambda d: d["inputs"].update({"$vgpr0": 0}),
                    "refutation|Lean rejected")

    @native_report.retired(native_report.DOCUMENTS)
    def test_edge_proofs(self):
        for name, block in (("conditional", 0), ("mixed", 0), ("rotate", 1)):
            doc = read(evidence(self.out, name), "memory.json")
            self.assertEqual(doc["blocks"][block]["steps"][-1]["rule"], "invert")
            yes, no = doc["edgeProofs"][block]
            self.assertEqual([yes["targetSlot"], no["targetSlot"]], [1, 0])
            self.assertEqual([yes["targetGuard"][-1], no["targetGuard"][-1]], [False, True])
            if not block:
                self.assertEqual((len(yes["newPhi"]), len(no["newPhi"])), (0, 1))
        self.reject("conditional", "memory.json", lambda d: d["edgeProofs"][0][1].update(targetSlot=1), "edgeProofs")
        self.reject("conditional", "memory.json", lambda d: d["edgeProofs"][0][1]["newPhi"].clear(), "edgeProofs")
        # The inversion must actually consume the original pair of instructions.
        self.reject("rotate", "memory.json", lambda d: d["blocks"][1]["steps"][-1].update(rule="newOnly"),
                    "memory step size")

    def test_loop_duties(self):
        path = evidence(self.out, "rotate")
        duties = read(path, "relations.json")["obligations"]
        self.assertCountEqual([x["kind"] for x in duties],
                              ["init", "guard", "body", "backedge", "progress", "exit", "frame"])
        self.assertTrue(all(x["status"] == "checked" and x["evidence"]["digest"] for x in duties))
        edges = read(path, "memory.json")["edgeProofs"]
        for role, b, slot in (("init", 0, 0), ("backedge", 2, 0), ("exit", 1, 1)):
            with self.subTest(role=role):
                self.assertEqual(edges[b][slot]["duties"], [[role, 1]])
                self.reject("rotate", "memory.json", lambda d: d["edgeProofs"][b][slot]["duties"].clear(), "edgeProofs")
                k, = [i for i, x in enumerate(duties) if x["kind"] == role]
                self.reject("rotate", "relations.json", lambda d: d["obligations"].pop(k), "relations.obligations")
        left, right, _ = edges[2][0]["newPhi"]
        self.assertEqual((left[2][1], right[2][1]), (right[1], left[1]))

        def stale(doc):
            doc["edgeProofs"][2][0]["newPhi"][1][2][1] = right[1]

        def unproved(doc):
            # Reordering the PHIs exchanged these register numbers. No predecessor gives this pair.
            doc["relations"][doc["gamma"][1]].append([32, left[1], left[1]])

        self.reject("rotate", "memory.json", stale, "edgeProofs")
        self.reject("rotate", "memory.json", unproved, "Lean rejected")

    def test_cache(self):
        from region_core.profiles import cache_domain
        from region_core.store import ProofCache

        pairs = {"chain": self.pairs["chain"]}
        cold = self.compare(self.root / "cold", pairs)
        warm = self.compare(self.root / "warm", pairs)
        self.assertEqual(cold["cache"]["hits"], 0)
        self.assertGreater(warm["cache"]["hits"], 0)
        total = self.compare(self.root / "total", pairs, "--total")
        self.assertEqual(total["cache"]["hits"], 0)
        original = cold["functions"]["chain"]
        path = evidence(self.root / "cold", "chain")
        domain = cache_domain(read(path, "contract.json"))
        other = cache_domain(read(evidence(self.root / "total", "chain"), "contract.json"))
        self.assertNotEqual(domain, other)
        compared = 0
        for cert in (self.root / "proofs").rglob("*.cert"):
            entry = json.loads(cert.read_bytes())
            premises = entry["premises"]
            if premises["domains"] != [domain]:
                continue
            cache = ProofCache(self.root / "proofs", cert.parent.name)
            self.assertEqual(cache.get(cert.stem, entry["dag"], premises=premises), entry)
            for field in premises:
                incomplete = {k: v for k, v in premises.items() if k != field}
                self.assertIsNone(cache.get(cert.stem, entry["dag"], premises=incomplete))
            self.assertIsNone(cache.get(cert.stem, entry["dag"], premises=dict(premises, domains=[other])))
            compared += 1
        self.assertGreater(compared, 0)
        (self.root / "proofs").rename(self.root / "saved")
        for mode, report in (("cold", cold), ("warm", warm), ("total", total)):
            row = report["functions"]["chain"]
            self.assertEqual(row["status"], "PROVED")
            again, = region_replay.strict(self.root / mode)["manifests"]
            self.assertEqual(again["function"]["theorem"], row["function"]["theorem"])
            self.assertEqual(again["contractHash"], row["contractHash"])
            for key in ("semanticKey", "contractHash"):
                self.assertEqual(row[key] == original[key], mode != "total")
        self.assertEqual(read(evidence(self.root / "warm", "chain"), "function.json"), read(path, "function.json"))
