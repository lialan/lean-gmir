"""The memory part of the comparison contract (Phase 2.8, 28G06), in `gmir diff` and in strict replay.

A pair with a memory effect names its model, scope, interference assumption, observation policy and address spaces. If each
effect has a model, the part also has the observation, and Lean decides the function. Else the pair gets no function
verdict. docs/phase28/architecture.md has the text.
"""
import copy
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import legal_pairs
import memory_cases
import native_report
import region_fixtures as fx
import region_memory
import region_memory_search
import region_program
from region_core import contract as contracts
from region_core.canon import RegionError, digest, loads
from region_replay import project, semantic_profile
from slots import each
from test_region_replay import edit, rebuild, reseal
from test_region_report import replay
from test_regions import gmir

PART = dict(model="sequential", modelVersion=3, scope="one-execution-context", interference="no-other-agent",
            observation="returns-and-final-memory", alias="unknown-without-proof", validity="checked-at-each-access", bytes="defined-or-poison",
            stores=region_memory.MODEL["stores"], constants=region_memory.MODEL["constants"], aliases=region_memory.MODEL["aliases"],
            objects=region_memory.MODEL["objects"], copies=region_memory.MODEL["copies"],
            accesses="unmodeled",
            layout="little-endian", addressSpaces=[
                dict(space=0, pointer=64, index=64, null="0", mayAlias=[0, 1, 3, 4, 5]),
                dict(space=1, pointer=64, index=64, null="0", mayAlias=[0, 1, 4]),
                dict(space=3, pointer=32, index=32, null="-1", mayAlias=[0, 3]),
                dict(space=4, pointer=64, index=64, null="0", mayAlias=[0, 1, 4]),
                dict(space=5, pointer=32, index=32, null="-1", mayAlias=[0, 5])])
# What a pair has in addition if each effect has a model.
OBSERVED = dict(accesses="modeled", observed="each byte of each address space at a return", spaces=[1], pointers=[64], premises=[], frames=[])
LOAD = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = {}(load ({}), align 4, addrspace 1)", "%2:_(i32) = G_CONSTANT i32 {}",
        "%3:_(i32) = G_{} %1, %2", "$vgpr16 = COPY %3(i32)"]
STORE = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2", "%2:_(i32) = G_CONSTANT i32 0", "%3:_(i32) = G_ADD %1, %2",
         "G_STORE %3(i32), %0(p1) :: ({}store (s32), addrspace 1)", "$vgpr16 = COPY %1(i32)"]


def load(op, constant, *, what="G_LOAD %0(p1) :: ", ty="s32"):
    text = list(LOAD)
    text[1] = text[1].format(what, ty)
    text[2] = text[2].format(constant)
    text[3] = text[3].format(op)
    return text


def store(flags="", keep=True):
    text = [x.format(flags) for x in STORE]
    return text if keep else text[:4] + text[5:]


def order(op, *rest):
    """An atomic access or a fence beside a change that is correct without it."""
    text = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2", *rest, "%2:_(i32) = G_CONSTANT i32 0",
            f"%3:_(i32) = G_{op} %1, %2", "$vgpr16 = COPY %3(i32)"]
    return text


ATOMIC = "%4:_(i32) = G_ATOMICRMW_ADD %0(p1), %1 :: ({}load store {} (s32), addrspace 1)"
POINTER = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i64) = G_CONSTANT i64 {}", "%2:_(p1) = G_PTR_ADD %0, %1(i64)", "$vgpr0_vgpr1 = COPY %2(p1)"]
# Name to (old, new). Only the pairs in `PURE`, which have no memory effect, and in `MODELED` may get a function verdict.
PAIRS = {
    "after_a_load": (load("ADD", 0), load("SUB", 0)),
    "zero_extension": (load("AND", 255, what="G_ZEXTLOAD %0(p1) :: ", ty="s8"), load("OR", 0, what="G_ZEXTLOAD %0(p1) :: ", ty="s8")),
    "volatile_load": (load("ADD", 0, what="G_LOAD %0(p1) :: ").copy(), load("SUB", 0)),
    "store_removed": (store(), store(keep=False)),
    "store_added": (store(keep=False), store()),
    "volatile_store_removed": (store("volatile "), store(keep=False)),
    "atomic": tuple(order(op, ATOMIC.format("", "monotonic")) for op in ("ADD", "SUB")),
    "atomic_scope": tuple(order(op, ATOMIC.format("", 'syncscope("agent") seq_cst')) for op in ("ADD", "SUB")),
    "volatile_atomic": tuple(order(op, ATOMIC.format("volatile ", "seq_cst")) for op in ("ADD", "SUB")),
    "atomic_removed": (order("ADD", ATOMIC.format("", "monotonic")), order("ADD")),
    "atomic_load": tuple(load(op, 0, what="G_LOAD %0(p1) :: ", ty="s32").copy() for op in ("ADD", "SUB")),
    "fence": tuple(order(op, "G_FENCE 5, 3") for op in ("ADD", "SUB")),
    "fence_removed": (order("ADD", "G_FENCE 7, 1"), order("ADD")),
    "pointer_only": ([x.format(4) for x in POINTER], [x.format(4) for x in POINTER[:2]] + ["%3:_(i64) = G_CONSTANT i64 0",
                     "%4:_(p1) = G_PTR_ADD %0, %3(i64)", "%2:_(p1) = G_PTR_ADD %4, %1(i64)", POINTER[3]]),
    "add_zero": (fx.block("%a = G_ADD %x, #0\n%r = G_XOR %a, %y", "%r"), fx.block("%r = G_XOR %x, %y", "%r")),
    "add_one": (fx.block("%a = G_ADD %x, #1\n%r = G_XOR %a, %y", "%r"), fx.block("%r = G_XOR %x, %y", "%r")),
}
PAIRS["volatile_load"] = tuple([x.replace("(load", "(volatile load") for x in side] for side in PAIRS["volatile_load"])
PAIRS["atomic_load"] = tuple([x.replace("(load (s32)", "(load acquire (s32)") for x in side] for side in PAIRS["atomic_load"])
PURE = {"add_zero": "PROVED", "add_one": "REFUTED", "pointer_only": "PROVED"}
# Each effect has a model. The proof of `after_a_load` needs the certificate of its region. The proof of `zero_extension` needs
# only the known bits of the load.
MODELED = {"after_a_load": "PROVED", "zero_extension": "PROVED", "store_removed": "REFUTED", "store_added": "REFUTED"}
# The gaps of the memory events by the first words of the name. Every other pair with an effect has `memory-effect`.
EVENTS = {"volatile": "volatile-effect", "atomic": "atomic-effect", "fence": "fence-effect"}
# The reason why the reader gives a pair no observation, if it is not `volatile-effect`.
REASONS = dict(dict.fromkeys(("atomic", "atomic_scope", "atomic_removed", "fence", "fence_removed"), "unmodeled-memory-opcode"),
               atomic_load="atomic-effect")


def documents(name):
    """(graphs, profiles, contract) of a pair, as the pipeline makes them. No command and no Lean."""
    texts = [legal_pairs.text({name: side}) for side in PAIRS[name]]
    rows = [project(x, name, s, other=lambda o=o: o) for x, s, o in zip(texts, ("old", "new"), texts[::-1])]
    graphs, profiles = [r[2] for r in rows], [r[1] for r in rows]
    made = contracts.build(*graphs, profiles, semantic_profile(*graphs),
                           memory=region_memory.contract(graphs[0].doc, graphs[1].doc, profiles))
    return dict(old=graphs[0].doc, new=graphs[1].doc), profiles, made


def diff(root, name, sides):
    paths = [root / f"{name}.{k}.mir" for k in ("before", "after")]
    for path, text in zip(paths, sides, strict=True):
        path.write_text(text)
    run = gmir("diff", *paths, "--forward", "--output", root / name)
    native_report.completed(run)
    report = json.loads((root / name / "report.json").read_text())
    index = json.loads((root / name / "run.json").read_text())
    where = {x["function"]: root / name / x["path"] for x in index["manifests"]}
    return report["functions"], where


class Contract(unittest.TestCase):
    """The production entry."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.rows, cls.where = diff(cls.root, "all", [legal_pairs.text({n: p[k] for n, p in PAIRS.items()}) for k in (0, 1)])

    def part(self, name, where=None):
        return loads(((where or self.where)[name] / "contract.json").read_bytes()).get("memory")

    @native_report.retired(native_report.DOCUMENTS)
    def test_each_pair_with_an_effect_names_the_model(self):
        for name in PAIRS:
            with self.subTest(name):
                want = dict(PART, accesses="none") if name == "pointer_only" else None if name in PURE else (
                    dict(PART, **OBSERVED) if name in MODELED else PART)
                if name == "zero_extension":
                    want["readExtent"] = "source-load-readable-through-alignment"
                self.assertEqual(self.part(name), want)

    def test_a_row_names_the_assumptions_of_the_memory_claim(self):
        for name, row in self.rows.items():
            with self.subTest(name):
                expected = [] if name in PURE else ["memory-interference:no-other-agent", "memory-bytes:defined-or-poison"]
                if any(x["origin"] == "physicalLiveIn" for x in row["entry"]["inputs"]):
                    expected.append("entry:gmir-entry-v2")
                self.assertEqual(row["assumptions"], expected)

    @native_report.retired(native_report.DOCUMENTS)
    def test_an_event_has_the_order_the_volatile_flag_and_the_fence(self):
        want = dict(after_a_load=("memory-effect", False, [], False), volatile_load=("memory-effect", True, [], False),
                    atomic=("atomic-effect", False, ["monotonic"], False),
                    atomic_scope=("atomic-effect", False, ["syncscope", "seq_cst"], False),
                    volatile_atomic=("atomic-effect", True, ["seq_cst"], False), atomic_load=("atomic-effect", False, ["acquire"], False),
                    fence=("fence-effect", False, ["release"], True), fence_removed=("fence-effect", False, ["seq_cst"], True))
        for name, row in want.items():
            with self.subTest(name):
                graph = loads((self.where[name] / "graph.old.json").read_bytes())
                event, = [e for i in graph["instrs"] if i["effects"] for e in i["effects"]["events"]]
                self.assertEqual((event["kind"], event["volatile"], event["orders"], event["fence"]), row)

    def test_an_opcode_with_another_gap_is_an_access_too(self):
        """No event says so, because the reader gives these opcodes another gap. A later stage removes that gap."""
        def graph(op):
            return dict(instrs=[dict(opKey=op, effects=None)])
        for op in ("G_MEMCPY", "G_MEMCPY_INLINE", "G_MEMMOVE", "G_MEMSET", "G_BZERO", "G_INDEXED_LOAD", "G_ATOMIC_CMPXCHG", "G_FENCE",
                   "G_INTRINSIC_W_SIDE_EFFECTS intrinsic(@llvm.x)", "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS", "G_SI_CALL", "SI_CALL",
                   "INLINEASM", "S_BARRIER", "G_TRAP", "G_VAARG", "G_PREFETCH"):
            self.assertTrue(region_memory.has_effect(graph(op)), op)
        for op in ("G_PTR_ADD", "G_ADD", "COPY", "phi", "S_ENDPGM:0", "G_INTRINSIC intrinsic(@llvm.x)", "G_FRAME_INDEX %stack.0", "br"):
            self.assertFalse(region_memory.has_effect(graph(op)), op)

    def test_only_a_pair_with_a_model_of_each_effect_gets_a_function_verdict(self):
        """A store that only one side has is an effect too: nothing removes it, and nothing takes it as a pure operation."""
        for name, row in self.rows.items():
            with self.subTest(name):
                if name in PURE:
                    self.assertEqual(row["status"], PURE[name])
                    continue
                if name in MODELED:
                    self.assertEqual((row["status"], row["scope"]), (MODELED[name], "Function"))
                    self.assertIn("memory-effect", {g["name"] for g in row["gaps"]})
                    continue
                self.assertNotIn(row["status"], ("PROVED", "REFUTED", "NO_GMIR_CHANGE"))
                self.assertFalse({"function.json", "refutation.json"} & {p.name for p in self.where[name].iterdir()})
                gaps = {g["name"] for g in row["gaps"]}
                self.assertEqual(gaps & {"memory-effect", *EVENTS.values()}, {EVENTS.get(name.partition("_")[0], "memory-effect")})

    def test_the_part_follows_the_target(self):
        """A space without a stated width, another target and a missing or a different layout have no interpretation."""
        # Two equal functions, so no command needs a proof. The contract is that of each other pair with these layouts.
        text = [legal_pairs.text(dict(f=PAIRS["after_a_load"][0]))] * 2

        def part(change):
            name, a, b = change
            new = [x.replace(a, b) for x in text]
            rows, where = diff(self.root, name, new)
            return new != text, rows["f"]["status"], self.part("f", where), loads((where["f"] / "manifest.json").read_bytes())["contractHash"]
        found = each(part, [("no-local", "-p3:32:32", ""), ("non-integral", "-A5", "-A5-ni:1"), ("big", '"e-p:', '"E-p:')])
        for changed, status, *_ in found:
            self.assertTrue(changed)
            self.assertEqual(status, "NO_GMIR_CHANGE")
        no_local, non_integral, big = (x[2] for x in found)
        # Each part of the target is in the identity of a claim.
        _, where = diff(self.root, "plain", text)
        plain = loads((where["f"] / "manifest.json").read_bytes())["contractHash"]
        self.assertEqual(len({plain, *(x[3] for x in found)}), 4)
        self.assertEqual([(x["space"], x["mayAlias"]) for x in no_local["addressSpaces"]], [(0, [0, 1, 4, 5]), (1, [0, 1, 4]), (4, [0, 1, 4]), (5, [0, 5])])
        self.assertEqual([x["space"] for x in non_integral["addressSpaces"]], [0, 3, 4, 5])
        self.assertEqual((big["layout"], big["addressSpaces"]), ("big-endian", PART["addressSpaces"]))
        # Either byte order is modeled. The load in space 1 still needs its pointer width.
        self.assertEqual(["observed" in x for x in (no_local, non_integral, big)], [True, False, True])
        # `gmir diff` refuses two targets. Each other caller of the contract gets no interpretation, from no side.
        graphs, _, _ = documents("after_a_load")
        sides = graphs["old"], graphs["new"]
        header = "define void @after_a_load()"
        one, two = (dict(provenance=dict(machine=dict(triple="amdgcn-amd-amdhsa", datalayout=x, function=header))) for x in (fx.LAYOUT, fx.LAYOUT.replace("-p3:32:32", "")))
        self.assertEqual(region_memory.contract(*sides, [one, one]), dict(PART, **OBSERVED))
        for pair in ([one, two], [two, one]):
            other = region_memory.contract(*sides, pair)
            self.assertEqual((other["layout"], other["addressSpaces"]), ("unknown", []))
            self.assertNotIn("observed", other)

    @native_report.retired(native_report.DOCUMENTS)
    def test_each_value_is_in_the_identity(self):
        made = loads((self.where["after_a_load"] / "contract.json").read_bytes())
        manifest = loads((self.where["after_a_load"] / "manifest.json").read_bytes())
        self.assertEqual(manifest["contractHash"], digest(made))
        seen = {digest(made)}
        whole = dict(PART, **OBSERVED)
        for key, value in whole.items():
            other = copy.deepcopy(made)
            other["memory"][key] = value[:-1] if key == "addressSpaces" else "other"
            seen.add(digest(other))
        self.assertEqual(len(seen), 1 + len(whole))


@fx.real_library_check
class Model(unittest.TestCase):
    """The two kinds of the part and the proposal for each pair."""

    def test_memory_timeout_is_inconclusive(self):
        from test_region_realign import run

        reason = "verifier-timeout: Lean exceeded the time limit"
        with tempfile.TemporaryDirectory() as tmp, patch.object(
                region_memory, "run_lean", side_effect=region_program.Rejected(reason)) as check:
            row, path, _ = run(Path(tmp), "zero_extension", PAIRS["zero_extension"])
            check.assert_called()
            self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", "verifier-timeout"))
            self.assertEqual(row["function"], dict(status="UNKNOWN", reason=reason))
            for file in ("memory.json", "function.json", "refutation.json"):
                self.assertFalse((path / file).exists())

    def test_the_rule_for_claims(self):
        for name in PAIRS:
            with self.subTest(name):
                graphs, profiles, made = documents(name)
                open_ = name not in PURE and name not in MODELED
                self.assertEqual(contracts.memory_gaps(made), ["memory-semantics"] if open_ else [])
                self.assertEqual(contracts.observes_memory(made), name in MODELED)
                reason = region_memory.gap(graphs["old"], graphs["new"], profiles)
                self.assertEqual(reason and reason.partition(":")[0], REASONS.get(name, "volatile-effect") if open_ else None)

    def test_an_opcode_without_an_event_blocks_each_claim(self):
        """The other effects of the pair have a model, so the contract has the observation. It permits no claim."""
        graphs, profiles, made = documents("store_removed")
        self.assertEqual((made["memory"]["accesses"], contracts.memory_gaps(made)), ("modeled", []))
        row = next(x for x in graphs["old"]["instrs"] if x["opKey"] == "COPY")
        graphs["old"]["instrs"].append(dict(row, id="extra", opKey="G_BZERO", defs=[], reads=[], writes=[], effects=None))
        memory = region_memory.contract(graphs["old"], graphs["new"], profiles)
        self.assertEqual(memory["accesses"], "unmodeled")
        self.assertEqual(contracts.memory_gaps(dict(made, memory=memory)), ["memory-semantics"])

    def test_composition_without_region_certificates(self):
        """Without the records of the regions there is no certificate, so the search has no proof of `after_a_load`."""
        for name in MODELED:
            with self.subTest(name):
                graphs, _, made = documents(name)
                if name == "zero_extension":
                    doc = region_memory_search.compose(graphs, made)
                    self.assertEqual(doc["schema"], "MemoryComposition/v1")
                    self.assertTrue(doc["blocks"])
                else:
                    with self.assertRaises(region_memory_search.Failure):
                        region_memory_search.compose(graphs, made)

    def test_the_search_proposes_no_wrong_verdict(self):
        for name, status in MODELED.items():
            with self.subTest(name):
                graphs, _, made = documents(name)
                found = region_memory_search.refutation(graphs, made)
                self.assertEqual(bool(found), status == "REFUTED")
                if found:
                    region_memory.check_refutation(graphs, *found, made)

    def test_only_the_store_changes_the_zero_word(self):
        for name, status in MODELED.items():
            with self.subTest(name):
                graphs, _, made = documents(name)
                inputs = {"$vgpr0_vgpr1": 4096}
                if status == "REFUTED":
                    # Only the store writes a 1 to the low byte of the zero word.
                    inputs["$vgpr2"] = 1
                    region_memory.check_refutation(graphs, *memory_cases.word_witness(inputs), made)
                else:
                    with self.assertRaisesRegex(region_program.Rejected, "Lean did not confirm"):
                        region_memory.check_refutation(graphs, *memory_cases.word_witness(inputs), made)

    def test_no_claim_for_another_byte_order(self):
        """Changing only the memory order must not override the two target profiles."""
        graphs, _, made = documents("store_removed")
        region_memory.programs(graphs, made)
        for change in (dict(layout="big-endian"), dict(layout="unknown")):
            with self.assertRaises(RegionError):
                region_memory.programs(graphs, dict(made, memory=dict(made["memory"], **change)))


class Interpretation(unittest.TestCase):
    LAYOUT = ("e-m:e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-"
              "i64:64-n32:64-S32-A5-G1-ni:7:8:9")

    def test_the_complete_layout(self):
        self.assertEqual(region_memory.pointers(self.LAYOUT), {0: (64, 64), 1: (64, 64), 2: (32, 32), 3: (32, 32), 4: (64, 64), 5: (32, 32), 6: (32, 32)})
        for triple in ("amdgcn-amd-amdhsa", "amdgpu9.00-amd-amdhsa", "amdgpu6.00-mesa-mesa3d", "amdgcn--"):
            self.assertEqual(region_memory.interpretation(self.LAYOUT, triple), PART["addressSpaces"], triple)

    def test_what_has_no_interpretation(self):
        for layout, triple in ((self.LAYOUT, "aarch64-linux-gnu"), (self.LAYOUT, "r600--"), (self.LAYOUT, ""), ("", "amdgcn-amd-amdhsa")):
            self.assertEqual(region_memory.interpretation(layout, triple), [], triple)
        narrow = region_memory.interpretation(self.LAYOUT.replace("-p1:64:64", "-p1:64:64:64:32"), "amdgcn-amd-amdhsa")
        self.assertEqual([x["space"] for x in narrow], [0, 3, 4, 5])

    def test_the_alias_table_is_symmetric(self):
        table = region_memory.MAY_ALIAS
        self.assertEqual(table.keys(), region_memory.SPACES.keys())
        self.assertEqual({(a, b) for a in table for b in table[a]}, {(b, a) for a in table for b in table[a]})


@fx.real_library_check
class Replay(unittest.TestCase):
    """Strict replay makes the part again from the stored MIR. The digests of each forged directory are correct."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.names = {}
        names = "after_a_load", "volatile_load", "store_removed", "add_zero", "add_one"
        for name, (_, where) in zip(names, each(lambda n: diff(cls.root, n, [legal_pairs.text({n: x}) for x in PAIRS[n]]), names)):
            cls.names[name] = where[name].name

    def forge(self, name, case):
        """A copy of the output of a pair, and the directory of its evidence."""
        out = self.root / case
        shutil.copytree(self.root / name, out)
        return out, out / "evidence" / self.names[name]

    def refused(self, *cases):
        """Each case is an output and the words of its refusal. The index is sealed again: only the examined rule refuses."""
        for out, *_ in cases:
            self.seal(out)
        for (out, *words), (code, _, error) in zip(cases, each(lambda c: replay(c[0]), cases)):
            with self.subTest(out.name):
                self.assertNotEqual(code, 0)
                self.assertIn("REPLAY_REJECTED", error)
                for word in words:
                    self.assertIn(word, error)

    @staticmethod
    def seal(out):
        index = json.loads((out / "run.json").read_text())
        for row in index["manifests"]:
            row["sha256"] = hashlib.sha256((out / row["path"] / "manifest.json").read_bytes()).hexdigest()
        (out / "run.json").write_text(json.dumps(index, separators=(",", ":"), sort_keys=True) + "\n")

    def test_the_original_directories(self):
        for name, (code, answer, error) in zip(self.names, each(lambda n: replay(self.root / n), self.names)):
            with self.subTest(name):
                self.assertEqual((code, answer and answer["status"]), (0, "ACCEPTED"), error)

    @native_report.retired(native_report.DOCUMENTS)
    def test_another_value(self):
        """28D13 needs this for each value. The values outside the schema are refused by the schema."""
        # The rule for claims reads `accesses`, so "none" would permit a verdict.
        changes = dict(accesses=lambda m: m.update(accesses="none"), unmodeled=lambda m: m.update(accesses="unmodeled"),
                       layout=lambda m: m.update(layout="big-endian"), unknown=lambda m: m.update(layout="unknown"),
                       null=lambda m: m["addressSpaces"][2].update(null="0"),
                       width=lambda m: m["addressSpaces"][2].update(pointer=64), alias=lambda m: m["addressSpaces"][1].update(mayAlias=[1]),
                       fewer=lambda m: m["addressSpaces"].pop(),
                       observed=lambda m: m.pop("observed"), accessed=lambda m: m["spaces"].pop(), pointers=lambda m: m["pointers"].pop())
        cases = []
        for case, change in changes.items():
            out, where = self.forge("after_a_load", "value-" + case)
            edit(where, "contract.json", lambda d, change=change: change(d["memory"]))
            rebuild(where)
            cases.append((out, "contract.memory"))
        for value in ("none", "modeled"):
            out, where = self.forge("volatile_load", "open-" + value)
            edit(where, "contract.json", lambda d, value=value: d["memory"].update(accesses=value))
            rebuild(where)
            cases.append((out, "contract.memory"))
        for key in region_memory.MODEL:
            out, where = self.forge("after_a_load", "word-" + key)
            value = 1 if key == "modelVersion" else "concurrent"
            edit(where, "contract.json", lambda d, key=key, value=value: d["memory"].update({key: value}))
            rebuild(where)
            cases.append((out, "memory." + key))
        self.refused(*cases)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_missing_part_and_a_new_part(self):
        cases = []
        for name in ("after_a_load", "volatile_load", "store_removed"):
            out, where = self.forge(name, "missing-" + name)
            edit(where, "contract.json", lambda d: d.pop("memory"))
            rebuild(where)
            cases.append((out, "other parts: memory"))
        out, where = self.forge("add_zero", "new-part")
        edit(where, "contract.json", lambda d: d.update(memory=PART))
        rebuild(where)
        self.refused(*cases, (out, "other parts: memory"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_claim_without_a_model_of_the_effects(self):
        """The refutation of another pair, in the evidence of a pair with a volatile load."""
        out, where = self.forge("volatile_load", "claim")
        source = self.root / "add_one/evidence" / self.names["add_one"]
        shutil.copy(source / "refutation.json", where / "refutation.json")
        reseal(where, trust=loads((source / "manifest.json").read_bytes())["trust"])
        self.refused((out, "refutation.json", "a model of each memory effect: memory-semantics"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_rule_for_claims(self):
        made = loads((self.root / "volatile_load/evidence" / self.names["volatile_load"] / "contract.json").read_bytes())
        self.assertEqual(contracts.memory_gaps(made), ["memory-semantics"])
        made.pop("memory")
        self.assertEqual(contracts.memory_gaps(made), [])


if __name__ == "__main__":
    unittest.main()
