"""Sequential memory in the function theorem (28A09 to 28A16).

The production classes run the pairs of memory_cases.py through `gmir diff` and strict replay. Each verdict is compared with
`run`, an interpreter of the MIR text from LangRef that uses nothing of the pipeline: it has one flat memory and gives each
frame object a concrete place. `Reader` tests the trusted importer.
"""
from pathlib import Path
import shutil
import tempfile
import json
import os
import re
import types
import unittest

import flag_cases
import float_reference
import memory_cases
import native_report
import region_fixtures as fx
import region_memory
import region_memory_search
import region_program
import region_replay
import store_cases
import test_flags
from region_core import contract, evidence, proofplan
from region_core.canon import RegionError, canonical, digest, loads
from region_core.check import KINDS
from region_replay import project, semantic_profile
from slots import each
from test_region_replay import edit, reseal
from test_region_report import replay
from test_regions import gmir

CASES = memory_cases.build()
JOBS = int(os.environ.get("GMIR_TEST_JOBS") or 4)     # tests/test_memory_kernel.py uses it.
SEGMENT = {0: 0, 1: 0, 4: 0, 3: 3, 5: 5}
# The frame objects: place in space 5 and size. No input pointer of space 5 is near them.
FRAME = {0: (0x8000, 16), 1: (0x8010, 8)}


def select(*ids):
    names = [n for i in ids for n in memory_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


def width(ty):
    return int(ty[1:]) if ty[0] == "i" else {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}[int(ty[1:])]


class State:
    """`cells` maps (segment, address) to a byte or None for poison. `rights` gives 1 for read, 2 for write."""

    def __init__(self, inputs, cells, rights, choices=()):
        self.inputs, self.cells, self.rights, self.choices = inputs, dict(cells), rights, choices
        self.touched = []

    def register(self, name, modulus):
        """An entry register absent from the witness is poison."""
        x = self.inputs.get(name)
        return None if x is None else x % modulus

    def access(self, space, at, size, align, need):
        """The keys of the bytes, or None for undefined behavior."""
        # MIParser rounds the default alignment up, leaving the byte count unchanged.
        align = int(align) if align is not None else 1 << (size - 1).bit_length()
        if at is None or at % align or at + size >= 1 << width(f"p{space}"):
            return None
        keys = [(SEGMENT[space], at + k) for k in range(size)]
        self.touched += [(k, need) for k in keys]
        owned = {k for base, n in FRAME.values() for k in range(base, base + n)}
        for seg, a in keys:
            if not (seg == 5 and a in owned) and self.rights.get((seg, a), 0) < need:
                return None
        return keys


def run(lines, state):
    """(result register or None, bytes outside the frame), or "undefined". A freeze takes the next number of `choices`."""
    lines = [x for x in lines if not x.startswith("stack: ")]
    regs, at, block, came = {}, 1, "bb.0", None
    trace = state.choices if isinstance(state.choices, ChoiceTrace) else None
    choices = trace.enter(0) if trace else iter(state.choices)
    while True:
        line = lines[at]
        at += 1
        if line.endswith(":"):
            came, block = block, line[:-1]
            if trace:
                choices = trace.enter(int(block[3:]))
            continue
        if line.startswith("S_ENDPGM"):
            kept = {k: v for k, v in state.cells.items() if not (k[0] == 5 and 0x8000 <= k[1] < 0x9000)}
            return regs.get("$vgpr16"), kept
        if line.startswith("$"):
            regs[line.split()[0]] = regs[re.search(r"%\d+", line)[0]]
            continue
        if line.startswith("G_BR"):
            if line.startswith("G_BRCOND"):
                taken = regs[re.search(r"%\d+", line)[0]]
                if taken is None:
                    return "undefined"
                if not taken:
                    continue
            at = lines.index(line.split("%")[-1] + ":")
            continue
        if m := re.fullmatch(r"(?:(%\d+):_\(i(\d+)\) = )?G_(LOAD|STORE) (?:(%\d+)\(i(\d+)\), )?(%\d+)\(p(\d)\) :: "
                             r"\((?:load|store) \(s\d+\)(?:, align (\d+))?(?:, addrspace \d)?\)", line):
            size = int(m[2] or m[5]) // 8
            keys = state.access(int(m[7]), regs[m[6]], size, m[8], 1 if m[3] == "LOAD" else 2)
            if keys is None:
                return "undefined"
            if m[3] == "LOAD":
                found = [state.cells.get(k) for k in keys]
                regs[m[1]] = None if None in found else sum(b << 8 * k for k, b in enumerate(found))
            else:
                x = regs[m[4]]
                state.cells.update({k: None if x is None else x >> 8 * n & 255 for n, k in enumerate(keys)})
            continue
        name, ty, text = re.fullmatch(r"(%\d+):_\((\w+)\) = (.*)", line).groups()
        size, args = 1 << width(ty), re.findall(r"%\d+", text)
        op = re.search(r"COPY|G_[A-Z_]+", text)[0]
        if op == "G_PHI":
            regs[name] = regs[{b: r for r, b in re.findall(r"(%\d+)\(\w+\), %(bb\.\d+)", text)}[came]]
            continue
        values = [regs[x] for x in args]
        if op == "COPY" and not args:
            regs[name] = state.register(text.split()[1], size)
        elif op == "G_CONSTANT":
            regs[name] = int(text.split()[-1]) % size
        elif op == "G_FRAME_INDEX":
            regs[name] = FRAME[int(re.search(r"%stack\.(\d+)", text)[1])][0]
        elif op == "G_IMPLICIT_DEF":
            regs[name] = None
        elif op == "G_FREEZE":
            regs[name] = next(choices) % size if values[0] is None else values[0]
        elif None in values:
            regs[name] = None
        elif op == "G_FPEXT":
            # A NaN can choose the preferred quiet encoding, including its sign.
            assert ty == "i64" and text.endswith("(i32)")
            regs[name] = float_reference.convert("f32", "f64", values[0])
            if regs[name] == float_reference.NAN:
                regs[name] = next(choices)
                assert regs[name] in (0x7ff8000000000000, 0xfff8000000000000)
        elif op in ("G_ADD", "G_PTR_ADD"):
            regs[name] = sum(values) % size
        elif op in ("G_SUB", "G_MUL", "G_AND", "G_OR", "G_XOR"):
            one, two = values
            regs[name] = dict(G_SUB=one - two, G_MUL=one * two, G_AND=one & two, G_OR=one | two, G_XOR=one ^ two)[op] % size
        elif op == "G_ICMP":
            regs[name] = int(values[0] != values[1] if "(ne)" in text else values[0] < values[1])
            assert "(ne)" in text or "(ult)" in text
        else:
            assert op in ("COPY", "G_ZEXT"), op
            regs[name] = values[0]


def allowed(source, target):
    """One result of the source allows one result of the target: the register and each byte together."""
    if source == "undefined":
        return True
    if target == "undefined" or source[0] not in (None, target[0]):
        return False
    return all(source[1].get(k) in (None, target[1].get(k)) for k in {*source[1], *target[1]})


def memory_bytes(witness):
    """The first covering row supplies permission. Unspecified bytes are zero."""
    rights = {}
    for segment, first, size, level in witness["ranges"]:
        for at in range(first, first + size):
            rights.setdefault((segment, at), level)
    cells = dict.fromkeys(rights, 0)
    cells.update({(s, a): v for s, a, v in witness["cells"]})
    return cells, rights


def word_state():
    """One writable little-endian word. The pointer and constant views alias."""
    inputs = {p: 0x1000 if ty.startswith("p") else 7 for ty, p in memory_cases.INPUTS.values()}
    cells = {(0, 0x1000): 1, (0, 0x1001): 2, (0, 0x1002): 3, (0, 0x1003): 4}
    return inputs, cells, dict.fromkeys(cells, 2)


def disjoint_state():
    """Separate source and destination buffers. Halfwords have different bytes."""
    inputs = {place: 0x1000 if ty.startswith("p") else 1 for ty, place in memory_cases.INPUTS.values()}
    inputs.update({"$vgpr2_vgpr3": 0x2000, "$vgpr4": 0x44332211, "$vgpr5": 0x88776655})
    inputs["$vgpr20_vgpr21"] = 4  # One aligned word of displacement for indexed loads.
    cells = {(s, a): 0 for s in (0, 3, 5) for a in (*range(0xff0, 0x1050), *range(0x2000, 0x2040))}
    cells.update(word_state()[1])
    return inputs, cells, dict.fromkeys(cells, 2)


def block_choices(instructions, row, kind):
    """Decode one visited block. Omitted coins are zero."""
    for k, inst in enumerate(instructions):
        if inst[0] == kind:
            value = row[k] if k < len(row) else 0
            if kind == "anyext":
                # The coin is a full word. The load supplies the low bits.
                yield (value % (1 << inst[2])) >> inst[1]
            else:
                yield value % (1 << inst[1])


class ChoiceTrace:
    """The reference interpreter selects the block. Rows are in execution order."""

    def __init__(self, blocks, coins, kind):
        self.blocks, self.rows, self.kind = blocks, iter(coins), kind

    def enter(self, block):
        instructions, _ = self.blocks[block]
        return block_choices(instructions, next(self.rows), self.kind)


def target_choices(graphs, made, coins, kind):
    sides, _ = region_memory.programs(graphs, made, refute=True)
    blocks = sides["new"].blocks
    if len(blocks) > 1:
        return ChoiceTrace(blocks, coins, kind)
    row, = coins
    return tuple(block_choices(blocks[0][0], row, kind))


@fx.real_library_check
class MemoryPairs(test_flags.Pairs):
    """`IDS` selects the pairs of one class."""
    MODULE = staticmethod(store_cases.module)
    SHARDS = 1
    IDS = ()

    def reasons(self, wanted):
        """Each function has no verdict, and the answer names the reason."""
        for name in set(wanted) - set(self.ILLEGAL):
            row = self.rows[name]
            self.unsupported(name, row)

    @classmethod
    def setUpClass(cls):
        cls.CASES = types.SimpleNamespace(build=lambda: select(*cls.IDS))
        super().setUpClass()

    def witness(self, name):
        """(inputs, memory) of a counterexample. A counterexample without a memory in its state permits no access."""
        function = self.function(name)
        return function["inputs"], function.get("memory", dict(ranges=[], cells=[], probes=[]))

    @native_report.retired(native_report.DOCUMENTS)
    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    @native_report.retired("the choices of the target in refutation.json")
    def choices(self, name, witness, kind):
        path = self.evidence(name)
        graphs = {side: loads((path / f"graph.{side}.json").read_bytes()) for side in ("old", "new")}
        made = loads((path / "contract.json").read_bytes())
        return target_choices(graphs, made, witness["coins"], kind)

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.PROVED:
                with self.subTest(name):
                    old, new = (run(x, State(*disjoint_state(), choices=[1])) for x in (source, target))
                    self.assertNotEqual(old, "undefined")
                    self.assertTrue(allowed(old, new))
            elif expected == flag_cases.REFUTED:
                with self.subTest(name):
                    # The entry state of the kernel theorem is a counterexample here too.
                    given, witness = self.witness(name)
                    cells, rights = memory_bytes(witness)
                    picks = self.choices(name, witness, "pick") if any("G_IMPLICIT_DEF" in s for s in target) else ()
                    new = run(target, State(given, cells, rights, picks))
                    # A shared source freeze must equal the observed register.
                    # Its store must then write exactly that byte.
                    if name == "choice_split":
                        self.assertEqual(new[0], picks[0])
                        self.assertNotEqual(new[1][0, given["$vgpr0_vgpr1"]], new[0])
                    old = run(source, State(given, cells, rights, picks[:1] if name == "choice_split" else ()))
                    self.assertNotEqual(old, "undefined")
                    self.assertFalse(allowed(old, new), given)

    @native_report.retired(native_report.DOCUMENTS)
    def rejected(self, name, file, change, reason=None):
        """Strict replay refuses the changed evidence, although each digest is correct again."""
        path = self.evidence(name)
        before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}
        try:
            edit(path, file, change)
            # With the digests of the composition in the theorem record and in the proof plan. Without them a digest would be the reason.
            Forged.seal(path)
            with self.subTest((name, file, reason)), self.assertRaises((RegionError, region_replay.proof.Rejected)) as found:
                region_replay.strict(path)
            if reason:
                self.assertIn(reason, str(found.exception))
        finally:
            for p, data in before.items():
                p.write_bytes(data)


class Observation(MemoryPairs, unittest.TestCase):
    """28A09 to 28A12."""
    SHARDS = 6
    IDS = ("28A09", "28A10", "28A11", "28A12")

    def test_an_escape_is_the_reason(self):
        for name in ("frame_escaped_store", "frame_escaped_return"):
            self.unsupported(name, self.rows[name])
        self.unsupported("frame_uninitialized_twice", self.rows["frame_uninitialized_twice"])


class Projection(MemoryPairs, unittest.TestCase):
    """28A15: internal accesses and the external observation."""
    SHARDS = 6
    IDS = ("28A15.1", "28A15.2", "28A15.3", "28A15.4", "28A15.5")

    def test_a_new_access_is_undefined(self):
        for name in self.known("new_load", "new_store_same", "new_alignment"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)


class OnlyMemory(MemoryPairs, unittest.TestCase):
    """28A16: functions without a register result."""
    IDS = ("28A16.1", "28A16.2", "28A16.3", "28A16.4", "28A16.5", "28A16.6", "28A16.7")
    # Three of the nine functions have no evidence. Strict replay rejects an output that has no other function.
    SHARDS = 3

    def test_no_sure_observation_gives_a_named_gap(self):
        for name in ("only_memory_volatile", "only_memory_hidden", "nothing"):
            self.unsupported(name, self.rows[name])


class Effects(MemoryPairs, unittest.TestCase):
    """28A13 and 28A14: each space, a branch, a loop, and each effect without a model."""
    SHARDS = 6
    IDS = ("28A13", "28A14")
    # MachineVerifier needs a memory operand. The reader does not guess one.
    ILLEGAL = ("effect_no_operand", "effect_no_operand_new")
    REASON = dict(
        volatile_load="volatile-effect", atomic_load="atomic-effect", atomic_store="atomic-effect",
        atomic_rmw="unmodeled-memory-opcode", fence="unmodeled-memory-opcode", invariant="unmodeled-memory-attribute",
        nontemporal="unmodeled-memory-attribute", no_operand="missing-memory-operand",
        vector_store="unmodeled-memory-operand")

    def test_an_unknown_effect_is_named_and_not_dropped(self):
        for name in self.REASON:
            for suffix in ("", "_new"):
                if f"effect_{name}{suffix}" not in self.ILLEGAL:
                    self.unsupported(name, self.rows[f"effect_{name}{suffix}"])

    def test_a_shared_nan_is_stored_at_the_same_address(self):
        inputs = {"$vgpr0_vgpr1": 4096, "$vgpr4": 0x7f800001, "$vgpr5": 17}
        rights = {(SEGMENT[1], 4096 + i): 2 for i in range(8)}
        choice = 0xfff8000000000000
        expected = {key: choice >> (8 * i) & 255 for i, key in enumerate(rights)}
        for body in CASES["choice_conversion"][:2]:
            self.assertEqual(run(body, State(inputs, {}, rights, [choice])), (17, expected))

    def test_a_choice_without_a_rule_is_named(self):
        for name in ("choice_undef_flag", "choice_undef_phi"):
            self.unsupported(name, self.rows[name])


@fx.real_library_check
class Forged(unittest.TestCase):
    """Strict replay refuses changed evidence, although each digest is correct again. Each case has its own copy."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root, names = Path(cls.tmp.name), sorted({n for n, *_ in FORGERIES})

        def one(name):
            out = cls.root / name
            out.mkdir()
            for which, side in zip(("before", "after"), CASES[name]):
                (out / (which + ".mir")).write_text(store_cases.module({name: side}))
            run = gmir("diff", out / "before.mir", out / "after.mir", "--forward", "--output", out / "out")
            native_report.completed(run)
            path, = (out / "out/evidence").iterdir()
            return path
        cls.paths = dict(zip(names, each(one, names)))

    @staticmethod
    def seal(path):
        """The digests of a changed composition in the theorem record and in the proof plan, then each other digest."""
        if (path / "memory.json").is_file():
            doc, function = (loads((path / n).read_bytes()) for n in ("memory.json", "function.json"))
            edit(path, "function.json", lambda d: d.update(composition=digest(doc)))
            files = {n: loads((path / n).read_bytes()) for n in KINDS}
            plan = proofplan.build(files["alignment.json"], files["contract.json"], files["coverage.json"],
                                   files["regions.json"]["regions"], files["relations.json"],
                                   files["instances.json"]["instances"], theorem=function["theorem"], composition=doc)
            (path / "proof-plan.json").write_bytes(canonical(plan) + b"\n")
        reseal(path)

    @native_report.retired(native_report.DOCUMENTS)
    def test_changed_evidence_is_rejected(self):
        def one(case):
            k, (name, file, change, reason) = case
            # The complete output, because the snapshots of the input are beside the evidence.
            out = self.root / f"case{k}"
            shutil.copytree(self.paths[name].parents[1], out)
            path = out / "evidence" / self.paths[name].name
            edit(path, file, change)
            self.seal(path)
            try:
                region_replay.strict(path)
            except (RegionError, region_replay.proof.Rejected) as exc:
                return str(exc)
            return None
        for (name, file, change, reason), answer in zip(FORGERIES, each(one, enumerate(FORGERIES)), strict=True):
            with self.subTest((name, file, change.__name__)):
                self.assertIsNotNone(answer, "strict replay accepted the change")
                self.assertIn(reason, answer)

    def test_the_original_evidence_is_accepted(self):
        for name, (code, answer, error) in zip(self.paths, each(lambda p: replay(p.parents[1]), self.paths.values())):
            with self.subTest(name):
                self.assertEqual((code, answer and answer["status"]), (0, "ACCEPTED"), error)


def observe_frame(d):
    d["memory"]["frames"][0]["observed"] = True


def smaller_frame(d):
    d["memory"]["frames"][0]["size"] = 8


def shorter(d):
    d["blocks"][0]["steps"].pop()


def forget(d):
    for m in d["memories"]:
        m["dirty"] = []


def another_end(d):
    d["ends"]["new"]["kind"] = "returns"


def harmless(d):
    # With permission for the additional access, the entry state is no counterexample.
    d["memory"]["rows"] = [[0, 1, 1 << 40, 2]]


def no_memory(d):
    del d["memory"]


def no_space(d):
    d["memory"]["spaces"] = []


def no_effect(d):
    next(x for x in d["instrs"] if region_memory.is_access(x))["effects"] = None


def certified_step(d):
    return next(s for b in d["blocks"] for s in b["steps"] if s["rule"] == "certified")


def another_output(d):
    # The output of the certificate stands for another old register.
    step = certified_step(d)
    step["outs"][0][1] = step["ins"][0][1]


def fewer_premises(d):
    certified_step(d)["from"].pop()


def another_constant(d):
    step = certified_step(d)
    step["constants"][0][2] += 1
    for rows in d["constants"]:
        for row in rows:
            row[2] += 1


FORGERIES = [
    ("frame_no_store", "contract.json", observe_frame, "contract.memory"),
    ("frame_two_stores", "contract.json", smaller_frame, "contract.memory"),
    ("forward", "memory.json", shorter, "do not cover the block"),
    ("dead_store", "memory.json", forget, "Lean rejected"),
    ("new_load", "refutation.json", another_end, "Lean did not confirm"),
    ("new_load", "refutation.json", harmless, "Lean did not confirm"),
    ("only_memory", "contract.json", no_memory, "contract"),
    ("only_memory_deleted", "contract.json", no_memory, "contract"),
    ("only_memory", "contract.json", no_space, "contract.memory"),
    ("branch", "graph.new.json", no_effect, "graph."),
    ("loop_value", "graph.new.json", no_effect, "graph."),
    ("effect_volatile_load", "graph.old.json", no_effect, "graph."),
    ("certified", "memory.json", another_output, "Lean rejected"),
    ("certified", "memory.json", fewer_premises, "Lean rejected"),
    ("certified_constant", "memory.json", another_constant, "Lean rejected")]


@fx.real_library_check
class Real(unittest.TestCase):
    """Changed pairs of the local corpus whose accesses all have a model, from the LLVM tests of the AMDGPU combiners.

    The first 13 are those of stage A. The eight pairs with an extending load came with stage Bcore, and the eight divisions of
    vectors with stage Ccore. The comparison with a result of 32 bits has the rule of families/truths.py."""
    FILES = fx.ROOT / "tests/gmir/fixtures/memory"
    SEARCH = "memory: block 0 has no proof with these rules"
    # The reason of each pair without a verdict. docs/phase28/memory.md explains it and names the owner.
    # The two workitem.id.x captures use the unsupported triple amdgpu6.00.
    TARGET = "amdgpu-gmir-v1: architecture mismatch"
    WANT = {
        "combine-add-nullptr": dict(store_via_constant_null="PROVED"),
        "combine-shifts": dict(combine_ashr=TARGET, combine_ashr2="PROVED", combine_lshr=TARGET, combine_shl="PROVED"),
        "postlegalizer-combiner-sextload-from-sextinreg": dict.fromkeys(
            ("sext_inreg_8_sextload_s8", "sext_inreg_8_sextload_s32", "sext_inreg_16_sextload_s16", "sext_inreg_16_sextload_s32"), "PROVED"),
        "postlegalizer-combiner-zextload-from-and": dict.fromkeys(
            ("zextload_from_inreg", "zext_inreg_8_zextload_s8", "zext_inreg_8_zextload_s32", "zext_inreg_16_zextload_s16",
             "zext_inreg_16_zextload_s32"), "PROVED"),
        "prelegalizer-combiner-divrem": dict.fromkeys(("test_sdiv_srem", "test_sdiv_srem_extra_sdiv", "test_sdiv_srem_extra_srem",
                                                       "test_srem_sdiv", "test_udiv_urem", "test_urem_udiv",
                                                       *(f"test_{x}_v{n}" for x in ("sdiv_srem", "srem_sdiv", "udiv_urem", "urem_udiv")
                                                         for n in (2, 4))), SEARCH),
        "regbankcombiner-redundant-and": dict(replaceRegWith_requires_copy="PROVED")}

    def test_verdicts_and_strict_replay(self):
        self.assertEqual(sum(map(len, self.WANT.values())), 29)
        with tempfile.TemporaryDirectory() as d:
            def one(name):
                out = Path(d) / name
                run = gmir("diff", self.FILES / name / "before.mir", self.FILES / name / "after.mir", "--forward", "--output", out)
                native_report.completed(run)
                return native_report.functions(out), replay(out)
            for name, (rows, (code, answer, error)) in zip(self.WANT, each(one, self.WANT)):
                self.assertEqual(code, 0, error)
                found = {n: r for n, r in rows.items() if r["status"] != "NO_GMIR_CHANGE" and
                         ("observed" in (r.get("memory") or {}) or self.WANT[name].get(n) == self.TARGET)}
                self.assertEqual(found.keys(), self.WANT[name].keys(), name)
                again = {x["name"]: x for x in answer["manifests"]}
                for function, want in self.WANT[name].items():
                    with self.subTest(function):
                        row = found[function]
                        if want == self.TARGET:
                            self.assertEqual((row["status"], row["reason"], row["function"]), ("UNSUPPORTED", want, None))
                            self.assertEqual((again[function]["status"], again[function]["claim"]["status"]),
                                             ("NO_EVIDENCE", "UNSUPPORTED"))
                            continue
                        self.assertEqual((again[function]["status"], again[function]["claim"]["status"]), ("ACCEPTED", row["status"]))
                        if want == "PROVED":
                            self.assertEqual((row["status"], row["scope"], again[function]["function"]["status"]), ("PROVED", "Function", "PROVED"))
                            self.assertEqual(again[function]["function"]["memory"]["interference"], "no-other-agent")
                        else:
                            self.assertNotIn(row["status"], ("PROVED", "REFUTED"))
                            self.assertEqual(row["function"]["reason"].split(": bb.")[0], want)


class KernelSearch:
    """Run a proposed memory proof through the kernel, including tests with a faulty search."""
    def verdict(self, name):
        return kernel_verdict(name, self.cases[name])


def kernel_verdict(name, pair):
    graphs, made = documents(name, *pair[:2])
    try:
        region_memory.check(region_memory_search.compose(graphs, made), graphs, made, timeout=fx.COMMAND_LIMIT)
    except region_memory_search.Failure:
        return "no proof"
    except region_program.Rejected as exc:
        return "rejected" if "Lean rejected" in str(exc) else str(exc)
    return "proved"


def documents(name, source=None, target=None, text=None):
    """(graphs, contract) of a pair, as the pipeline makes them."""
    a, b = (source, target) if source else CASES[name][:2]
    texts = [(text or (lambda x: x))(memory_cases.module({name: x})) for x in (a, b)]
    rows = [project(t, name, s, other=lambda o=o: o) for t, s, o in zip(texts, ("old", "new"), texts[::-1])]
    graphs, profiles = [r[2] for r in rows], [r[1] for r in rows]
    made = contract.build(*graphs, profiles, semantic_profile(*graphs),
                          memory=region_memory.contract(graphs[0].doc, graphs[1].doc, profiles))
    return dict(old=graphs[0].doc, new=graphs[1].doc), made


@fx.real_library_check
class AddressEnd(unittest.TestCase):
    def test_frame_read_extent(self):
        from float_verdicts import run_legal, unanswered

        init = "store i32 %x, %s\n"
        old = memory_cases.lines(init + "%r:_(i32) = G_ZEXTLOAD %s(p5) :: (load (s8) from %stack.0.s0, align 4, addrspace 5)",
                                 framed=True)
        new = memory_cases.lines(init + "%r = 0", framed=True)
        # The frame has 16 bytes. All four bytes of the aligned block
        # are initialized and the low byte need not be zero.
        # The same narrow load from a one-byte object has no such extent.
        def short(body):
            return [line.replace("size: 16", "size: 1").replace("store (s32)", "store (s8)") for line in body]

        # A path avoiding the partial block still separates the functions.
        inside = init + "%v:_(i32) = G_ZEXTLOAD %s(p5) :: (load (s8) from %stack.0.s0, align 4, addrspace 5)"

        def branch(result):
            return short(memory_cases.lines(memory_cases.BRANCH.format(before=f"%r = {result}", inside=inside), framed=True))

        import symbolic_memory
        graphs, request = documents("off_path", branch(1), branch(0))
        self.assertTrue(request["memory"]["frames"])
        self.assertEqual(symbolic_memory.refute(graphs, request, budget=50000)["status"], "unsupported")

        def framed(code):
            return short(memory_cases.lines(code, framed=True))

        def guarded(before, access):
            return framed(memory_cases.BRANCH.format(before=before, inside=access))

        # The unchanged load has a separating return even with the entire
        # aligned block present. The other pairs must avoid the tail.
        dynamic = "%a = %s + %y\n" + inside.replace("%s(p5)", "%a(p5)")
        both = inside + "\n" + inside.splitlines()[1].replace("%v:", "%w:").replace("align 4", "align 8")
        fp = "%fval:_(f32) = G_FCONSTANT float 1.000000e+00\n%canon:_(f32) = G_FCANONICALIZE %fval\n"
        masked = ("%u:_(i32) = G_LOAD %p(p1) :: (load (s8), addrspace 1)\n%mask = 255\n"
                  "%r:_(i32) = G_AND %u, %mask")
        signed = "%r:_(i32) = G_SEXTLOAD %p(p1) :: (load (s8), addrspace 1)"
        pairs = dict(padded=(old, new), short_frame=(short(old), short(new)), off_path=(branch(1), branch(0)),
                     only_tail=(guarded("%r:_(i32) = G_ZEXT %i(i1)", inside), branch(0)),
                     same_tail=(framed(inside + "\n%r = 1"), framed(inside + "\n%r = 0")),
                     same_tail_copy=(framed(inside + "\n%r:_(i32) = COPY %v"), framed(inside.replace("%v:", "%r:"))),
                     dynamic_tail=(guarded("%r = 1", dynamic), guarded("%r = 0", init)),
                     two_alignments=(guarded("%r = 1", both), guarded("%r = 0", init)),
                     float_tail=(guarded(fp + "%r = 1", inside), guarded(fp + "%r = 0", init)),
                     through_tail=tuple(framed(memory_cases.BRANCH.format(before="", inside=access).replace(
                         "ret", result + "\nret")) for access, result in ((inside, masked), (init, signed))))
        texts = [memory_cases.module({name: pair[k] for name, pair in pairs.items()}) for k in (0, 1)]
        with tempfile.TemporaryDirectory() as tmp:
            rows, replayed = run_legal(Path(tmp) / "frame", texts)
            for record in replayed:
                name = record["name"]
                if name == "short_frame":
                    continue
                claim = record["function"]
                self.assertEqual(claim["theorem"], rows[name]["function"]["theorem"])
                self.assertIn("GMIR.EntryContract.Holds Memory.inputs", claim["theorem"])
                if claim["status"] == "REFUTED":
                    path, = Path(tmp).glob(f"frame/out/evidence/*-{name}/contract.json")
                    inputs = json.loads(path.read_bytes())["entry"]["inputs"]
                    required = {x["location"] for x in inputs if x["origin"] == "physicalLiveIn"}
                    self.assertTrue(required and required <= claim["inputs"].keys(), name)
                    self.assertEqual(claim["inputs"], rows[name]["function"]["inputs"])
            through, = Path(tmp).glob("frame/out/evidence/*-through_tail/refutation.json")
            self.assertTrue(json.loads(through.read_bytes())["memory"]["through"]["sites"])
            # Provide fuel and choices for all three blocks and a defined byte.
            def take_branch(d):
                d["inputs"].update({"$vgpr6": 1, "$vgpr4": 0})
                d["memory"]["fuel"] = 3
                d["memory"]["coins"].insert(1, [0] * 8)

            # The source alone reads the tail. Resealing the inputs cannot
            # justify the missing bytes, even though the returns differ.
            evidence, = Path(tmp).glob("frame/out/evidence/*-two_alignments")
            edit(evidence, "refutation.json", take_branch)
            reseal(evidence)
            with self.assertRaisesRegex(region_replay.proof.Rejected, "Lean did not confirm"):
                region_replay.strict(evidence)
        manifests = {m["name"]: m for m in replayed}
        self.assertEqual(rows.keys(), pairs.keys())
        for name in ("only_tail", "same_tail", "same_tail_copy", "dynamic_tail", "two_alignments", "float_tail", "through_tail"):
            expected = "PROVED" if name == "same_tail_copy" else "REFUTED"
            self.assertEqual((rows[name]["status"], manifests[name]["function"]["status"]), (expected, expected), rows[name])
            if name in ("dynamic_tail", "two_alignments", "float_tail", "through_tail"):
                self.assertEqual(manifests[name]["function"]["inputs"]["$vgpr6"], 0)
        self.assertNotEqual(manifests["only_tail"]["function"]["inputs"]["$vgpr6"], 0)
        unanswered(self, rows["short_frame"], manifests["short_frame"])
        self.assertEqual(rows["off_path"]["status"], "REFUTED", rows["off_path"].get("reason"))
        self.assertEqual(manifests["off_path"]["function"]["inputs"]["$vgpr6"], 0)
        again = manifests["padded"]
        self.assertEqual(rows["padded"]["status"], "REFUTED", rows["padded"].get("reason"))
        self.assertEqual(again["function"]["status"], "REFUTED")
        self.assertNotEqual(again["function"]["inputs"]["$vgpr4"] & 255, 0)

    def test_load_widening_and_return(self):
        from float_verdicts import run_legal, unanswered

        def widened(kind, width, align, mask, bank="_"):
            start = ["liveins: $sgpr0_sgpr1", f"%0:{bank}(p4) = COPY $sgpr0_sgpr1"]
            end = ["$vgpr0 = COPY %1", "SI_RETURN implicit $vgpr0"]
            src = f"%1:{bank}(i32) = G_{kind}LOAD %0 :: (load (s{width}), align {align}, addrspace 4)"
            dst = [f"%2:{bank}(i32) = G_LOAD %0 :: (load (s32), addrspace 4)"]
            if kind == "SEXT":
                dst += [f"%1:{bank}(i32) = G_SEXT_INREG %2, 8"]
            else:
                dst += [f"%3:{bank}(i32) = G_CONSTANT i32 {mask}", f"%1:{bank}(i32) = G_AND %2, %3"]
            return start + [src] + end, start + dst + end

        def dead(fixed):
            start = ["liveins: $vgpr0, $vgpr1", "%0:_(p5) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1"]
            if fixed:
                start += ["%2:_(p5) = G_CONSTANT i32 16", "%3:_(i1) = G_ICMP intpred(eq), %0, %2",
                          "%4:_(i32) = G_ZEXT %3"]
            end = ", %0 :: (store (s32), addrspace 5)"
            return (start + ["G_STORE " + ("%4" if fixed else "%1") + end, "SI_RETURN"],
                    start + ["%5:_(i32) = G_CONSTANT i32 0", "G_STORE %5" + end, "SI_RETURN"])

        pairs = dict(rbl_zext16=widened("ZEXT", 16, 4, 65535, "sgpr"), rbl_sext8=widened("SEXT", 8, 4, 0, "sgpr"),
                     wide_zext_p4=widened("ZEXT", 16, 4, 65535), wrong_mask=widened("ZEXT", 16, 4, 255),
                     too_wide=widened("ZEXT", 16, 2, 65535), dead_on_return=dead(False), dead_fixed=dead(True))
        cast = ["liveins: $vgpr0_vgpr1", "%0:_(p0) = COPY $vgpr0_vgpr1", "%1:_(p3) = G_ADDRSPACE_CAST %0"]
        tail = ["G_STORE %3, %1 :: (store (s32), addrspace 3)", "SI_RETURN"]
        pairs["flat_outside_fixed"] = (cast + ["%3:_(i32) = G_CONSTANT i32 0"] + tail,
                                       cast + ["%2:_(p0) = G_CONSTANT i64 4294967312",
                                               "%4:_(i1) = G_ICMP intpred(eq), %0, %2",
                                               "%3:_(i32) = G_ZEXT %4"] + tail)
        unused = [cast[0] + ", $vgpr2", *cast[1:], "%5:_(p3) = COPY $vgpr2"]
        pairs["unused_cast"] = tuple(unused + [f"%3:_(i32) = G_CONSTANT i32 {k}", tail[0].replace("%1", "%5"), tail[1]]
                                     for k in (0, 1))
        texts = []
        for k in (0, 1):
            text = fx.module({n: p[k] for n, p in pairs.items()}, cpu="gfx1100")
            for name in ("dead_on_return", "dead_fixed"):
                text = text.replace(f"@{name}()", f"@{name}(ptr addrspace(5) dead_on_return(4) %p, i32 %x)")
            texts.append(text)
        with tempfile.TemporaryDirectory() as tmp:
            rows, replayed = run_legal(Path(tmp) / "wide", texts)
        again = {x["name"]: x for x in replayed}
        for name in pairs:
            if name in ("wrong_mask", "too_wide", "unused_cast"):
                self.assertEqual(rows[name]["status"], "REFUTED", rows[name].get("reason"))
                self.assertEqual(again[name]["function"]["status"], "REFUTED")
                if name == "wrong_mask":
                    self.assertIn("memory-readExtent:source-load-readable-through-alignment", rows[name]["assumptions"])
            else:
                unanswered(self, rows[name], again[name])

    def test_last_byte(self):
        from float_verdicts import run_legal, unanswered

        def pair(space, wide=False):
            w, reg = (32, "$vgpr0") if space else (64, "$vgpr0_vgpr1")
            addr = [f"liveins: {reg}", f"%0:_(p{space}) = COPY {reg}"]
            calc = (["%1:_(i32) = G_PTRTOINT %0", "%2:_(i32) = G_CONSTANT i32 31", "%3:_(i32) = G_LSHR %1, %2"]
                    if wide else [f"%1:_(p{space}) = G_CONSTANT i{w} -1", "%2:_(i1) = G_ICMP intpred(eq), %0, %1",
                                  "%3:_(i32) = G_ZEXT %2"])
            suffix = f", addrspace {space}" if space else ""
            store = [f"G_STORE %3, %0 :: (store (s{32 if wide else 8}){suffix})", "SI_RETURN"]
            return addr + calc + store, addr + ["%3:_(i32) = G_CONSTANT i32 0"] + store

        pairs = {"lds_end": pair(3), "flat_end": pair(0), "scratch_high": pair(5, True)}
        with tempfile.TemporaryDirectory() as tmp:
            rows, replayed = run_legal(Path(tmp) / "end", [fx.module({n: p[k] for n, p in pairs.items()}, cpu="gfx1100")
                                                          for k in (0, 1)])
        again = {x["name"]: x for x in replayed}
        for name in ("flat_end", "lds_end"):
            unanswered(self, rows[name], again[name])
        answer = rows["scratch_high"]["function"]
        self.assertEqual(answer["status"], "REFUTED")
        self.assertEqual(again["scratch_high"]["function"]["inputs"], answer["inputs"])
        p = answer["inputs"]["$vgpr0"]
        self.assertTrue(2 ** 31 <= p and p % 4 == 0 and p + 4 < 2 ** 32)


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def test_omitted_register_is_poison(self):
        import byte_model
        state = State({"$vgpr1": 0, "$vgpr2[0:2xi16]": 7}, {}, {(0, 0): 2})
        self.assertIsNone(byte_model.value("COPY $vgpr0", 32, None, {}, state))
        self.assertEqual(byte_model.value("COPY $vgpr1", 32, None, {}, state), 0)
        self.assertEqual(byte_model.value("COPY $vgpr2", 16, 2, {}, state), (7, None))
        self.assertIsNone(state.access(0, state.register("$vgpr0", 1 << 32), 1, 1, 1))
        self.assertFalse(allowed((0, {}), (state.register("$vgpr0", 256), {})))

    def effect(self, line, extra=""):
        lines = memory_cases.lines(f"{extra}\n{line}", "%x")
        graphs, _ = documents("f", lines, lines)
        return next(iter(region_memory.effects(graphs["old"]).values()))

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*memory_cases.ID)), set(CASES))


class Theorems(test_flags.Comparison, unittest.TestCase):
    FILES = ("MemoryEffect", "MemoryModel", "MemoryProgram", "MemoryProjection", "MemorySim", "MemoryRefute")

    def test_the_theorems_use_standard_axioms(self):
        names = []
        for f in self.FILES:
            text = (fx.ROOT / f"GMIR/{f}.lean").read_text()
            self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom|bv_decide)\b", text))
            space = ""
            for kind, name in re.findall(r"^(namespace|theorem|end) (\S+)", text, re.M):
                # `GMIR` is open in the text of this test.
                space = {"namespace": "" if name == "GMIR" else name + ".", "end": ""}.get(kind, space)
                names += [space + name] * (kind == "theorem")
        self.assertGreater(len(names), 80)
        body = ("open Lean in\nrun_cmd do\n  for n in [" + ", ".join("``" + n for n in names) + "] do\n"
                "    for ax in ← collectAxioms n do\n      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do\n"
                "        throwError \"{n} uses {ax}\"\n  logInfo \"done\"")
        self.assertIn("done", "\n".join(self.lean(body)))


if __name__ == "__main__":
    unittest.main()
