"""An interpreter of the MIR text of the memory cases, from LangRef and GenericOpcode.md. It uses nothing of the pipeline.

`run` reads scalar and vector accesses directly: a vector access is one access of the complete range, with the lane 0 at the
lowest address. `ModelPairs` compares each verdict of a case module with it. A proof is compared for random entry states.
For a refutation, the entry state of the kernel theorem must be a counterexample here too.
"""
import json
import random
import re
import sys
from unittest.mock import patch

import memory_cases
import region_fixtures as fx
import region_memory
import region_memory_search
import region_program
import test_memory
import test_stores
from slots import each
from test_memory import FRAME, State, width

ACCESS = re.compile(r"(?:(%\w+):_\((<\d+ x )?i(\d+)>?\) = )?G_(?:ZEXT)?(LOAD|STORE) (?:(%\w+)\((?:<\d+ x )?i\d+>?\), )?(%\w+)\(p\d\) :: "
                    r"\((?:load|store) \((?:<(\d+) x )?s(\d+)>?\)(?:, align (\d+))?(?:, addrspace (\d))?\)")


def signed(x, w):
    return x - (1 << w) if x >> w - 1 else x


def bits(ty):
    return int(ty[1:]) if ty[0] == "i" else width(ty)


def access(m, regs, state):
    """One load or store. Return False for undefined behavior."""
    count, lane, load = int(m[7] or 1), int(m[8]) // 8, m[4] == "LOAD"
    size = count * lane
    keys = state.access(int(m[10] or 0), regs[m[6]], size, int(m[9] or size), 1 if load else 2)
    if keys is None:
        return False
    if load:
        # A zero extension keeps the number.
        assert int(m[3]) == 8 * lane or "G_ZEXTLOAD" in m[0] and int(m[3]) > 8 * lane, m[0]
        parts = [[state.cells.get(x) for x in keys[k * lane:(k + 1) * lane]] for k in range(count)]
        found = [None if None in p else sum(b << 8 * n for n, b in enumerate(p)) for p in parts]
        regs[m[1]] = tuple(found) if m[7] else found[0]
        return True
    values = regs[m[5]] if m[7] else (regs[m[5]],)
    assert len(values) == count, m[0]
    for k, x in enumerate(values):
        for n in range(lane):
            state.cells[keys[k * lane + n]] = None if x is None else x >> 8 * n & 255
    return True


BULK = re.compile(r"G_(MEMCPY|MEMCPY_INLINE|MEMMOVE|MEMSET|MEMSET_INLINE) (.*?) :: \((.*)\)")
# LangRef has two answers for equal ranges of llvm.memcpy.inline. A verdict must be right for both (`ModelPairs`).
EQUAL = [True]
OPERAND = re.compile(r"(?:store|load) \(s8\)(?:, align (\d+))?(?:, addrspace (\d))?")


def bulk(m, regs, state):
    """One copy or fill, byte by byte as LangRef states it. Return False for undefined behavior."""
    op, args = m[1], [regs[x] for x in re.findall(r"%\w+", m[2])]
    places = [(int(x[2] or 0), int(x[1] or 1)) for x in map(OPERAND.fullmatch, m[3].split("), ("))]
    size, copied = args[-1], not op.startswith("MEMSET")
    assert len(places) == (2 if copied else 1) and size is not None, m[0]
    if size == 0:
        return True
    ranges = [state.access(space, args[k], size, align, (2, 1)[k]) for k, (space, align) in enumerate(places)]
    if None in ranges:
        return False
    if copied:
        # A copy permits the same range twice, or ranges without a common byte. A move permits each overlap.
        if op != "MEMMOVE" and ranges[0] != ranges[1] and set(ranges[0]) & set(ranges[1]):
            return False
        if op == "MEMCPY_INLINE" and ranges[0] == ranges[1] and not EQUAL[0]:
            return False
        values = [state.cells.get(x) for x in ranges[1]]
    else:
        values = [args[1]] * size
    state.cells.update(zip(ranges[0], values))
    return True


def run(lines, state):
    """(result register or None, bytes outside the frame), or "undefined"."""
    lines = [x for x in lines if not x.startswith(("stack: ", "liveins:"))]
    regs, at, block, came = {}, 0, None, None
    while True:
        line = lines[at]
        at += 1
        if re.fullmatch(r"bb\.\d+:", line):
            came, block = block, line[:-1]
            # All PHIs of a block read the registers before the block.
            before = dict(regs)
            while " = G_PHI " in lines[at]:
                incoming = {b: r for r, b in re.findall(r"(%\w+)\([^()]+\), %(bb\.\d+)", lines[at])}
                regs[lines[at].split(":")[0]] = before[incoming[came]]
                at += 1
        elif line.startswith("S_ENDPGM"):
            kept = {k: v for k, v in state.cells.items() if not (k[0] == 5 and 0x8000 <= k[1] < 0x9000)}
            return next((regs[x] for x in re.findall(r"\$\w+", line)), None), kept
        elif line.startswith("$"):
            regs[line.split()[0]] = regs[re.search(r"%\w+", line)[0]]
        elif line.startswith("G_BR"):
            if line.startswith("G_BRCOND"):
                taken = regs[re.search(r"%\w+", line)[0]]
                if taken is None:
                    return "undefined"
                if not taken:
                    continue
            at = lines.index(line.split("%")[-1] + ":")
        elif m := ACCESS.fullmatch(line):
            if not access(m, regs, state):
                return "undefined"
        elif m := BULK.fullmatch(line):
            if not bulk(m, regs, state):
                return "undefined"
        elif m := re.fullmatch(r"((?:%\w+:_\(i\d+\), )+%\w+:_\(i(\d+)\)) = G_UNMERGE_VALUES (%\w+)\(.*\)", line):
            names, whole, w = re.findall(r"%\w+", m[1]), regs[m[3]], int(m[2])
            if not isinstance(whole, tuple):
                whole = tuple(None if whole is None else whole >> k * w & (1 << w) - 1 for k in range(len(names)))
            assert len(names) == len(whole), line
            regs.update(zip(names, whole))
        else:
            name, count, ty, text = re.fullmatch(r"(%\w+):_\((?:<(\d+) x )?(\w+)>?\) = (.*)", line).groups()
            regs[name] = value(text, bits(ty), count, regs, state)


def value(text, w, count, regs, state):
    op, args = re.search(r"COPY|G_[A-Z_]+", text)[0], re.findall(r"%\w+", text)
    if op == "COPY" and not args:
        place = text.split()[1]
        if count:
            # A counterexample names each lane of an entry register (region_vector.place). Another state has the complete register.
            lanes = [state.inputs.get(f"{place}[{k}:{count}xi{w}]") for k in range(int(count))]
            whole = state.inputs.get(place, 0)
            return tuple(whole >> k * w & (1 << w) - 1 if x is None else x for k, x in enumerate(lanes))
        return state.inputs[place] % (1 << w)
    if op == "G_CONSTANT":
        return int(text.split()[-1]) % (1 << w)
    if op == "G_FRAME_INDEX":
        return FRAME[int(re.search(r"%stack\.(\d+)", text)[1])][0]
    values = [regs[x] for x in args]
    if op == "G_BUILD_VECTOR":
        assert len(values) == int(count)
        return tuple(values)
    if op == "G_EXTRACT_VECTOR_ELT":
        return None if values[1] is None or values[1] >= len(values[0]) else values[0][values[1]]
    if op == "G_SELECT":
        return None if values[0] is None else values[1] if values[0] else values[2]
    if None in values:
        return None
    a, b = (*values, None)[:2]
    narrow = re.search(r"\(i(\d+)\)", text)
    compare = re.search(r"intpred\((\w+)\)", text)
    if op in ("G_SHL", "G_LSHR", "G_ASHR") and b >= w:
        return None
    return {
        "COPY": lambda: a, "G_ZEXT": lambda: a, "G_TRUNC": lambda: a, "G_SEXT": lambda: signed(a, int(narrow[1])),
        "G_AND": lambda: a & b, "G_OR": lambda: a | b, "G_XOR": lambda: a ^ b, "G_ADD": lambda: a + b, "G_PTR_ADD": lambda: a + b,
        "G_SUB": lambda: a - b, "G_UMIN": lambda: min(a, b), "G_MUL": lambda: a * b, "G_SHL": lambda: a << b, "G_LSHR": lambda: a >> b,
        "G_ASHR": lambda: signed(a, w) >> b,
        "G_ICMP": lambda: int({"ne": a != b, "eq": a == b, "ult": a < b, "ule": a <= b}[compare[1]])}[op]() % (1 << w)


def select(module, ids):
    """The pairs of the acceptance IDs in the table `module`."""
    names = [n for i in ids for n in module.ID[i]]
    return {n: c for n, c in module.build().items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


class ModelPairs(test_stores.StorePairs):
    """`TABLE` is a case module, and `IDS` selects the pairs of one class."""
    TABLE = None

    @classmethod
    def setUpClass(cls):
        with patch.object(test_memory, "select", lambda *ids: select(cls.TABLE, ids)):
            super(test_stores.StorePairs, cls).setUpClass()

    def test_the_verdicts_agree_with_langref(self):
        inline = any("G_MEMCPY_INLINE" in line for name in self.rows for side in self.cases[name][:2] for line in side)
        for equal in (True, False) if inline else (True,):
            with patch.object(test_stores, "run", run), patch.object(sys.modules[__name__], "EQUAL", [equal]):
                super().test_the_verdicts_agree_with_langref()

    def reasons(self, wanted):
        """Each function has no verdict, and the answer names the reason."""
        for name, reason in wanted.items():
            row = self.all[1][name]
            self.assertEqual(row["status"], "UNSUPPORTED", (name, row))
            self.assertIn(reason, (row.get("function") or {}).get("reason") or row["reason"], name)

    def steps(self, name, rule):
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        return [s for b in doc["blocks"] for s in b["steps"] if s["rule"] == rule]


class WrongSearch:
    """The search is not trusted: if one of its rules is wrong, it gives a proposal that Lean refuses."""

    def verdict(self, pair):
        graphs, made = test_memory.documents("f", *pair[:2])
        try:
            region_memory.check(region_memory_search.compose(graphs, made), graphs, made, timeout=fx.COMMAND_LIMIT)
        except region_memory_search.Failure:
            return "no proof"
        except region_program.Rejected as exc:
            return "rejected" if "Lean rejected" in str(exc) else str(exc)
        return "proved"

    def refused(self, pairs, target, **wrong):
        """Without the wrong rules the search has no proof. With them the kernel refuses the proposal."""
        self.assertEqual(each(self.verdict, pairs), ["no proof"] * len(pairs))
        with patch.multiple(target, **wrong):
            self.assertEqual(each(self.verdict, pairs), ["rejected"] * len(pairs), list(wrong))


def compare(old, new, rng, count=400):
    """The verdict of the model without the product: whether some random entry state separates the two functions."""
    for _ in range(count):
        inputs = {place: rng.choice(test_stores.PLACES) if ty[0] == "p" else rng.choice((*test_stores.NUMBERS, rng.getrandbits(32)))
                  for ty, place in memory_cases.INPUTS.values()}
        cells = {(s, a): rng.randrange(256) for s in (0, 3, 5) for a in (*range(0x0ff0, 0x1050), *range(0x2000, 0x2040))}
        probe = State(inputs, cells, dict.fromkeys(cells, 2))
        run(old, probe)
        rights = {}
        for key, need in probe.touched:
            rights[key] = max(rights.get(key, 0), need)
        if not test_memory.allowed(run(old, State(inputs, cells, rights)), run(new, State(inputs, cells, rights))):
            return True
    return False


def model_check(module, seed=28):
    """{name: a counterexample exists} for each pair with a verdict. It needs no Lean and no product."""
    rng = random.Random(seed)
    return {n: compare(old, new, rng) for n, (old, new, want) in module.build().items() if want in ("PROVED", "REFUTED")}
