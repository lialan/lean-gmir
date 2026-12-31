"""Fixed-length integer vectors: acceptance cases 27C01 to 27C09.

`run` interprets MIR text from the rules of MachineVerifier.cpp, LangRef and GenericOpcode.md. It uses
nothing of the pipeline. `Meaning` compares it with the typed operations of GMIR/Vector.lean, and the
instructions of the importer with `VectorOp.lower`. `Import` checks forms without a claim. `Choices` checks
the correlation of lanes with the model of region_choice.py. `Production` runs the pairs of vector_cases.py
through `gmir diff` and strict replay.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import flag_cases
import legal_mir
import native_report
import region_fixtures as fx
import region_graph
import region_program
import test_flags
import vector_cases
from vector_cases import lanes_of
from region_core.storage import view
from test_region_replay import answers, forged

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OPCODE = re.compile(r"(?:[a-z]+ )*(G_[A-Z_]+|COPY|IMPLICIT_DEF)")
# The mark of a register without a value. COPY and G_PHI move it. Each other instruction takes a new value for the register.
NOTHING = "nothing"


def split_mask(code):
    m = re.search(r"shufflemask\((.*)\)", code)
    return [None if x.strip() in ("undef", "-1") else int(x) for x in m[1].split(",")] if m else None


def vector_op(op, ty, args, numbers, mask):
    """One vector instruction. A vector is a list, and None is poison."""
    n, w = lanes_of(ty)
    if op == "G_BUILD_VECTOR":
        return list(args)
    if op == "G_BUILD_VECTOR_TRUNC":
        return [None if x is None else x % (1 << w) for x in args]
    if op == "G_SPLAT_VECTOR":
        return [None if args[0] is None else args[0] % (1 << w)] * n
    if op == "G_CONCAT_VECTORS":
        return [x for part in args for x in part]
    if op == "G_EXTRACT_SUBVECTOR":
        return args[0][numbers[-1]:numbers[-1] + n]
    if op == "G_INSERT_SUBVECTOR":
        at = numbers[-1]
        return [args[1][k - at] if at <= k < at + len(args[1]) else x for k, x in enumerate(args[0])]
    if op == "G_SHUFFLE_VECTOR":
        both = args[0] + args[1]
        return [None if k is None else both[k] for k in mask]
    index, vector = args[-1], args[0]
    legal = index is not None and index < len(vector)
    if op == "G_EXTRACT_VECTOR_ELT":
        return vector[index] if legal else None
    assert op == "G_INSERT_VECTOR_ELT", op
    return [args[1] if k == index else x for k, x in enumerate(vector)] if legal else [None] * n


def run(lines, inputs, choose=None):
    """Execute one function. Return the observed values by register, or TRAP. `choose(w)` gives an unspecified value."""
    blocks, here = {}, "bb.0"
    for s in lines:
        if re.fullmatch(r"bb\.\d+:", s):
            here = s[:-1]
        else:
            blocks.setdefault(here, []).append(s)
    regs, types, came, here = {}, {}, None, "bb.0"

    def raw(name):
        return inputs[name] if name[0] == "$" and name not in regs else regs[name]

    def get(name):
        """An operand of the instruction. `taken` has the values that it already read."""
        if raw(name) is not NOTHING:
            return raw(name)
        if name not in taken:
            n, w = lanes_of(types[name])
            taken[name] = choose(w) if n is None else [choose(w) for _ in range(n)]
        return taken[name]
    for _ in range(100):
        jump, phis = None, {}
        for s in blocks[here]:
            taken = {}
            if s.startswith("successors"):
                continue
            if s.startswith("S_ENDPGM"):
                return {x: get(x) for x in re.findall(r"implicit ([$%]\w+)", s)}
            if s.startswith("G_BRCOND"):
                condition = get(re.search(r"%\d+", s)[0])
                if condition is None:
                    return test_flags.TRAP
                if condition:
                    jump = re.search(r"%(bb\.\d+)", s)[1]
                    break
                continue
            if s.startswith("G_BR "):
                jump = re.search(r"%(bb\.\d+)", s)[1]
                break
            left, _, code = s.partition(" = ")
            place, _, typ = left.partition(":")
            names = re.findall(r"%\d+|\$\w+", code)
            op = OPCODE.match(code)[1]
            if op == "G_PHI":
                pairs = re.findall(r"(%\d+)(?:\([^)]*\))?, %(bb\.\d+)", code)
                phis[place] = regs[next(v for v, b in pairs if b == came)]
                types[place] = re.search(r"\((.*)\)", typ)[1]
                continue
            regs.update(phis)
            phis = {}
            ty = re.search(r"\((.*)\)", typ)[1] if typ else re.search(r"\((.*)\)", code)[1]
            types[place] = ty
            n, w = lanes_of(ty)
            if op == "COPY":
                regs[place] = raw(names[0])
            elif op == "IMPLICIT_DEF":
                regs[place] = NOTHING
            elif op == "G_CONSTANT":
                regs[place] = int(code.split()[-1]) % (1 << w)
            elif op == "G_IMPLICIT_DEF":
                regs[place] = choose(w) if n is None else [choose(w) for _ in range(n)]
            elif op == "G_FREEZE":
                old = get(names[0])
                regs[place] = [choose(w) if x is None else x for x in old] if n else choose(w) if old is None else old
            elif "VECTOR" in op:
                numbers = [int(x) for x in re.findall(r", (-?\d+)(?=,|$)", code)]
                regs[place] = vector_op(op, ty, [get(x) for x in names], numbers, split_mask(code))
            else:
                assert n is None and ("G_ICMP" not in op or "intpred(ult)" in code), code
                flags = code.split(op)[0].split()
                regs[place] = test_flags.value(op, flags, w, [get(x) for x in names], [lanes_of(types[x])[1] for x in names])
                assert regs[place] != test_flags.TRAP
        came, here = here, jump
    raise AssertionError("the reference needs a terminating program")


def flat(x):
    return x if type(x) is list else [x]


def allowed(source, target):
    """The refinement of all lanes together."""
    if source == test_flags.TRAP:
        return True
    return target != test_flags.TRAP and source.keys() == target.keys() and all(
        a in (None, b) for k in source for a, b in zip(flat(source[k]), flat(target[k]), strict=True))


def entry_types(*sides):
    return {m[2]: m[1] for lines in sides for s in lines if (m := re.search(r"_\((.*)\) = COPY (\$\w+)$", s))}


def graph(lines, side="old"):
    return region_graph.graph_of(fx.module({"f": lines}), "f", side).doc


def machine_errors(functions):
    """The exit code of `llc`, the errors of MachineVerifier and the end of the text. The input is that of `Production`."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "pairs.mir"
        path.write_text(legal_mir.declared(functions))
        done = subprocess.run([fx.LLC, "-run-pass=none", "-verify-machineinstrs", str(path), "-o", os.devnull],
                              capture_output=True, text=True)
    return done.returncode, re.findall(r"^\*\*\* Bad machine code: (.*?) \*\*\*$", done.stderr, re.M), done.stderr[-600:]


def lean(body):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Vectors.lean"
        path.write_text("import GMIR\nopen GMIR\nset_option maxRecDepth 8192\n" + body)
        done = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True,
                              env={"LEAN_NUM_THREADS": "4", **os.environ})
    if done.returncode:
        raise AssertionError(done.stdout[:3000] + done.stderr[:1000])
    return done.stdout


# Each row has the operand types, the code of %r, its type and the operation of GMIR/Vector.lean. In the last one,
# `{k}` is the list of the registers of operand `k`, and `{k[0]}` is a scalar register.
def forms():
    out = []
    for n, w in ((2, 1), (2, 16), (3, 32), (4, 8), (4, 32), (8, 16), (5, 64)):
        v, s, wide = f"<{n} x i{w}>", f"i{w}", f"i{2 * w + 1}"
        many = ", ".join(f"%o{k}" for k in range(n))
        regs = "[" + ", ".join(f"{{{k}[0]}}" for k in range(n)) + "]"
        out += [([s] * n, f"G_BUILD_VECTOR {many}", v, f".build {w} {regs}"),
                ([wide] * n, f"G_BUILD_VECTOR_TRUNC {many}", v, f".buildTrunc {2 * w + 1} {w} {regs}"),
                ([s], "G_SPLAT_VECTOR %o0", v, f".splat {w} {n} {{0[0]}}"),
                ([wide], "G_SPLAT_VECTOR %o0", v, f".splatTrunc {2 * w + 1} {w} {n} {{0[0]}}"),
                ([v, v], "G_CONCAT_VECTORS %o0, %o1", f"<{2 * n} x i{w}>", f".concat {w} [{{0}}, {{1}}]"),
                ([v, v, v], "G_CONCAT_VECTORS %o2, %o0, %o1", f"<{3 * n} x i{w}>", f".concat {w} [{{2}}, {{0}}, {{1}}]"),
                ([f"<{2 * n} x i{w}>"], f"G_EXTRACT_SUBVECTOR %o0, {n}", v, f".extractSub {w} {{0}} {n} {n}"),
                ([f"<{3 * n} x i{w}>", v], f"G_INSERT_SUBVECTOR %o0, %o1, {n}", f"<{3 * n} x i{w}>",
                 f".insertSub {w} {{0}} {{1}} {n}"),
                ([v, "i32"], "G_EXTRACT_VECTOR_ELT %o0, %o1", s, f".extractElt {w} 32 {{0}} {{1[0]}}"),
                ([v, s, "i32"], "G_INSERT_VECTOR_ELT %o0, %o1, %o2", v, f".insertElt {w} 32 {{0}} {{1[0]}} {{2[0]}}")]
        for k in (0, n - 1, n, n + 1, (1 << 32) - 1):
            out += [([v], f"G_EXTRACT_VECTOR_ELT %o0, %k{k}", s, f".extractAt {w} {{0}} {k}"),
                    ([v, s], f"G_INSERT_VECTOR_ELT %o0, %o1, %k{k}", v, f".insertAt {w} {{0}} {{1[0]}} {k}")]
        for mask in ([*range(n)], [*range(n, 2 * n)], [2 * n - 1, None, 0], [None, None], [0] * (n + 1), [n, 0, None, n - 1, 1]):
            text = ", ".join("undef" if x is None else str(x) for x in mask)
            shown = ", ".join("none" if x is None else f"some {x}" for x in mask)
            out.append(([v, v], f"G_SHUFFLE_VECTOR %o0, %o1, shufflemask({text})", f"<{len(mask)} x i{w}>",
                        f".shuffle {w} {{0}} {{1}} [{shown}]"))
    return out


def function_of(types, code, to):
    """A function for the readers. The register names only number the inputs: their sizes are not those of the types."""
    lines = [f"%o{k}:_({t}) = COPY $vgpr{40 * k}" for k, t in enumerate(types)]
    lines += [f"%k{k}:_(i32) = G_CONSTANT i32 {int(k)}" for k in re.findall(r"%k(\d+)", code)]
    return fx.number([*lines, f"%r:_({to}) = {code}", f"S_ENDPGM 0, implicit %r({to})"])


class Meaning(unittest.TestCase):
    BASE = 200

    def test_the_theorems(self):
        """The theorems use the standard axioms only, and the files have no unproved part."""
        names, text = [], ""
        for file in ("Vector", "Reorder", "ChoiceReorder", "Indexed"):
            source = (fx.ROOT / f"GMIR/{file}.lean").read_text()
            self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", source))
            space = []
            for m in re.finditer(r"^(namespace|end|theorem) ([\w.]+)", source, re.M):
                if m[1] == "namespace":
                    space.append(m[2])
                elif m[1] == "end":
                    space.pop()
                else:
                    names.append(".".join([*space, m[2]]))
        for name in ("GMIR.VectorOp.lower_sound", "GMIR.Lanes.splat_freeze_to_freeze_splat", "GMIR.Program.Refines.reorder",
                     "GMIR.ChoiceProgram.Refines.reorder"):
            self.assertIn(name, names)
        text = lean("\n".join(f"#print axioms {n}" for n in names))
        for name in names:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_the_importer_writes_the_proved_instructions(self):
        """`rfl` between the instructions of each vector operation and `VectorOp.lower`, and between the result registers."""
        body = []
        for types, code, to, op in forms():
            doc = graph(function_of(types, code, to))
            order = [i["id"] for i in doc["instrs"]]
            seen = [o["read"]["def"][:-2] for o in doc["exits"][0]["observes"]]
            # The last definition before the operation is an entry copy or a constant.
            first = max(k for k, i in enumerate(doc["instrs"]) if i["opKey"] == "const" and ":" not in i["id"]
                        or any("loc" in r for r in i["reads"])) + 1
            mine = [i for i in order[first:] if doc["instrs"][order.index(i)]["defs"]]
            names = {i + "#0": k for k, i in enumerate(order[:first])}
            names |= {i + "#0": self.BASE + k for k, i in enumerate(mine)}
            p = region_program.Program(doc, names)
            insts = [i for i in p.blocks[0][0] if i[1] >= self.BASE]
            self.assertEqual([i[1] for i in insts], [*range(self.BASE, self.BASE + len(mine))], code)
            operands, at = [], 0
            for t in types:
                n = lanes_of(t)[0] or 1
                operands.append([*range(at, at + n)])
                at += n
            term = f"VectorOp{op.format(*operands)}".replace("VectorOp.", "(VectorOp.", 1) + ")"
            body += [f"example : VectorOp.lower {self.BASE} {term} = {region_program.lean_list(map(region_program.lean_inst, insts))} := by rfl",
                     f"example : VectorOp.results {self.BASE} {term} = {[names[x + '#0'] for x in seen]} := by rfl",
                     f"example : VectorOp.Formed {term} := by simp [VectorOp.Formed]"]
        self.assertGreater(len(body), 500)
        lean("\n".join(body))

    def test_the_typed_operations_agree_with_langref(self):
        """`VectorOp.eval` and `vector_op` on defined and poison lanes, and on each kind of index."""
        body, want = [
            "def given (rows : List (Nat × List (Option Nat))) : Regs := fun w r =>",
            "  match (rows.flatMap fun row => row.2.map fun x => (row.1, x))[r]? with",
            "  | some (v, some x) => if v = w then .val (BitVec.ofNat w x) else .poison",
            "  | _ => .poison",
            "def shown {w : Nat} (xs : Lanes w) : String := \" \".intercalate (xs.map fun x =>",
            "  match x with | .poison => \"p\" | .val y => toString y.toNat)"], []
        for types, code, to, op in forms():
            n = lanes_of(types[0])[0]
            dynamic = "VECTOR_ELT" in code and "%k" not in code and types[-1] == "i32"
            for case in ("first", "last", "past end", "poison index", "poison lane") if dynamic else ("first", "poison lane"):
                rows, values = [], []
                for t in types:
                    m, w = lanes_of(t)
                    row = [None if case == "poison lane" else 1] + [0] * ((m or 1) - 1)
                    if dynamic and len(values) == len(types) - 1:
                        row = [{"first": 0, "last": n - 1, "past end": n, "poison index": None, "poison lane": 0}[case]]
                    rows.append(f"({w}, [{', '.join('none' if x is None else f'some {x}' for x in row)}])")
                    values.append(row if m else row[0])
                operands, at = [], 0
                for x in values:
                    operands.append([*range(at, at + len(flat(x)))])
                    at += len(flat(x))
                body.append(f"#eval IO.println (shown (VectorOp.eval (given [{', '.join(rows)}]) ({op.format(*operands)})))")
                by_name = {f"$vgpr{40 * k}": x for k, x in enumerate(values)}
                result, = run(function_of(types, code, to), by_name).values()
                want.append(" ".join("p" if x is None else str(x) for x in flat(result)))
        self.assertEqual(lean("\n".join(body)).splitlines(), want)


class Import(unittest.TestCase):
    V = "<4 x i32>"

    def program(self, types, code, to):
        return region_program.Program(graph(function_of(types, code, to)))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_pairs_are_legal_machine_code(self):
        """MachineVerifier accepts each pair of this stage. It rejects the index of 64 bits with the reason of the importer."""
        cases = {**vector_cases.build(), **vector_cases.rejected()}
        wide = cases.pop("wide_index_lanes")
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in cases.items()})
            self.assertEqual((code, found), (0, []), text)
        self.assertEqual(machine_errors({"wide": wide[0]})[1], ["Index type must match VectorIdxTy"])


class Choices(unittest.TestCase):
    """27C03. The function proofs are checked by Production."""

    @staticmethod
    def result(lines, x, second=1):
        choices = iter((0, second))
        return tuple(flat(*run(lines, {"$vgpr0": x}, lambda w: next(choices)).values()))

    @staticmethod
    def source_matches(source, x, lanes):
        """Each negative pair has a fixed source or repeats a single value.

        A matching free value must be the first observed lane. A defined
        freeze or a constant ignores that choice.
        """
        old, = run(source, {"$vgpr0": x}, lambda w: lanes[0]).values()
        return all(a is None or a == b for a, b in zip(old, lanes, strict=True))

    def test_a_free_first_lane_is_not_a_free_second_lane(self):
        shared, _, _ = vector_cases.choices()["c03_one_read_to_two_reads"]
        self.assertTrue(self.source_matches(shared, None, (2, 2)))
        self.assertFalse(self.source_matches(shared, None, (2, 3)))
        fixed, _, _ = vector_cases.choices()["c03_undefined_lane_back"]
        self.assertTrue(self.source_matches(fixed, 3, (0, 3)))
        self.assertFalse(self.source_matches(fixed, 3, (1, 3)))

    def test_each_lane_alone_is_not_enough(self):
        source, target, _ = vector_cases.choices()["c03_splat_to_two_freezes"]
        self.assertEqual(self.result(source, None), (0, 0))
        self.assertEqual(tuple(flat(*run(source, {"$vgpr0": None}, lambda w: 1).values())), (1, 1))
        self.assertEqual(self.result(target, None), (0, 1))


def marked_entry(types):
    """Mark the first lane, leaving all other lanes clear."""
    return {r: 1 if (n := lanes_of(t)[0]) is None else [1] + [0] * (n - 1) for r, t in types.items()}


@fx.real_library_check
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = vector_cases
    # The text that MachineVerifier accepts (`machine_errors`). AMDGPU has no legal operation on several of these types.
    MODULE = staticmethod(legal_mir.declared)
    # Each shard checks the library twice, so more shards cost more than they save.
    SHARDS = 8

    # The refutation of a local statement is no claim about the function.
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_verdicts_and_strict_replay(self):
        same = {n for n, c in self.cases.items() if c[2] == vector_cases.SAME}
        for name in sorted(same):
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["scope"]), (vector_cases.SAME, None))
                self.assertNotIn((row.get("function") or {}).get("status"), ("PROVED", "REFUTED"))
                self.assertFalse(row["regionInstances"])
        everything = self.cases, self.rows
        self.cases, self.rows = ({n: x for n, x in part.items() if n not in same} for part in everything)
        super().test_verdicts_and_strict_replay()

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            types = entry_types(source, target)
            given = self.given(name, types) if expected == flag_cases.REFUTED else marked_entry(types)
            with self.subTest(name):
                if name in vector_cases.choices():
                    if expected == flag_cases.REFUTED:
                        x = given["$vgpr0"]
                        if name == "c03_splat_to_one_read":
                            self.assertIsNotNone(x)
                            lanes, = run(target, given, lambda w: (x ^ 1) & 3).values()
                        else:
                            lanes = Choices.result(target, x)
                        self.assertFalse(Choices.source_matches(source, x, lanes))
                    else:
                        self.assertEqual(Choices.result(source, None, 0), Choices.result(target, None, 0))
                elif expected != flag_cases.OPEN:
                    self.assertEqual(allowed(run(source, given), run(target, given)), expected != flag_cases.REFUTED, given)

    def given(self, name, types):
        """The input of the kernel theorem. A register that it does not name is poison."""
        out = {r: None if lanes_of(t)[0] is None else [None] * lanes_of(t)[0] for r, t in types.items()}
        for place, x in self.rows[name]["function"]["inputs"].items():
            register, form = view(place) or (place, None)
            if form is None:
                out[register] = x
            else:
                out[register][int(re.search(r"\[(\d+):", place)[1])] = x
        return out

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def rejects(self, path, **changes):
        """Each change has correct digests in all files, so the check of the composition decides."""
        copies = forged(path, changes)
        for copied in copies:
            self.addCleanup(shutil.rmtree, copied)
        *found, last = answers([*copies, path], jobs=4)
        for name, answer in zip(changes, found, strict=True):
            with self.subTest(name):
                self.assertRegex(answer, "^REJECTED ")
                self.assertNotIn("proof-plan", answer)
        self.assertEqual(last, "ACCEPTED")

    def diff(self, folder, cases):
        """The output directory and the report rows of one more run."""
        here = Path(tempfile.mkdtemp(prefix=folder + "-", dir=self.root))
        for side, which in enumerate(("before", "after")):
            (here / (which + ".mir")).write_text(self.MODULE({n: c[side] for n, c in cases.items()}))
        done = test_flags.gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out",
                               env=test_flags.environment({}))
        native_report.completed(done)
        return here / "out", native_report.functions(here / "out")

    def test_pairs_without_a_claim(self):
        """Two names of one register, and an index that the verifier rejects."""
        self.unclaimed(vector_cases.rejected())

    def unclaimed(self, cases):
        """The report rows of one more run, in which no function has a claim."""
        _, rows = self.diff("rejected", cases)
        self.assertEqual(rows.keys(), cases.keys())
        for name, row in rows.items():
            with self.subTest(name):
                self.assertNotIn(row["status"], ("PROVED", "REFUTED"))
                self.assertNotIn((row.get("function") or {}).get("status"), ("PROVED", "REFUTED"))
        return rows


if __name__ == "__main__":
    unittest.main()
