"""Fixed-length integer vectors: acceptance cases 27C01 to 27C09.

`run` interprets MIR text from the rules of MachineVerifier.cpp, LangRef and GenericOpcode.md. It uses
nothing of the pipeline. `Meaning` compares it with the typed operations of GMIR/Vector.lean, and the
instructions of the importer with `VectorOp.lower`. `Import` checks forms without a claim. `Choices` checks
the correlation of lanes with the model of region_choice.py. `Production` runs the pairs of vector_cases.py
through `gmir diff` and strict replay.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import flag_cases
import legal_mir
import region_choice
from explicit_semantics import execute as execute_choice
import region_compose
import region_fixtures as fx
import region_graph
import region_program
import region_replay
import region_schedule
import region_vector
import test_flags
import vector_cases
from mir import Invalid, Unsupported
from region_core.canon import InvalidProgram, RegionError, loads
from region_core.exec import POISON
from region_core.storage import shared_inputs, units, view
from test_region_choice import registers as entry_registers
from test_region_replay import answers, forged

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OPCODE = re.compile(r"(?:[a-z]+ )*(G_[A-Z_]+|COPY|IMPLICIT_DEF)")
# The mark of a register without a value. COPY and G_PHI move it. Each other instruction takes a new value for the register.
NOTHING = "nothing"


def lanes_of(ty):
    m = re.fullmatch(r"<(\d+) x i(\d+)>", ty)
    return (int(m[1]), int(m[2])) if m else (None, int(ty[1:]))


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

    def test_phi_lane_readers(self):
        body = """bb.0:
%a:_(<2 x i32>) = COPY $d0
%b:_(<2 x i32>) = G_IMPLICIT_DEF
%c:_(i32) = COPY $w0
%t:_(i1) = G_TRUNC %c(i32)
G_BRCOND %t(i1), %bb.2
bb.1:
G_BR %bb.2
bb.2:
%v:_(<2 x i32>) = G_PHI %b(<2 x i32>), %bb.1, %a(<2 x i32>), %bb.0
%k:_(i64) = G_CONSTANT i64 1
%r:_(i32) = G_EXTRACT_VECTOR_ELT %v(<2 x i32>), %k(i64)
$w0 = COPY %r(i32)
RET_ReallyLR implicit $w0"""

        def read(lines):
            text = fx.module({"f": lines}, triple="aarch64", cpu="generic", features="")
            return region_graph.graph_of(text, "f", "old").doc

        doc = read(body)
        phi, = [i["id"] for i in doc["instrs"] if i["opKey"] == "phi"]
        undef, = [i["id"] for i in doc["instrs"] if i["opKey"] == "G_IMPLICIT_DEF"]
        incoming = {e["from"]: e["transfer"] for e in doc["edges"] if e["to"] == "bb.2"}
        self.assertEqual([t["def"] for ts in incoming.values() for t in ts], [phi + "#0"] * 2)
        self.assertEqual(incoming["bb.1"][0]["value"]["def"], undef + "#0")
        self.assertTrue(phi.endswith("~1") and undef.endswith(":1"))
        # A nonconstant index can read both lanes.
        dynamic = read(body.replace("G_CONSTANT i64 1", "COPY $x1"))
        self.assertEqual(sum(i["opKey"] == "phi" for i in dynamic["instrs"]), 2)
        with self.assertRaisesRegex(Invalid, "index type"):
            read(body.replace("i64", "i32"))

    def test_illegal_forms_are_rejected(self):
        """27C06, 27C07 and 27C09: forms that MachineVerifier.cpp rejects at the pin."""
        v, half = self.V, "<2 x i32>"
        for types, code, to in (
                (["i32"] * 3, "G_BUILD_VECTOR %o0, %o1, %o2", v), (["i32"] * 5, "G_BUILD_VECTOR %o0, %o1, %o2, %o3, %o4", v),
                (["i16"] * 4, "G_BUILD_VECTOR %o0, %o1, %o2, %o3", v), (["i64"] * 4, "G_BUILD_VECTOR %o0, %o1, %o2, %o3", v),
                (["i32"] * 4, "G_BUILD_VECTOR_TRUNC %o0, %o1, %o2, %o3", v),
                (["i16"], "G_SPLAT_VECTOR %o0", v), ([half], "G_CONCAT_VECTORS %o0", half),
                ([half, half], "G_CONCAT_VECTORS %o0, %o1", "<3 x i32>"), ([half, v], "G_CONCAT_VECTORS %o0, %o1", "<6 x i32>"),
                ([v], "G_EXTRACT_SUBVECTOR %o0, 1", half), ([v], "G_EXTRACT_SUBVECTOR %o0, 4", half),
                ([v], "G_EXTRACT_SUBVECTOR %o0, -2", half), ([v, half], "G_INSERT_SUBVECTOR %o0, %o1, 1", v),
                ([v, half], "G_INSERT_SUBVECTOR %o0, %o1, 4", v), ([v, "<2 x i16>"], "G_INSERT_SUBVECTOR %o0, %o1, 0", v),
                ([v, v], "G_SHUFFLE_VECTOR %o0, %o1, shufflemask(0, 1, 2)", v),
                ([v, v], "G_SHUFFLE_VECTOR %o0, %o1, shufflemask(0, 1, 2, 8)", v),
                ([v, half], "G_SHUFFLE_VECTOR %o0, %o1, shufflemask(0, 1, 2, 3)", v),
                # The index has the type VectorIdxTy, which has 32 bits for AMDGPU.
                ([v, "i64"], "G_EXTRACT_VECTOR_ELT %o0, %o1", "i32"), ([v, "i16"], "G_EXTRACT_VECTOR_ELT %o0, %o1", "i32"),
                ([v, "i32", "i64"], "G_INSERT_VECTOR_ELT %o0, %o1, %o2", v)):
            with self.subTest(code=code, types=types), self.assertRaises(Invalid):
                self.program(types, code, to)

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_pairs_are_legal_machine_code(self):
        """MachineVerifier accepts each pair of this stage. It rejects the index of 64 bits with the reason of the importer."""
        cases = {**vector_cases.build(), **vector_cases.rejected()}
        wide = cases.pop("wide_index_lanes")
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in cases.items()})
            self.assertEqual((code, found), (0, []), text)
        self.assertEqual(machine_errors({"wide": wide[0]})[1], ["Index type must match VectorIdxTy"])

    def test_other_forms_have_no_program(self):
        v = self.V
        for types, code, to in (
                ([v, v], "G_SHUFFLE_VECTOR %o0, %o1, shufflemask(0, -2, 2, 3)", v), ([v, v], "G_FADD %o0, %o1", v),
                (["<4 x f32>"], "COPY %o0", "<4 x f32>"), (["<vscale x 4 x i32>"], "COPY %o0", "<vscale x 4 x i32>"),
                (["<4 x p1>"], "COPY %o0", "<4 x p1>"), ([v], "G_IMPLICIT_DEF", v), ([v], "G_FREEZE %o0", v),
                (["i32"], "G_SPLAT_VECTOR %o0", "<vscale x 4 x i32>"), ([v], "G_BITCAST %o0", "<2 x p1>"),
                ([f"<{region_vector.MAX_LANES + 1} x i32>"], "COPY %o0", f"<{region_vector.MAX_LANES + 1} x i32>"),
                ([v, "i32"], "G_EXTRACT_VECTOR_ELT %o0, %o1", "i16"),
                (["i32", "i32"], "G_EXTRACT_VECTOR_ELT %o0, %o1", "i32")):
            with self.subTest(code=code), self.assertRaises((Unsupported, region_program.Unsupported)):
                self.program(types, code, to)

    def test_a_definition_after_its_use(self):
        """The lanes do not read a constant index or an IMPLICIT_DEF register, but the order of the MIR is checked."""
        v = "%v:_(<2 x i32>) = COPY $vgpr0_vgpr1"
        for late, use, ty in (("%k:_(i32) = G_CONSTANT i32 1", "%r:_(i32) = G_EXTRACT_VECTOR_ELT %v(<2 x i32>), %k(i32)", "i32"),
                              ("%k:vgpr_32(i32) = IMPLICIT_DEF", "%r:_(<2 x i32>) = G_BUILD_VECTOR %k(i32), %k(i32)", "<2 x i32>")):
            end = f"S_ENDPGM 0, implicit %r({ty})"
            graph(fx.number([v, late, use, end]))
            with self.subTest(late), self.assertRaisesRegex(InvalidProgram, "definition after its use"):
                graph(fx.number([v, use, late, end]))

    def test_an_opaque_operation_keeps_its_vector_types(self):
        """The same lanes in another vector shape are another operation."""
        keys = [next(i["opKey"] for i in graph(function_of([t], "G_INTTOPTR %o0", "<2 x i32>"))["instrs"] if "G_INTTOPTR" in i["opKey"])
                for t in ("<4 x i16>", "<8 x i8>")]
        self.assertNotEqual(*keys)

    def test_a_function_without_vectors_does_not_change(self):
        doc = graph(fx.block("%r = G_XOR %x, %y", "%r"))
        self.assertIs(region_vector.lower(doc), doc)

    def test_two_shapes_of_one_register(self):
        """The inputs would have different names. So the pair has no claim, and in particular no counterexample."""
        def check(old, new):
            region_vector.check_views(old, new, units)
        pair = "$vgpr0_vgpr1"
        check([pair + "[0:2xi32]", "$vgpr2_lo16"], [pair + "[1:2xi32]", "$vgpr2_hi16", "$sgpr0"])
        for old, new in ((pair + "[0:2xi32]", pair + "[0:4xi16]"), (pair + "[0:2xi32]", pair), (pair + "[0:2xi32]", "$vgpr1"),
                         (pair + "[0:2xi32]", "$vgpr1_vgpr2"), ("$vgpr2[0:2xi16]", "$vgpr2_lo16")):
            with self.subTest(old=old, new=new):
                for sides in (([old], [new]), ([new], [old]), ([old, new], [])):
                    with self.assertRaisesRegex(Unsupported, "register-view"):
                        check(*sides)
        # The lanes of one shape are independent inputs, also in the contract.
        self.assertIsNone(shared_inputs([pair + "[0:2xi32]"], [pair + "[1:2xi32]", "$vgpr2"]))
        for old, new in ((pair + "[0:2xi32]", pair + "[0:4xi16]"), (pair + "[0:2xi32]", "$vgpr1"), (pair + "[0:2xi32]", pair)):
            self.assertIsNotNone(shared_inputs([old], [new]))
        # Without lanes, the contract has the rule (`register-overlap`). A function can read a part of what it returns.
        for old, new in ((pair, "$vgpr0"), ("$vgpr2", "$vgpr2_lo16"), (pair, "$vgpr1_vgpr2")):
            with self.subTest(old=old, new=new):
                check([old], [new])
                self.assertIsNotNone(shared_inputs([old], [new]))


class Schedule(unittest.TestCase):
    def test_the_way_back(self):
        """`codes` undoes an order with the rule of `pullInsts`."""
        self.assertEqual(region_schedule.codes([[], [0, 1]]), [[], []])
        row = [2, 0, 3, 1, 4]
        code, = region_schedule.codes([row])
        self.assertEqual(code, [1, 2])
        self.assertEqual([row.pop(k) for k in code] + row, [0, 1, 2, 3, 4])

    def test_dependencies(self):
        """A read, a write after a read and a second write keep their order."""
        insts = [(32, 1, "a"), (32, 2, "b"), (32, 1, "c"), (32, 3, "d")]
        reads = dict(a=[(32, 9)], b=[(32, 1)], c=[(32, 8)], d=[(32, 8)])
        self.assertEqual(region_schedule.depends(insts, lambda i: reads[i[2]], lambda i: i[:2]), [set(), {0}, {0, 1}, set()])

    def test_a_floating_point_site_keeps_its_order(self):
        """`FPProgram` has no theorem about another order, so neither the composer nor the renderer accepts one."""
        code = fx.number(["%a:_(f16) = COPY $vgpr0_lo16", "%b:_(f32) = G_FPEXT %a(f16)", "%c:_(f16) = G_FCANONICALIZE %a",
                          "S_ENDPGM 0, implicit %b(f32), implicit %c(f16)"])
        # `project` writes the formats into the keys of the conversions. `graph_of` does not.
        graphs = {s: region_replay.project(fx.module({"f": code}), "f", s)[2].doc for s in ("old", "new")}
        coverage = dict(deletions=[], contextBlocks=[dict(map="parallel", oldNodes=[[0, 3]], newNodes=[[0, 3]])])
        doc = region_compose.compose(graphs, coverage, [])
        self.assertIn("FPProgram.Refines", region_program.render(doc, graphs, {})[2])
        with self.assertRaisesRegex(region_compose.Failure, "floating-point site"):
            region_compose.Composer(graphs, coverage, [], scheduled=True)
        for row in ([0, 1, 2], [0, 2, 1]):
            with self.subTest(row), self.assertRaisesRegex(RegionError, "composition.schedule with a floating-point site"):
                region_program.render(dict(doc, schedule=dict(old=[row], new=[row])), graphs, {})


class Slots(unittest.TestCase):
    def test_a_congruent_step_has_no_slots(self):
        """Only a region can name shared outputs. The field itself is rejected, also with the value null."""
        def side(extra, read):
            return fx.number(["%x:_(i32) = COPY $vgpr0", "%c:_(i32) = G_CONSTANT i32 5", *extra,
                              f"%r:_(i32) = G_XOR %x, {read}", "S_ENDPGM 0, implicit %r(i32)"])
        graphs = dict(old=graph(side([], "%c")), new=graph(side(["%d:_(i32) = G_CONSTANT i32 5"], "%d"), "new"))
        coverage = dict(deletions=[], contextBlocks=[
            dict(map=[[0, 0], [1, 1], [2, 3], [3, 4]], oldNodes=[[0, 4]], newNodes=[[0, 5]])])
        doc = region_compose.compose(graphs, coverage, [])
        region_program.render(doc, graphs, {})
        step, = [s for b in doc["blocks"] for s in b["steps"] if s["kind"] == "congruent"]
        for value in (None, [], [0], [0, 0]):
            step["slots"] = value
            with self.subTest(slots=value), self.assertRaisesRegex(RegionError, "composition step slots"):
                region_program.render(doc, graphs, {})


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

    def check_trace(self, lines, x):
        p = region_choice.ChoiceProgram(graph(lines))
        choices = iter((0, 1))
        # A freeze following a pick receives a defined lane and consumes no fresh bits.
        picked = {i[2] for i in p.blocks[0][0] if i[0] == "pick"}
        coins = [next(choices) if region_choice.is_site(i) and not (i[0] == "freeze" and i[3] in picked)
                 else 0 for i in p.blocks[0][0]]
        end = execute_choice(p, [coins], entry_registers({"$vgpr0": (32, x)}))
        self.assertEqual(tuple(None if v == POISON else v for *_, v in end[2]), self.result(lines, x))

    def test_the_model_and_the_reference(self):
        for name, (source, target, good) in vector_cases.choices().items():
            with self.subTest(name):
                x = 1 if name == "c03_splat_to_one_read" else None
                self.check_trace(source, x)
                self.check_trace(target, x)
                if not good:
                    self.assertFalse(self.source_matches(source, x, self.result(target, x)))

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

    PAIR, ONE = "%{}:_(<2 x i2>) = G_BUILD_VECTOR %{}(i2), %{}(i2)", "%u:vgpr_32(i2) = IMPLICIT_DEF"
    TWO = "%{}:_(<2 x i2>) = G_SHUFFLE_VECTOR %{}(<2 x i2>), %{}, shufflemask({})"

    def test_the_operands_of_one_instruction_share_an_undefined_value(self):
        """IMPLICIT_DEF gives one value to all operands of one instruction, and another one to the next instruction."""
        word, vector = "%u:vgpr_32(i32) = IMPLICIT_DEF", "%u:_(<2 x i2>) = IMPLICIT_DEF"
        base = "%n:_(<2 x i2>) = G_IMPLICIT_DEF"
        for count, *code in (
                (1, self.ONE, self.PAIR.format("r", "u", "u")), (1, self.ONE, "%r:_(<2 x i2>) = G_SPLAT_VECTOR %u(i2)"),
                (2, self.ONE, "%q:_(i2) = COPY %u(i2)", self.PAIR.format("r", "u", "q")),
                (2, self.ONE, self.PAIR.format("s", "u", "u"), self.PAIR.format("t", "u", "u"), self.TWO.format("r", "s", "t", "0, 2")),
                (1, vector, self.TWO.format("r", "u", "u", "0, 2")), (2, vector, self.TWO.format("r", "u", "u", "0, 3")),
                (2, vector, "%r:_(<2 x i2>) = G_FREEZE %u(<2 x i2>)"),
                # The index of an insertion: 2 lanes of the vector, 1 index that each lane reads, 0 for the position.
                (3, base, word, "%x:_(i2) = G_CONSTANT i2 1", "%r:_(<2 x i2>) = G_INSERT_VECTOR_ELT %n, %x(i2), %u(i32)")):
            lines = fx.number([*code, "S_ENDPGM 0, implicit %r(<2 x i2>)"])
            with self.subTest(code=code):
                p = region_choice.ChoiceProgram(graph(lines))
                p.require_supported()
                self.assertEqual(sum(i[0] == "pick" for i in p.blocks[0][0]), count)
                if word not in code:
                    self.check_trace(lines, None)

    def test_a_definition_without_a_reader_goes_away(self):
        """The choices of the operation replace the reads. A definition with another reader stays."""
        copied = "%q:_(i2) = COPY %u(i2)"
        for left, *code in (([], self.PAIR.format("r", "u", "u")), ([], copied, self.PAIR.format("r", "u", "q")),
                            (["IMPLICIT_DEF"], "%a:_(i2) = G_FREEZE %u(i2)", self.PAIR.format("r", "u", "a"))):
            doc = graph(fx.number([self.ONE, *code, "S_ENDPGM 0, implicit %r(<2 x i2>)"]))
            with self.subTest(code=code):
                self.assertEqual([i["opKey"] for i in doc["instrs"] if i["opKey"] in ("IMPLICIT_DEF", "COPY")
                                  and ":" not in i["id"]], left)

    def test_each_iteration_reads_a_new_undefined_value(self):
        lines = fx.number(["bb.0:", "%z:_(i2) = G_CONSTANT i2 0", "%o:_(i1) = G_CONSTANT i1 1", "%f:_(i1) = G_CONSTANT i1 0",
                           self.ONE, "%k:_(i32) = G_CONSTANT i32 1", "G_BR %bb.1",
                           "bb.1:", "%a:_(i2) = G_PHI %z(i2), %bb.0, %e(i2), %bb.1", "%c:_(i1) = G_PHI %o(i1), %bb.0, %f(i1), %bb.1",
                           self.PAIR.format("v", "u", "u"), "%e:_(i2) = G_EXTRACT_VECTOR_ELT %v(<2 x i2>), %k(i32)",
                           "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2",
                           "bb.2:", self.PAIR.format("r", "a", "e"), "S_ENDPGM 0, implicit %r(<2 x i2>)"])
        p = region_choice.ChoiceProgram(graph(lines))
        end = execute_choice(p, [[], [], [1] * len(p.blocks[1][0]), []], {})
        self.assertEqual(tuple(v for *_, v in end[2]), (0, 1))
        self.assertEqual(self.result(lines, None), (0, 1))

    def test_a_shared_undefined_value_with_several_uses(self):
        """The correlation of the lanes is a claim only if one operand of one instruction reads the vector."""
        first = [self.ONE, self.PAIR.format("v", "u", "u")]
        index = ["%z:_(i32) = G_CONSTANT i32 0", "%o:_(i32) = G_CONSTANT i32 1"]
        lane = "%{}:_(i2) = G_EXTRACT_VECTOR_ELT %v(<2 x i2>), %{}(i32)"
        for good, *code in (
                (True, "%r:_(<2 x i2>) = COPY %v(<2 x i2>)"), (True, "%r:_(<2 x i2>) = G_FREEZE %v(<2 x i2>)"),
                (True, *index, lane.format("a", "z"), self.PAIR.format("r", "a", "x")),
                (False, self.TWO.format("r", "v", "v", "0, 3")), (False, self.TWO.format("r", "v", "v", "0, 2")),
                (False, *index, lane.format("a", "z"), lane.format("b", "o"), self.PAIR.format("r", "a", "b"))):
            lines = fx.number(["%x:_(i2) = G_CONSTANT i2 0", *first, *code, "S_ENDPGM 0, implicit %r(<2 x i2>)"])
            with self.subTest(code=code):
                p = region_choice.ChoiceProgram(graph(lines))
                if good:
                    p.require_supported()
                else:
                    with self.assertRaisesRegex(region_program.Unsupported, "ambiguous-undefined-value"):
                        p.require_supported()

    def test_the_results_of_one_instruction_count_together(self):
        """A reader of the sum and a reader of the carry can see different values of one undefined operand."""
        word, vector = "%u:vgpr_32(i16) = IMPLICIT_DEF", "%u:_(<2 x i16>) = IMPLICIT_DEF"
        x, y = "%x:_(i16) = G_CONSTANT i16 3", "%y:_(<2 x i16>) = G_BUILD_VECTOR %x(i16), %x(i16)"
        lane = ["%z:_(i32) = G_CONSTANT i32 0", "%v:_(<2 x i16>) = G_BUILD_VECTOR %u(i16), %u(i16)",
                "%e:_(i16) = G_EXTRACT_VECTOR_ELT %v(<2 x i16>), %z(i32)", "%s:_(i16), %c:_(i1) = G_UADDO %e, %x"]
        lanes = [y, "%s:_(<2 x i16>), %c:_(<2 x i1>) = G_UADDO %u, %y"]
        for good, code, results in (
                (True, [vector, x, *lanes], ["%s(<2 x i16>)"]), (True, [vector, x, *lanes], ["%c(<2 x i1>)"]),
                (False, [vector, x, *lanes], ["%s(<2 x i16>)", "%c(<2 x i1>)"]),
                (True, [word, x, *lane], ["%s(i16)"]), (True, [word, x, *lane], ["%c(i1)"]),
                (False, [word, x, *lane], ["%s(i16)", "%c(i1)"])):
            lines = fx.number([*code, "S_ENDPGM 0, " + ", ".join("implicit " + r for r in results)])
            with self.subTest(code=code, results=results):
                p = region_choice.ChoiceProgram(graph(lines))
                if good:
                    p.require_supported()
                else:
                    with self.assertRaisesRegex(region_program.Unsupported, "ambiguous-undefined-value"):
                        p.require_supported()

    def test_a_register_without_a_value_on_one_path(self):
        """No rule reads such a register, so the operation stays opaque."""
        lines = fx.number(["bb.0:", "%c:_(i1) = COPY $vgpr0", self.ONE, "%x:_(i2) = G_CONSTANT i2 1", "G_BRCOND %c(i1), %bb.2",
                           "G_BR %bb.1", "bb.1:", "G_BR %bb.2", "bb.2:", "%p:_(i2) = G_PHI %u(i2), %bb.0, %x(i2), %bb.1",
                           self.PAIR.format("r", "p", "p"), "S_ENDPGM 0, implicit %r(<2 x i2>)"])
        with self.assertRaisesRegex(region_program.Unsupported, "unmodeled-multi-result|unmodeled-opcode"):
            region_choice.ChoiceProgram(graph(lines))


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

    def test_the_counterexamples(self):
        """27C06: the index of the theorem is no position. 27C01: a wrong lane shows on defined unequal lanes."""
        # The batch ledger records only inputs. The production run also has the target trace.
        for name, (source, target, good) in vector_cases.choices().items():
            if not good:
                with self.subTest(name):
                    path = self.evidence(name)
                    given = self.given(name, entry_types(source, target))
                    graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                    (insts, _), = region_program.programs(graphs)["new"].blocks
                    row, = loads((path / "refutation.json").read_bytes())["ends"]["new"]["coins"]
                    picked = {i[2] for i in insts if i[0] == "pick"}
                    coins = iter(row[k] if k < len(row) else 0 for k, i in enumerate(insts)
                                 if region_program.is_site(i) and not (i[0] == "freeze" and i[3] in picked))
                    lanes, = run(target, given, lambda w: next(coins) % (1 << w)).values()
                    self.assertFalse(Choices.source_matches(source, given["$vgpr0"], lanes))
        for name in ("c06_register_wraps_back", "c06_insert_register_outside_back", "c05_unbounded_same_back"):
            with self.subTest(name):
                given = self.rows[name]["function"]["inputs"]
                self.assertGreaterEqual(given["$vgpr9"], 4)
        given = self.rows["c01_wrong_index"]["function"]["inputs"]
        self.assertNotEqual(given["$vgpr10"], given["$vgpr9"])

    def test_an_order_is_checked(self):
        """A composition that moves an instruction over one that it depends on is rejected."""
        path = self.composed(lambda doc: "schedule" in doc)

        def reverse(doc):
            row = max((row for side in doc["schedule"].values() for row in side), key=len)
            row.reverse()

        def repeat(doc):
            row = max((row for side in doc["schedule"].values() for row in side), key=len)
            row[0] = row[1]
        self.rejects(path, reverse=reverse, repeat=repeat, missing=lambda d: d.pop("schedule"),
                     one_side=lambda d: d["schedule"].pop("new"))

    def test_equal_outputs_are_checked(self):
        """Equal lanes have one output of the local statement. The composition names it for each lane."""
        def steps(doc):
            return [s for b in doc["blocks"] for s in b["steps"] if "slots" in s]
        path = self.composed(steps)
        self.rejects(path, missing=lambda d: steps(d)[0].pop("slots"), short=lambda d: steps(d)[0]["slots"].pop(),
                     other=lambda d: steps(d)[0].update(slots=[*range(len(steps(d)[0]["slots"]))]),
                     no_output=lambda d: steps(d)[0].update(slots=[1] * len(steps(d)[0]["slots"])))

    def composed(self, wanted):
        """The evidence of the first function proof whose composition has a property."""
        for name in self.rows:
            file = self.evidence(name) / "composition.json"
            if file.is_file() and wanted(loads(file.read_bytes())):
                return file.parent
        self.fail("no such composition")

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
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        return here / "out", json.loads((here / "out/report.json").read_text())["functions"]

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
