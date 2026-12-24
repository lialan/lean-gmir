"""The lanes of a vector in a function with memory: integration/region_vector.py against GMIR/Vector.lean and LangRef.

The importer lowers a vector before the function gets its Lean program. So this comparison is part of the trust in each
vector load. `Meaning` compares the instructions with `VectorOp.lower`, about which `lower_sound` is a theorem, and the
typed operations with `vector_op`, which uses nothing of the pipeline.
"""
import re
import tempfile
import unittest
from pathlib import Path
import subprocess

import region_fixtures as fx
import region_graph
import region_program
import region_vector


def lanes_of(ty):
    m = re.fullmatch(r"<(\d+) x i(\d+)>", ty)
    return (int(m[1]), int(m[2])) if m else (None, int(ty[1:]))


def vector_op(code, ty, values):
    """One vector instruction. A vector is a list, and None is poison."""
    op, (n, w) = code.split()[0], lanes_of(ty)
    args = [values[int(k)] if kind == "o" else int(k) for kind, k in re.findall(r"%([ok])(\d+)", code)]
    numbers = [int(x) for x in re.findall(r", (\d+)(?=,|$)", code)]
    if op == "G_BUILD_VECTOR":
        return args
    if op == "G_BUILD_VECTOR_TRUNC":
        return [None if x is None else x % (1 << w) for x in args]
    if op == "G_SPLAT_VECTOR":
        return [None if args[0] is None else args[0] % (1 << w)] * n
    if op == "G_CONCAT_VECTORS":
        return [x for part in args for x in part]
    if op == "G_EXTRACT_SUBVECTOR":
        return args[0][numbers[-1]:numbers[-1] + n]
    if op == "G_INSERT_SUBVECTOR":
        return [args[1][k - numbers[-1]] if 0 <= k - numbers[-1] < len(args[1]) else x for k, x in enumerate(args[0])]
    if op == "G_SHUFFLE_VECTOR":
        both = args[0] + args[1]
        return [None if x.strip() == "undef" else both[int(x)] for x in re.search(r"shufflemask\((.*)\)", code)[1].split(",")]
    index, vector = args[-1], args[0]
    legal = index is not None and index < len(vector)
    if op == "G_EXTRACT_VECTOR_ELT":
        return [vector[index] if legal else None]
    assert op == "G_INSERT_VECTOR_ELT", op
    return [args[1] if k == index else x for k, x in enumerate(vector)] if legal else [None] * n


def forms():
    """(operand types, code of the instruction, result type, operation of GMIR/Vector.lean). `{k}` is the list of the
    registers of the operand `k`, and `{k[0]}` is a scalar register."""
    out = []
    for n, w in ((2, 1), (2, 16), (3, 32), (4, 8), (4, 32), (8, 16)):
        v, s, wide = f"<{n} x i{w}>", f"i{w}", f"i{2 * w + 1}"
        many, regs = ", ".join(f"%o{k}" for k in range(n)), "[" + ", ".join(f"{{{k}[0]}}" for k in range(n)) + "]"
        out += [([s] * n, f"G_BUILD_VECTOR {many}", v, f".build {w} {regs}"),
                ([wide] * n, f"G_BUILD_VECTOR_TRUNC {many}", v, f".buildTrunc {2 * w + 1} {w} {regs}"),
                ([s], "G_SPLAT_VECTOR %o0", v, f".splat {w} {n} {{0[0]}}"),
                ([v, v, v], "G_CONCAT_VECTORS %o2, %o0, %o1", f"<{3 * n} x i{w}>", f".concat {w} [{{2}}, {{0}}, {{1}}]"),
                ([f"<{2 * n} x i{w}>"], f"G_EXTRACT_SUBVECTOR %o0, {n}", v, f".extractSub {w} {{0}} {n} {n}"),
                ([f"<{3 * n} x i{w}>", v], f"G_INSERT_SUBVECTOR %o0, %o1, {n}", f"<{3 * n} x i{w}>", f".insertSub {w} {{0}} {{1}} {n}"),
                ([v, "i32"], "G_EXTRACT_VECTOR_ELT %o0, %o1", s, f".extractElt {w} 32 {{0}} {{1[0]}}"),
                ([v, s, "i32"], "G_INSERT_VECTOR_ELT %o0, %o1, %o2", v, f".insertElt {w} 32 {{0}} {{1[0]}} {{2[0]}}")]
        for k in (0, n - 1, n, (1 << 32) - 1):
            out += [([v], f"G_EXTRACT_VECTOR_ELT %o0, %k{k}", s, f".extractAt {w} {{0}} {k}"),
                    ([v, s], f"G_INSERT_VECTOR_ELT %o0, %o1, %k{k}", v, f".insertAt {w} {{0}} {{1[0]}} {k}")]
        for mask in ([*range(n)], [2 * n - 1, None, 0], [None, None], [0] * (n + 1)):
            text = ", ".join("undef" if x is None else str(x) for x in mask)
            shown = ", ".join("none" if x is None else f"some {x}" for x in mask)
            out.append(([v, v], f"G_SHUFFLE_VECTOR %o0, %o1, shufflemask({text})", f"<{len(mask)} x i{w}>", f".shuffle {w} {{0}} {{1}} [{shown}]"))
    return out


def document(types, code, to):
    lines = [f"%o{k}:_({t}) = COPY $vgpr{40 * k}" for k, t in enumerate(types)]
    lines += [f"%k{k}:_(i32) = G_CONSTANT i32 {int(k)}" for k in re.findall(r"%k(\d+)", code)]
    lines = fx.number([*lines, f"%r:_({to}) = {code}", f"S_ENDPGM 0, implicit %r({to})"])
    # The family `vectors` has lowered the document. A second call does not change it.
    return region_vector.lower(region_graph.graph_of(fx.module({"f": lines}), "f", "old").doc)


def operands_of(types):
    out, at = [], 0
    for t in types:
        n = lanes_of(t)[0] or 1
        out.append([*range(at, at + n)])
        at += n
    return out


class Meaning(unittest.TestCase):
    BASE = 200

    def lean(self, body):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Lanes.lean"
            path.write_text("import GMIR\nopen GMIR\nset_option maxRecDepth 8192\n" + "\n".join(body))
            done = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout[:3000] + done.stderr[:1000])
        return done.stdout

    def test_the_importer_writes_the_proved_instructions(self):
        body = []
        for types, code, to, op in forms():
            doc = document(types, code, to)
            order = [i["id"] for i in doc["instrs"]]
            seen = [o["read"]["def"][:-2] for o in doc["exits"][0]["observes"]]
            # The last definition before the operation is an entry copy or a constant.
            first = max(k for k, i in enumerate(doc["instrs"]) if i["opKey"] == "const" and ":" not in i["id"]
                        or any("loc" in r for r in i["reads"])) + 1
            mine = [i["id"] for i in doc["instrs"][first:] if i["defs"]]
            names = {i + "#0": k for k, i in enumerate(order[:first])} | {i + "#0": self.BASE + k for k, i in enumerate(mine)}
            insts = [i for i in region_program.Program(doc, names).blocks[0][0] if i[1] >= self.BASE]
            self.assertEqual([i[1] for i in insts], [*range(self.BASE, self.BASE + len(mine))], code)
            term = f"(VectorOp{op.format(*operands_of(types))})"
            body += [f"example : VectorOp.lower {self.BASE} {term} = {region_program.lean_list(map(region_program.lean_inst, insts))} := by rfl",
                     f"example : VectorOp.results {self.BASE} {term} = {[names[x + '#0'] for x in seen]} := by rfl",
                     f"example : VectorOp.Formed {term} := by simp [VectorOp.Formed]"]
        self.assertGreater(len(body), 300)
        self.lean(body)

    def test_the_typed_operations_agree_with_langref(self):
        """`VectorOp.eval` and `vector_op` on defined and poison lanes, and on each kind of index."""
        want, body = [], [
            "def given (rows : List (Nat × List (Option Nat))) : Regs := fun w r =>",
            "  match (rows.flatMap fun row => row.2.map fun x => (row.1, x))[r]? with",
            "  | some (v, some x) => if v = w then .val (BitVec.ofNat w x) else .poison",
            "  | _ => .poison",
            "def shown {w : Nat} (xs : Lanes w) : String := \" \".intercalate (xs.map fun x =>",
            "  match x with | .poison => \"p\" | .val y => toString y.toNat)"]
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
                body.append(f"#eval IO.println (shown (VectorOp.eval (given [{', '.join(rows)}]) ({op.format(*operands_of(types))})))")
                want.append(" ".join("p" if x is None else str(x) for x in vector_op(code, to, values)))
        self.assertEqual(self.lean(body).splitlines(), want)

    def test_a_long_or_unknown_vector_has_no_program(self):
        for ty in ("<65 x i8>", "<2 x i257>"):
            doc = document([ty, ty], "G_ADD %o0, %o1", ty)
            with self.assertRaises(region_program.Unsupported, msg=ty):
                region_program.Program(doc)


if __name__ == "__main__":
    unittest.main()
