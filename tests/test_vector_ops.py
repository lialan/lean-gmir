"""Lane-wise operations, reductions and bit conversions: acceptance cases 27C10 to 27C16.

`Meaning` compares the typed operations of GMIR/VectorLanes.lean and GMIR/VectorCast.lean with the stated results of
tests/data/lane-results.txt. `Import` checks forms without a claim. `Production` runs
the pairs of vector_ops_cases.py through `gmir diff` and strict replay.
"""
import re
import unittest

import native_report
import region_fixtures as fx
import test_flags
import test_vector
import vector_ops_cases
from test_vector import agree, entry_types, function_of, lean, machine_errors

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}



# (type of the operand, types of the results). One result is G_BITCAST, and several are G_UNMERGE_VALUES.
CASTS = ((("<4 x i8>", "i32"), ("i32", "<4 x i8>"), ("<2 x i16>", "i32"), ("<4 x i8>", "<2 x i16>"), ("<2 x i16>", "<4 x i8>"),
          ("<3 x i32>", "i96"), ("i96", "<3 x i32>"), ("<3 x i32>", "<2 x i48>"), ("<2 x i48>", "<3 x i32>"), ("<4 x i1>", "i4"),
          ("i4", "<4 x i1>"), ("<16 x i8>", "<2 x i64>"), ("<2 x i64>", "<16 x i8>"), ("<16 x i8>", "i128"), ("<12 x i8>", "<3 x i32>"),
          ("<6 x i16>", "<4 x i24>"), ("<9 x i8>", "i72"), ("<32 x i1>", "i32"), ("<2 x i32>", "i64"), ("<8 x i32>", "<4 x i64>")),
         (("<4 x i32>", ["i32"] * 4), ("<4 x i32>", ["<2 x i32>"] * 2), ("<4 x i32>", ["i64"] * 2), ("<2 x i32>", ["i16"] * 4),
          ("<3 x i32>", ["i48"] * 2), ("<6 x i16>", ["<3 x i16>"] * 2), ("<2 x i64>", ["i32"] * 4), ("<4 x i8>", ["i16"] * 2)))


def cast_code(source, to):
    """The function of one conversion. It returns each result."""
    names = [f"%r{k}" for k in range(len(to))]
    op = "G_BITCAST" if len(to) == 1 else "G_UNMERGE_VALUES"
    left = ", ".join(f"{x}:_({t})" for x, t in zip(names, to))
    seen = ", ".join(f"implicit {x}({t})" for x, t in zip(names, to))
    return fx.number([f"%o:_({source}) = COPY $vgpr0", f"{left} = {op} %o({source})", f"S_ENDPGM 0, {seen}"])


def cast_forms():
    return [(s, [t] if type(t) is str else t) for part in CASTS for s, t in part]


class Meaning(unittest.TestCase):
    def test_the_theorems(self):
        """The theorems use the standard axioms only, and the files have no unproved part."""
        names = []
        for file in ("VectorLanes", "VectorCast", "Endian", "VectorPairs", "VectorComposition"):
            source = (fx.ROOT / f"GMIR/{file}.lean").read_text()
            self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", source))
            space = []
            for m in re.finditer(r"^(namespace|section|end|theorem)\b ?([\w.]*)", source, re.M):
                if m[1] in ("namespace", "section"):
                    space.append(m[2] if m[1] == "namespace" else "")
                elif m[1] == "end":
                    space.pop()
                else:
                    names.append(".".join([*filter(None, space), m[2]]))
        for name in ("LaneOp.lower_sound", "LaneOp.lower_traps", "LaneOp.eval_local", "LanePair.lower_sound", "LanePair.lower_traps",
                     "Reduction.lower_sound", "Lanes.reduce_perm", "Lanes.reduce_poison", "Lanes.reduce_neutral", "Cast.lower_sound", "Cast.lower_sound_endian", "Lanes.regroupEndian_lane",
                     "Lanes.round_trip_endian", "Lanes.round_trip", "Lanes.round_trip_poison"):
            self.assertIn("GMIR." + name, names)
        text = lean("\n".join(f"#print axioms {n}" for n in names))
        for name in names:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_the_typed_operations_give_the_stated_results(self):
        """`Lanes.regroup`, `Lanes.regroupEndian` and `Lanes.reduce` on defined and poison lanes."""
        self.assertEqual(agree("lane-results"), 172)


class Import(unittest.TestCase):
    V = "<4 x i32>"

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_machine_verifier(self):
        """The MachineVerifier of `LLC` accepts each pair and conversion of this stage, and it rejects each illegal form.

        `LLC` can be a later build than the model pin. The gate prints its revision.
        """
        pairs = {**vector_ops_cases.build(), **vector_ops_cases.unmodeled(), **vector_ops_cases.unstable()}
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in pairs.items()})
            self.assertEqual((code, found), (0, []), text)

        def alone(lines):
            """Without the copies from registers, whose sizes are not those of the types."""
            return [re.sub(r"= COPY \$vgpr\d+$", "= G_IMPLICIT_DEF", s) for s in lines]
        code, found, text = machine_errors({f"cast{k}": alone(cast_code(*form)) for k, form in enumerate(cast_forms())})
        self.assertEqual((code, found), (0, []), text)
        for name, lines in self.illegal().items():
            with self.subTest(name):
                self.assertTrue(machine_errors({"f": alone(lines)})[1])

    def illegal(self):
        v, three = self.V, "<3 x i32>"
        rows = (
            ([v, three], "G_ADD %o0, %o1", v), ([v, v], "G_ADD %o0, %o1", "<4 x i16>"), ([v, "i32"], "G_ADD %o0, %o1", v),
            ([v, v], "G_ICMP intpred(eq), %o0, %o1", "i1"), ([v, v], "G_ICMP intpred(eq), %o0, %o1", "<3 x i1>"),
            (["i32", "i32"], "G_ICMP intpred(eq), %o0, %o1", "<2 x i1>"),
            (["<3 x i1>", v, v], "G_SELECT %o0, %o1, %o2", v), (["<4 x i1>", "i32", "i32"], "G_SELECT %o0, %o1, %o2", "i32"),
            ([v], "G_ZEXT %o0", "<4 x i16>"), ([v], "G_TRUNC %o0", "<2 x i16>"), ([v], "G_TRUNC %o0", "i16"),
            ([v], "G_ANYEXT %o0", "<4 x i16>"), ([v, "i32"], "G_SHL %o0, %o1", v), ([v], "G_SEXT_INREG %o0, 32", v),
            ([v, "i32", "i32"], "G_UBFX %o0, %o1, %o2", v), ([v, "i32"], "G_SBFX %o0, %o1, %o1", "i32"),
            ([v, v], "G_MERGE_VALUES %o0, %o1", "i256"),
            ([v], "G_VECREDUCE_ADD %o0", v), ([v], "G_BITCAST %o0", v), ([v], "G_BITCAST %o0", "i64"),
            ([v], "G_BITCAST %o0", "<4 x i16>"))
        casts = ((v, ["i32"] * 3), (v, ["<2 x i64>", "i64"]), (v, ["<4 x i16>"] * 2), ("i128", ["<2 x i32>"] * 2))
        return {**{f"{code} {types} {to}": function_of(types, code, to) for types, code, to in rows},
                **{f"{source} {to}": cast_code(source, to) for source, to in casts}}


@fx.real_library_check
class Production(test_vector.Production):
    CASES = vector_ops_cases
    SHARDS = 8

    def test_the_counterexamples(self):
        """27C11: the wrong lane is lane 2, next to the poison lane 0."""
        case = "c11_wrong_defined_lane"
        given = self.given(case, entry_types(*self.cases[case][:2]))
        self.assertIsNotNone(given["$vgpr12"])
        self.assertNotEqual(given["$vgpr12"], given["$vgpr13"])
        # 27C13: lane 2 has no value because of its amount, and the wrong lane is lane 3.
        for name in ("shl", "lshr", "ashr"):
            with self.subTest(name):
                case = f"c13_{name}_one_bad_all_lanes_wrong"
                lanes = self.rows[case]["witness"][1]
                self.assertIsNone(lanes[2][0])
                self.assertEqual([k for k, (x, y) in enumerate(lanes) if x not in (None, y)], [3])

    def test_pairs_without_a_claim(self):
        found = self.unclaimed(vector_ops_cases.unmodeled())
        self.assertEqual(set(found), set(vector_ops_cases.unmodeled()))

    def test_big_endian_cast_claims(self):
        """27C16: LLVM has only the little-endian layout for this triple, so a file with another one has no verdict."""
        names = ("c16_little_endian", "c16_big_endian", "c10_add")
        for which in ("before", "after"):
            text = self.MODULE({n: self.cases[n][which == "after"] for n in names})
            self.assertEqual(text.count('datalayout = "e-'), 1)
            (self.root / f"big-{which}.mir").write_text(text.replace('datalayout = "e-', 'datalayout = "E-'))
        done = test_flags.gmir("diff", self.root / "big-before.mir", self.root / "big-after.mir", "--forward",
                               "--output", self.root / "big", env=test_flags.environment({}))
        native_report.completed(done)
        rows = native_report.functions(self.root / "big")
        self.assertEqual({n: (r["status"], r["reason"]) for n, r in rows.items()},
                         dict.fromkeys(names, ("UNSUPPORTED", fx.BIG_ENDIAN)))

    def test_an_opcode_with_the_meaning_of_the_pin_has_a_proof(self):
        """The rule of the scalar operation is also the rule of the lanes."""
        cases = vector_ops_cases.unstable()
        _, rows = self.diff("pinned", cases)
        self.assertEqual({n: r["status"] for n, r in rows.items()}, {n: c[2] for n, c in cases.items()})
        self.assertEqual(len(rows), len(vector_ops_cases.UNSTABLE))

    # These need compositions of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None

if __name__ == "__main__":
    unittest.main()
