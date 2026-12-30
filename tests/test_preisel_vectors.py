"""Pre-ISel fixed-vector function proofs, refutations and evidence binding."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import legal_mir
import native_report
import region_fixtures as fx
import region_program
import region_replay
import test_vector_ops
from families import vectors
from region_core import evidence
from region_core.binding import BindingError
from test_choice_production import run_texts
from test_flags import AXIOMS
from test_preisel import preisel
from test_region_realign import run
from test_region_replay import answers, forged
from test_vector import allowed


def body(lines, ty):
    return fx.number([*lines, f"S_ENDPGM 0, implicit %r({ty})"])


def legalization(n):
    """Keep both input vectors independent, including all 32 inputs of the v16 pair."""
    ty = f"<{n} x i32>"
    copies = [f"%x{k} = COPY $vgpr{k}" for k in range(2 * n)]

    def build(name, prefix, indices):
        args = ", ".join(f"%{prefix}{k}(i32)" for k in indices)
        return f"%{name}:_({ty}) = G_BUILD_VECTOR {args}"

    wide = [build("a", "x", range(n)), build("b", "x", range(n, 2 * n)), f"%r:_({ty}) = G_XOR %a, %b"]
    narrow = [f"%y{k} = G_XOR %x{k}, %x{n+k}" for k in range(n)]
    return body(copies + wide, ty), body([*copies, *narrow, build("r", "y", range(n))], ty)


def control(op, amount):
    """Only the second lane differs. Both lanes read the same entry value."""
    return fx.number(["%x = COPY $vgpr0", "%a:_(<2 x i32>) = G_BUILD_VECTOR %x(i32), %x(i32)",
                      "%lo = G_CONSTANT i32 0", f"%hi = G_CONSTANT i32 {amount}",
                      "%m:_(<2 x i32>) = G_BUILD_VECTOR %lo(i32), %hi(i32)",
                      f"%r:_(<2 x i32>) = {op} %a, %m", "$vgpr2_vgpr3 = COPY %r(<2 x i32>)",
                      "S_ENDPGM 0, implicit $vgpr2_vgpr3"])


def masked_shift(width, extension, mask):
    """The two historical vector narrowings, including the original amount types."""
    narrow, wide = f"<2 x i{width}>", f"<2 x i{2 * width}>"
    src = "$vgpr0" if width == 16 else "$vgpr0_vgpr1"
    dst = "$vgpr0_vgpr1" if width == 16 else "$vgpr0_vgpr1_vgpr2_vgpr3"
    common = [f"%x:_({narrow}) = COPY {src}", f"%m:_(i{width}) = G_CONSTANT i{width} {mask}",
              f"%bits:_({narrow}) = G_BUILD_VECTOR %m(i{width}), %m(i{width})",
              f"%y:_({narrow}) = G_AND %x, %bits"]
    end = [f"{dst} = COPY %r({wide})", f"S_ENDPGM 0, implicit {dst}"]

    def amount(w):
        return [f"%k:_(i{w}) = G_CONSTANT i{w} 2", f"%s:_(<2 x i{w}>) = G_BUILD_VECTOR %k(i{w}), %k(i{w})"]

    before = [*common, f"%e:_({wide}) = {extension} %y({narrow})", *amount(32), f"%r:_({wide}) = G_SHL %e, %s", *end]
    after = [*common, *amount(width), f"%n:_({narrow}) = G_SHL %y, %s", f"%r:_({wide}) = G_ZEXT %n({narrow})", *end]
    return fx.number(before), fx.number(after)


def selected_anyext(width, *, poison=False, change=None):
    """Outputs 0 and 2 must see the same high bits from lane 0."""
    ty = f"<2 x i{width}>"
    lines = ["%x = COPY $vgpr0", "%y = COPY $vgpr1", "%c:_(i1) = G_TRUNC %x(i32)"]
    if poison:
        lines += ["%k = G_CONSTANT i32 32", "%bad = G_SHL %y, %k(i32)"]
    second = "%bad" if poison else "%y"
    lines += [f"%a:_(<2 x i32>) = G_BUILD_VECTOR %x(i32), {second}(i32)",
              "%b:_(<2 x i32>) = G_BUILD_VECTOR %y(i32), %x(i32)",
              f"%u:_({ty}) = G_TRUNC %a(<2 x i32>)", f"%v:_({ty}) = G_TRUNC %b(<2 x i32>)",
              f"%s:_({ty}) = G_SELECT %c(i1), %u, %v", f"%w:_(<2 x i8>) = G_ANYEXT %s({ty})",
              "%l:_(i8), %h:_(i8) = G_UNMERGE_VALUES %w(<2 x i8>)"]
    if change:
        lines += ["%mask:_(i8) = G_CONSTANT i8 -128", f"%other:_(i8) = {change} %l, %mask(i8)"]
    last = "%other" if change else "%l"
    return body([*lines, f"%r:_(<3 x i8>) = G_BUILD_VECTOR %l(i8), %h(i8), {last}(i8)"], "<3 x i8>")


def cases():
    rows = {f"legalize_v{n}": (*legalization(n), "PROVED") for n in (2, 3, 4, 8, 16)}
    full, pair = "<4 x i32>", "<2 x i32>"
    base = [f"%x{k} = COPY $vgpr{k}" for k in range(4)]
    two = [*base[:2], f"%a:_({pair}) = G_BUILD_VECTOR %x0(i32), %x1(i32)"]
    first = body([*two, f"%r:_(i32) = G_EXTRACT %a({pair}), 0"], "i32")
    replace = body([*two, base[2], f"%r:_({pair}) = G_INSERT %a, %x2(i32), 0"], pair)
    for name, lane, args, want in (("low", 0, "%x2(i32), %x1(i32)", "PROVED"),
                                   ("high", 1, "%x0(i32), %x2(i32)", "REFUTED")):
        rows["extract_lane_" + name] = first, body([*base[:2], f"%r = COPY %x{lane}(i32)"], "i32"), want
        rows["insert_lane_" + name] = replace, body([*base[:3], f"%r:_({pair}) = G_BUILD_VECTOR {args}"], pair), want
    vector = f"%a:_({full}) = G_BUILD_VECTOR %x0(i32), %x1(i32), %x2(i32), %x3(i32)"
    piece = f"%b:_({pair}) = G_BUILD_VECTOR %x2(i32), %x1(i32)"
    extract = body([*base, vector, f"%r:_({pair}) = G_EXTRACT %a({full}), 32"], pair)
    insert = body([*base, vector, piece, f"%r:_({full}) = G_INSERT %a, %b({pair}), 32"], full)
    ordered, swapped = "%x1(i32), %x2(i32)", "%x2(i32), %x1(i32)"
    for name, low, mid, want in (("ordered", ordered, swapped, "PROVED"), ("swapped", swapped, ordered, "REFUTED")):
        rows["extract_" + name] = extract, body([*base, f"%r:_({pair}) = G_BUILD_VECTOR {low}"], pair), want
        rebuild = f"%r:_({full}) = G_BUILD_VECTOR %x0(i32), {mid}, %x3(i32)"
        rows["insert_" + name] = insert, body([*base, rebuild], full), want
    rows["shift_from_zext"] = (*masked_shift(16, "G_ZEXT", 0x3fff), "PROVED")
    rows["shift_from_anyext"] = (*masked_shift(32, "G_ANYEXT", 0x3fffffff), "PROVED")
    rows["shared_select"] = selected_anyext(5), selected_anyext(7), "PROVED"
    rows["poison_select"] = selected_anyext(5, poison=True), selected_anyext(7, poison=True), "PROVED"
    rows["split_select"] = selected_anyext(5), selected_anyext(7, change="G_XOR"), "REFUTED"
    rows["poison_copy"] = selected_anyext(5), selected_anyext(7, change="G_SHL"), "REFUTED"
    ty = "<16 x i32>"
    prefix = [f"%x{k} = COPY $vgpr{k}" for k in range(16)]
    prefix.append(f"%a:_({ty}) = G_BUILD_VECTOR " + ", ".join(f"%x{k}(i32)" for k in range(16)))
    plain = body([*prefix, f"%r:_({ty}) = COPY %a({ty})"], ty)
    packed = [f"%p:_(i512) = G_BITCAST %a({ty})", f"%r:_({ty}) = G_BITCAST %p(i512)"]
    rows["wide_container"] = body(prefix + packed, ty), plain, "PROVED"
    exchanged = prefix[-1].replace("%x0(i32), %x1(i32)", "%x1(i32), %x0(i32)")
    rows["wide_container_swap"] = body([*prefix[:-1], exchanged, *packed], ty), plain, "REFUTED"
    parts = ", ".join(f"%y{k}:_(i32)" for k in range(16))
    rebuild = ", ".join(f"%y{k}(i32)" for k in range(16))
    for name, order, want in (("wide_merge", range(16), "PROVED"), ("wide_swap", [1, 0, *range(2, 16)], "REFUTED")):
        args = ", ".join(f"%x{k}(i32)" for k in order)
        explicit = [f"%p:_(i512) = G_MERGE_VALUES {args}", f"{parts} = G_UNMERGE_VALUES %p(i512)",
                    f"%r:_({ty}) = G_BUILD_VECTOR {rebuild}"]
        rows[name] = body(prefix[:-1] + explicit, ty), plain, want
    halves = [*prefix[:-1], *(f"%h{k}:_(i16) = G_TRUNC %x{k}(i32)" for k in range(16))]
    args = ", ".join(f"%h{k}(i16)" for k in range(16))
    half_ty = "<16 x i16>"
    merge = [f"%p:_(i256) = G_MERGE_VALUES {args}", f"%r:_({half_ty}) = G_BITCAST %p(i256)"]
    rows["merge_to_build"] = (body(halves + merge, half_ty),
                              body([*halves, f"%r:_({half_ty}) = G_BUILD_VECTOR {args}"], half_ty), "PROVED")
    split = [f"%l:_(<8 x i32>), %h:_(<8 x i32>) = G_UNMERGE_VALUES %a({ty})",
             f"%r:_({ty}) = G_CONCAT_VECTORS %l(<8 x i32>), %h"]
    rows["split_concat"] = body(prefix + split, ty), plain, "PROVED"
    rows["split_swap"] = body(prefix + split, ty), body([*prefix, split[0], split[1].replace("%l(<8 x i32>), %h",
                                                                                           "%h(<8 x i32>), %l")], ty), "REFUTED"

    # One source read supplies both truncated elements. A per-lane existential would accept (0, 1).
    pair = "<2 x i2>"
    together = body(["%u:vgpr_32(i4) = IMPLICIT_DEF", f"%r:_({pair}) = G_BUILD_VECTOR_TRUNC %u(i4), %u(i4)"], pair)
    zero = "%z:_(i2) = G_CONSTANT i2 0"
    rows["shared_trunc"] = together, body([zero, f"%r:_({pair}) = G_BUILD_VECTOR %z(i2), %z(i2)"], pair), "PROVED"
    rows["split_trunc"] = together, body([zero, "%o:_(i2) = G_CONSTANT i2 1",
                                          f"%r:_({pair}) = G_BUILD_VECTOR %z(i2), %o(i2)"], pair), "REFUTED"

    src = "%x:_(<2 x i16>) = COPY $vgpr0"
    end = "$vgpr0 = COPY %r(<2 x i16>)"
    undef = [src, "%p = G_BITCAST %x(<2 x i16>)", "%l:_(i16) = G_TRUNC %p(i32)", "%u:_(i16) = G_IMPLICIT_DEF",
             "%r:_(<2 x i16>) = G_BUILD_VECTOR %l(i16), %u(i16)"]
    rows["free_high"] = fx.number([*undef, end]), fx.number([src, "$vgpr0 = COPY %x(<2 x i16>)"]), "PROVED"
    select = ["%u:_(<2 x i32>) = G_IMPLICIT_DEF", "%x = COPY $vgpr0", "%c:_(i1) = G_TRUNC %x(i32)",
              "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %u(<2 x i32>)", "%r = G_SELECT %c(i1), %a, %b"]
    sink = "$vgpr0 = COPY %r(i32)"
    rows["select_free"] = fx.number([*select, sink]), fx.number(["%r = G_IMPLICIT_DEF", sink]), "PROVED"
    shift = control("G_SHL", 1)
    rows["shift"] = shift, control("G_ADD", 1), "REFUTED"
    rows["amount"] = shift, control("G_SHL", 2), "REFUTED"
    rows["saturation"] = control("G_USHLSAT", 1), shift, "REFUTED"
    rows["mask"] = control("G_AND", 16383), control("G_AND", 32767), "REFUTED"
    rows["poison"] = shift, control("G_SHL", 32), "REFUTED"
    rows["overflow"] = control("G_ADD", 1), control("nuw G_ADD", 1), "REFUTED"
    rows["remove_overflow"] = control("nuw G_ADD", 1), control("G_ADD", 1), "PROVED"
    rows["shift_identity"] = control("G_SHL", 0), control("G_LSHR", 0), "PROVED"
    return rows


@fx.real_library_check
class Frozen(unittest.TestCase):
    def test_legalizer_select_anyext(self):
        """The Legalizer widens each selected i8 to i16 before the final ANYEXT."""
        name = "test_select_v2s8"
        captures = preisel.unpack(preisel.HERE / "captures.json.xz")
        record, = (r for r in captures["records"] if r["stage"] == "legalizer"
                   and r["path"].endswith("/legalize-select.mir"))
        texts = [preisel.split(record[side]["text"])[name] for side in preisel.SIDES]
        with tempfile.TemporaryDirectory() as tmp:
            rows, (answer,) = run_texts(Path(tmp) / "pass", texts)
        self.assertEqual(set(rows), {name})
        row = rows[name]
        self.assertEqual((row["scope"], row["status"]), ("Function", "PROVED"))
        self.assertEqual(row["function"]["axioms"], AXIOMS)
        self.assertEqual((answer["status"], answer["function"]["status"]), ("ACCEPTED", "PROVED"))
        self.assertEqual(answer["contractHash"], row["contractHash"])
        self.assertEqual(answer["direction"], "new_refines_old")
        self.assertEqual(answer["function"]["assumptions"], ["entry:gmir-entry-v2"])
        for side in ("old", "new"):
            self.assertEqual([obs[side]["loc"] for obs in answer["observations"]],
                             ["$vgpr0_vgpr1[0:2xi32]", "$vgpr0_vgpr1[1:2xi32]"])


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        cls.cases = cases()
        texts = [fx.module({n: c[i] for n, c in cls.cases.items()}, legalized=False) for i in (0, 1)]
        cls.rows, reports = run_texts(cls.root / "pair", texts)
        cls.replayed = {r["name"]: r for r in reports}

    def test_machine_verifier(self):
        llc = os.environ.get("GMIR_LLC") or fx.LLC
        self.assertTrue(llc)
        for side in ("before", "after"):
            self.assertIsNone(legal_mir.errors(llc, (self.root / "pair" / (side + ".mir")).read_text()))

    def test_all_claims(self):
        self.assertEqual(self.rows.keys(), self.cases.keys())
        self.assertEqual(self.replayed.keys(), self.cases.keys())
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                row, replay = self.rows[name], self.replayed[name]
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                self.assertEqual((replay["status"], replay["function"]["status"]), ("ACCEPTED", want))

    def test_counterexamples(self):
        """Re-evaluate the actual checked model using the independent LangRef interpreter."""
        for name in ("shift", "amount", "saturation", "mask", "poison", "overflow"):
            with self.subTest(name):
                old, new, _ = self.cases[name]
                inputs = self.rows[name]["function"]["inputs"]
                self.assertIn("$vgpr0", inputs)
                left, right = (test_vector_ops.run(lines, inputs) for lines in (old, new))
                self.assertFalse(allowed(left, right))
                self.assertEqual(left["$vgpr2_vgpr3"][0], right["$vgpr2_vgpr3"][0])

    @native_report.retired(native_report.DOCUMENTS)
    def test_complete_pack(self):
        path, = (self.root / "pair/out/evidence").glob("*-wide_container")
        graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        body, term = region_program.programs(graphs)["old"].blocks[0]
        pack, = [expr for w, _, expr in body if w == 512 and region_program.opcode(expr) == "G_MERGE_VALUES"]
        self.assertEqual(len(pack[3]), 16)
        self.assertEqual(len(term[2]), 16)

    def test_unaligned_field(self):
        for name, op in (("extract_ordered", "G_EXTRACT"), ("insert_ordered", "G_INSERT")):
            text = fx.module({name: self.cases[name][0]}).replace(", 32\n", ", 1\n")
            graph = region_replay.project(text, name, "old")[2]
            field, = (i for i in graph.instrs if i["opKey"].startswith(op + ":1 "))
            self.assertIn("unmodeled-type", field["effects"]["unknowns"])

    def test_unpinned_over_limit(self):
        """No region certificate checks G_ABDU when the local node budget is exhausted."""
        ty = "<2 x i32>"
        prefix = ["%x = COPY $vgpr0", "%y = COPY $vgpr1", f"%a:_({ty}) = G_BUILD_VECTOR %x(i32), %y(i32)",
                  f"%b:_({ty}) = G_BUILD_VECTOR %y(i32), %x(i32)"]
        pair = (body([*prefix, f"%r:_({ty}) = G_ABDU %a, %b"], ty),
                body([*prefix, f"%z:_({ty}) = G_XOR %a, %a", f"%v:_({ty}) = G_XOR %b, %z",
                      f"%r:_({ty}) = G_ABDU %a, %v"], ty))
        with patch.object(evidence, "budget", return_value=evidence.budget(limits={"nodes": 0})):
            row, path, out = run(self.root, "unpinned", pair)
        for side in ("before", "after"):
            self.assertIsNone(legal_mir.errors(os.environ.get("GMIR_LLC") or fx.LLC, (self.root / (side + ".mir")).read_text()))
        self.assertEqual(row["status"], "UNKNOWN")
        answer, = region_replay.strict(out)["manifests"]
        self.assertIn("verifier-limit", answer["gaps"])
        self.assertIsNone(answer["function"])
        graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        contract = json.loads((path / "contract.json").read_bytes())
        capture = json.loads((path / "capture.json").read_bytes())
        doc = vectors.joint.proposal(graphs, contract)
        self.assertIsNotNone(doc)
        with self.assertRaisesRegex(BindingError, "opcode-not-revision-stable: G_ABDU"):
            region_replay.Adapter().function_check(doc, graphs, {}, contract, capture)

    @native_report.retired(native_report.DOCUMENTS)
    def test_resealed_anyext_lane(self):
        original, = (self.root / "pair/out/evidence").glob("*-shared_select")

        def redirect(doc):
            step, = doc["blocks"][0]["steps"]
            self.assertEqual(step["kind"], "jointReturn")
            first, second = step["witnesses"]
            self.assertEqual(second[1:], ["output", 1])
            self.assertIn(first[2], (0, 2))
            first[2] = second[2]

        changed = forged(original, {"wrong_lane": redirect})
        self.assertRegex(answers(changed)[0], "^REJECTED .*jointReturn")

    @native_report.retired(native_report.DOCUMENTS)
    def test_resealed_witness(self):
        original, = (self.root / "pair/out/evidence").glob("*-free_high")

        def redirect(doc):
            step, = doc["blocks"][0]["steps"]
            self.assertEqual(step["kind"], "jointReturn")
            witness, = step["witnesses"]
            self.assertEqual(witness[1:], ["output", 1])
            witness[2] = 0

        changed = forged(original, {"redirect": redirect})
        self.assertRegex(answers(changed)[0], "^REJECTED .*jointReturn")
