"""Pre-ISel verification E. Original MIR, function claims and strict replay."""
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import legal_mir
import region_graph
import region_memory
import region_pointer
import region_replay
import test_choice_production
import test_memory
from flag_cases import PROVED, REFUTED
from region_core.canon import RegionError
from test_preisel import preisel
from test_region_replay import edit


def cases():
    pairs = {}
    base = "%p:_(p1) = COPY $vgpr0_vgpr1"
    value = "%x:_(i32) = COPY $vgpr2"

    def body(code, result):
        lines = code.splitlines()
        if result:
            reg = "$vgpr4_vgpr5" if result == "i64" else "$vgpr4"
            lines.extend([f"{reg} = COPY %r({result})", f"S_ENDPGM 0, implicit {reg}"])
        return fx.number(lines)

    def pair(name, old, new, want, result="i32"):
        pairs[name] = body(old, result), body(new, result), want

    # The low half goes first, including when the source of the bits is a vector.
    scalar = base + "\n%r:_(i64) = G_LOAD %p(p1) :: (load (s64), addrspace 1)"
    vector = base + "\n%v:_(<2 x i32>) = G_LOAD %p(p1) :: (load (<2 x s32>), addrspace 1)\n%r:_(i64) = G_BITCAST %v(<2 x i32>)"
    pair("load_bitcast", scalar, vector, PROVED, "i64")
    pair("load_bitcast_back", vector, scalar, PROVED, "i64")
    word = base + "\n%r:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)"
    next_half = "%k:_(i64) = G_CONSTANT i64 2\n%q:_(p1) = G_PTR_ADD %p, %k(i64)"
    halves = (base + "\n" + next_half + "\n%lo:_(i16) = G_LOAD %p(p1) :: (load (s16), align 4, addrspace 1)\n"
              "%hi:_(i16) = G_LOAD %q(p1) :: (load (s16), addrspace 1)\n%r:_(i32) = G_MERGE_VALUES %lo(i16), %hi(i16)")
    pair("split", word, halves, PROVED)
    pair("merge", halves, word, PROVED)
    pair("swapped", word, halves.replace("%lo(i16), %hi(i16)", "%hi(i16), %lo(i16)"), REFUTED)
    pair("displaced", word, halves.replace("i64 2", "i64 4"), REFUTED)
    # Pointer info affects alignment only. Adding the offset again would change the loaded word.
    offset = word.replace("(s32)", "(s32) from unknown-address + 2, align 2, basealign 16")
    pair("base_alignment", offset, word.replace("(s32)", "(s32), align 2"), PROVED)
    pair("raised_alignment", offset, word, REFUTED)

    # The fourth byte is outside both the read and the write.
    load = base + "\n%r:_(i32) = G_ZEXTLOAD %p(p1) :: (load (s24), align 1, addrspace 1)"
    direct = base + "\n%a:_(i24) = G_LOAD %p(p1) :: (load (s24), align 1, addrspace 1)\n%r:_(i32) = G_ZEXT %a(i24)"
    pair("zero_extend", load, direct, PROVED)
    pair("sign_extend", load.replace("ZEXT", "SEXT"), direct.replace("ZEXT", "SEXT"), PROVED)
    pair("wrong_extension", load, direct.replace("ZEXT", "SEXT"), REFUTED)
    pair("overread", load, load.replace("G_ZEXTLOAD", "G_LOAD").replace("s24", "s32"), REFUTED)
    inputs = base + "\n" + value + "\n"
    store = inputs + "G_STORE %x(i32), %p(p1) :: (store (s24), align 1, addrspace 1)"
    parts = (inputs + next_half + "\n%lo:_(i16), %hi:_(i16) = G_UNMERGE_VALUES %x(i32)\n"
             "G_STORE %lo(i16), %p(p1) :: (store (s16), align 1, addrspace 1)\n"
             "G_STORE %hi(i16), %q(p1) :: (store (s8), addrspace 1)")
    pair("split_store", store, parts, PROVED, None)
    pair("extract_store", store, parts.replace("%lo:_(i16), %hi:_(i16) = G_UNMERGE_VALUES %x(i32)",
                                              "%lo:_(i16) = G_TRUNC %x(i32)\n%hi:_(i16) = G_EXTRACT %x(i32), 16"), PROVED, None)
    pair("lost_byte", store, store.replace("s24", "s16"), REFUTED, None)
    path = ("bb.0:\nsuccessors: %bb.1\n" + inputs + "%a:_(i24) = G_TRUNC %x(i32)\n"
            "G_STORE %a(i24), %p(p1) :: (store (s24), align 1, addrspace 1)\nG_BR %bb.1\nbb.1:\n")
    pair("forward_edge", path + load.splitlines()[-1], path + "%r:_(i32) = G_ZEXT %a(i24)", PROVED)
    return pairs


def pointer_stores():
    """The destination is global even when the stored addresses are private."""
    def stores(ty, extra=(), align=2):
        inputs = ["%0:_(p1) = COPY $vgpr0_vgpr1", f"%1:_({ty}) = COPY $vgpr2_vgpr3_vgpr4_vgpr5"]
        old = [*inputs, f"G_STORE %1({ty}), %0(p1) :: (store ({ty}), align 2, addrspace 1)"]
        reg = "%7" if extra else "%2"
        new = [*inputs, f"%2:_(<4 x i32>) = G_BITCAST %1({ty})", *extra,
               f"G_STORE {reg}(<4 x i32>), %0(p1) :: (store (<4 x i32>), align {align}, addrspace 1)"]
        return old, new

    swap = ["%3:_(i32), %4:_(i32), %5:_(i32), %6:_(i32) = G_UNMERGE_VALUES %2(<4 x i32>)",
            "%7:_(<4 x i32>) = G_BUILD_VECTOR %4(i32), %3(i32), %5(i32), %6(i32)"]
    return {
        "private_bits": (*stores("<4 x p5>"), PROVED),
        "split_addresses": (*stores("<2 x p1>"), PROVED),
        "swapped_words": (*stores("<2 x p1>", swap), REFUTED),
        "stronger_alignment": (*stores("<4 x p5>", align=4), REFUTED),
    }


def address_parts():
    # Pinned legalize-insert.mir, test_insert_p0_s32_offset0.
    start = ["%0:_(p0) = COPY $vgpr0_vgpr1"]
    split = "%1:_(i32), %2:_(i32) = G_UNMERGE_VALUES %0(p0)"
    end = ["$vgpr4 = COPY %3(i32)", "S_ENDPGM 0, implicit $vgpr4"]
    extract = [*start, "%3:_(i32) = G_EXTRACT %0(p0), 0", *end]
    insert = [*start, "%3:_(i32) = COPY $vgpr2"]
    result = ["$vgpr0_vgpr1 = COPY %4(p0)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]
    replace = [*insert, "%4:_(p0) = G_INSERT %0, %3(i32), 0", *result]
    return {
        "address_low": (extract, [*start, split, "%3:_(i32) = COPY %1(i32)", *end], PROVED),
        "address_high": (extract, [*start, split, "%3:_(i32) = COPY %2(i32)", *end], REFUTED),
        "address_update": (replace, [*insert, split, "%4:_(p0) = G_MERGE_VALUES %3(i32), %2(i32)", *result], PROVED),
        "address_swapped": (replace, [*insert, split, "%4:_(p0) = G_MERGE_VALUES %2(i32), %3(i32)", *result], REFUTED),
    }


def masks():
    def mask(space, width, source, conversion=None):
        reg, ty = ("$vgpr0_vgpr1", "i64") if space == 1 else ("$vgpr0", "i32")
        lines = [f"%p:_(p{space}) = COPY {reg}", *source.splitlines()]
        if conversion:
            lines += [f"%a:_({ty}) = G_PTRTOINT %p(p{space})", f"%b:_({ty}) = {conversion} %m(i{width})", f"%r:_({ty}) = G_AND %a, %b"]
        else:
            lines += [f"%r:_(p{space}) = G_PTRMASK %p, %m(i{width})"]
        return fx.number([*lines, f"{reg} = COPY %r({ty if conversion else 'p' + str(space)})", f"S_ENDPGM 0, implicit {reg}"])

    small = "%m:_(i32) = COPY $vgpr2"
    large = "%m:_(i64) = COPY $vgpr2_vgpr3"
    # One use in XOR chooses once for both operands. The resized mask must be zero.
    shared = mask(3, 2, "%u:vgpr_32(i2) = IMPLICIT_DEF\n%m:_(i2) = G_XOR %u, %u")
    return {
        "mask_extend": (mask(1, 32, small), mask(1, 32, small, "G_ZEXT"), PROVED),
        "mask_signed": (mask(1, 32, small), mask(1, 32, small, "G_SEXT"), REFUTED),
        "mask_truncate": (mask(5, 64, large), mask(5, 64, large, "G_TRUNC"), PROVED),
        "shared_mask": (mask(3, 32, "%m:_(i32) = G_CONSTANT i32 0"), shared, PROVED),
        "shared_mask_wrong": (mask(3, 32, "%m:_(i32) = G_CONSTANT i32 1"), shared, REFUTED),
    }


@fx.real_library_check
class Production(unittest.TestCase):
    def test_aligned_load_extent(self):
        # Strong alignment alone cannot supply the high byte of a zero extension.
        pairs = {}
        for name in ("zero_extend", "overread"):
            old, new, _ = cases()[name]
            pairs[name] = [[s.replace("align 1", "align 4") for s in side] for side in (old, new)]
        with tempfile.TemporaryDirectory() as tmp:
            rows, answers = test_choice_production.run_pairs(Path(tmp) / "aligned", pairs)
            self.assertEqual({k: (r["scope"], r["status"]) for k, r in rows.items()},
                             {"zero_extend": ("Function", PROVED), "overread": ("Function", REFUTED)})
            self.assertEqual([a["status"] for a in answers], ["ACCEPTED", "ACCEPTED"])

    def test_widened_load(self):
        captures = preisel.unpack(preisel.HERE / "captures.json.xz")
        for space in ("constant", "global"):
            name = f"test_load_{space}_v3s64_align32"
            capture, = (r for r in captures["records"] if r["stage"] == "legalizer" and
                        r["path"].endswith(f"legalize-load-{space}.mir"))
            texts = [preisel.split(capture[side]["text"])[name] for side in preisel.SIDES]
            with self.subTest(space), tempfile.TemporaryDirectory() as tmp:
                rows, (answer,) = test_choice_production.run_texts(Path(tmp) / "widen", texts)
                self.assertEqual(rows[name]["status"], "UNKNOWN")
                self.assertIn("widened vector load 24 to 32 bytes", rows[name]["reason"])
                self.assertIn("read permission for bytes [24, 32)", rows[name]["reason"])
                self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", "UNKNOWN"))

    def test_frozen_legalizer_load(self):
        """The pinned pass changes an i128 load to four i32 lanes and a bitcast."""
        name = "test_load_global_s128_align16"
        captures = preisel.unpack(preisel.HERE / "captures.json.xz")
        record, = (r for r in captures["records"] if r["stage"] == "legalizer" and r["path"].endswith("legalize-load-global.mir"))
        texts = [preisel.split(record[side]["text"])[name] for side in preisel.SIDES]
        for text in texts:
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
        with tempfile.TemporaryDirectory() as tmp:
            rows, (answer,) = test_choice_production.run_texts(Path(tmp) / "pass", texts)
        self.assertEqual(set(rows), {name})
        self.assertEqual((rows[name]["scope"], rows[name]["status"]), ("Function", PROVED))
        self.assertEqual((answer["status"], answer["function"]["status"]), ("ACCEPTED", PROVED))
        self.assertIn("memory-interference:no-other-agent", answer["function"]["assumptions"])

    def test_frozen_pointer_store(self):
        """The Legalizer stores two local or flat addresses as two or four words."""
        names = [f"test_store_global_v2p{space}_align{align}" for space in (0, 3) for align in (1, 2, 4, 8, 16)]
        captures = preisel.unpack(preisel.HERE / "captures.json.xz")
        record, = (r for r in captures["records"] if r["stage"] == "legalizer" and
                   r["path"].endswith("legalize-store-global.mir"))
        texts = []
        for side in preisel.SIDES:
            header, docs = preisel.functions(record[side]["text"])
            text = header + "".join(docs[name] for name in names)
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
            texts.append(text)
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = test_choice_production.run_texts(Path(tmp) / "store", texts)
        self.assertCountEqual(rows, names)
        self.assertCountEqual((Path(x["evidence"]).name.split("-", 1)[1] for x in replay), names)
        for answer in replay:
            name = Path(answer["evidence"]).name.split("-", 1)[1]
            with self.subTest(name):
                self.assertEqual((rows[name]["scope"], rows[name]["status"]), ("Function", PROVED))
                self.assertEqual((answer["status"], answer["function"]["status"]), ("ACCEPTED", PROVED))
                self.assertEqual(answer["direction"], "new_refines_old")
                self.assertEqual(answer["contractHash"], rows[name]["contractHash"])
                self.assertCountEqual(answer["function"]["assumptions"], [
                    "memory-interference:no-other-agent", "memory-bytes:defined-or-poison", "entry:gmir-entry-v2"])
                memory = answer["function"]["memory"]
                self.assertEqual((memory["spaces"], memory["observed"], memory["premises"]), ([1], region_memory.OBSERVED, []))

    def test_functions(self):
        memory = cases() | pointer_stores()
        pairs = memory | masks() | address_parts()
        texts = [fx.module({name: pair[side] for name, pair in pairs.items()}) for side in (0, 1)]
        self.assertTrue(fx.LLC)
        for text in texts:
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "functions"
            rows, replay = test_choice_production.run_texts(root, texts)
            answers = {Path(x["evidence"]).name.split("-", 1)[1]: x for x in replay}
            self.assertCountEqual(answers, pairs)
            self.assertEqual(len(replay), len(pairs))
            self.assertCountEqual(rows, pairs)
            for name, (_, _, want) in pairs.items():
                with self.subTest(name):
                    row, answer = rows[name], answers[name]
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                    self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", want))
                    for record in (row, answer):
                        self.assertEqual(record["direction"], "new_refines_old")
                        self.assertEqual(record["function"]["status"], want)
                        if name in memory:
                            self.assertIn("memory-interference:no-other-agent", record["function"]["assumptions"])

            def wrong_output(doc):
                step = next(s for b in doc["blocks"] for s in b["steps"] if s["rule"] == "weave" and s["outs"])
                step["outs"][0][1] += 1

            def hide_lanes(doc):
                # Keep every access and permission but change the first matching byte origin.
                steps = doc["blocks"][0]["steps"]
                before = next(a for a, b in zip(steps, steps[1:]) if b["rule"] == "weave" and b["outs"])
                memory = doc["memories"][before["memory"]]
                self.assertEqual(len(memory["done"]), 3)
                held = memory["held"]
                self.assertEqual([h["w"] for h in held], [32, 32, 64])
                held.insert(0, held.pop())

            for name, change in (("load_bitcast", wrong_output), ("load_bitcast_back", hide_lanes)):
                path, = (root / "out/evidence").glob("*-" + name)
                edit(path, "memory.json", change)
                test_memory.Forged.seal(path)
                with self.assertRaisesRegex((RegionError, region_replay.proof.Rejected), "Lean rejected"):
                    region_replay.strict(path)

            def swap_lanes(doc):
                reads = next(i for i in doc["instrs"] if region_memory.is_access(i))["reads"]
                reads[0], reads[1] = reads[1], reads[0]

            path, = (root / "out/evidence").glob("*-private_bits")
            edit(path, "graph.old.json", swap_lanes)
            test_memory.Forged.seal(path)
            with self.assertRaisesRegex((RegionError, region_replay.proof.Rejected), "graph"):
                region_replay.strict(path)

    def test_pointer_store_boundaries(self):
        lines = pointer_stores()["private_bits"][0]
        text = fx.module({"store_bits": lines})
        for bad, reason in (
                (text.replace(fx.LAYOUT, fx.LAYOUT + "-ni:5"), "unmodeled-memory-operand"),
                (text.replace("p5:32:32", "p5:64:64"), "unmodeled-memory-operand"),
                (text.replace("store (<4 x p5>", "store (<4 x p3>"), "unmodeled-memory-operand"),
                (text.replace("(store ", "(volatile store "), "volatile-effect"),
                (text.replace("(store ", "(store release "), "atomic-effect"),
                (text.replace("(store ", "(non-temporal store "), "unmodeled-memory-attribute")):
            with self.subTest(reason=reason):
                graph = region_graph.graph_of(bad, "store_bits", "old")
                with self.assertRaisesRegex(region_memory.Unsupported, reason):
                    region_memory.effects(graph.doc)

    def test_inbounds_split(self):
        captures = preisel.unpack(preisel.HERE / "captures.json.xz")
        pairs = {}
        groups = {
            "load-constant": ["test_load_constant_s24_align1", "test_load_constant_s24_align2"],
            "load-private": ["test_load_private_v2s96_align16", "test_load_private_v4s64_align32"],
            "load-local": ["test_load_local_s24_align2", "test_load_local_v16s32_align32"],
            "load-flat": ["test_load_flat_v3s64_align1"],
            "load-global": [f"test_{kind}_align{align}" for kind in ("load_global_s24", "ext_load_global_s32_from_s24")
                            for align in (1, 2)] + ["test_load_global_v5s16_align2", "test_load_global_v7s16_align8"],
            "sextload-global": ["test_sextload_global_i32_i24"],
            "zextload-global": ["test_zextload_global_i32_i24"],
            "store-global": [f"test_store_global_s{width}_align{align}"
                             for width, aligns in [(24, (1, 2, 4)), (48, (1, 2)), (160, (1, 2, 4, 8, 16))]
                             for align in aligns] + [
                                 "test_store_global_s256_align1", "test_store_global_v8s32_align8",
                                 "test_store_global_v5s32_align2", "test_store_global_v5p3_align4",
                                 "test_store_global_v2s128_align32"],
        }
        for kind, names in groups.items():
            record, = (r for r in captures["records"] if r["stage"] == "legalizer" and
                       r["path"].endswith(f"legalize-{kind}.mir"))
            sides = [preisel.split(record[side]["text"]) for side in preisel.SIDES]
            for name in names:
                pairs[name] = [side[name] for side in sides]
        for name, texts in pairs.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                rows, (answer,) = test_choice_production.run_texts(Path(tmp) / "split", texts)
                self.assertEqual((rows[name]["scope"], rows[name]["status"]), ("Function", PROVED))
                self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", PROVED))
        # The second private subload exactly reaches the end of the old vector.
        # Moving it one byte farther leaves no source access covering it.
        name = "test_load_private_v2s96_align16"
        old, new = pairs[name]
        outside = new.replace("G_CONSTANT i32 12", "G_CONSTANT i32 13")
        self.assertNotEqual(outside, new)
        with tempfile.TemporaryDirectory() as tmp:
            rows, (answer,) = test_choice_production.run_texts(Path(tmp) / "outside", [old, outside])
            self.assertEqual(rows[name]["status"], "UNSUPPORTED")
            self.assertIn("no containing source access", rows[name]["reason"])
            self.assertEqual(answer["status"], "ACCEPTED")

        for kind in ("load", "store"):
            name = f"test_{kind}_global_s24_align1"
            old, new = pairs[name]
            wrong = new.replace("G_CONSTANT i32 16", "G_CONSTANT i32 15")
            self.assertNotEqual(wrong, new)
            with self.subTest(kind), tempfile.TemporaryDirectory() as tmp:
                rows, (answer,) = test_choice_production.run_texts(Path(tmp) / "wrong", [old, wrong])
                self.assertEqual((rows[name]["scope"], rows[name]["status"]), ("Function", REFUTED))
                self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", REFUTED))

    def test_subaccess_bounds(self):
        old, new, _ = cases()["split"]
        def graph(body, side):
            return region_graph.graph_of(fx.module({"split": body}), "split", side).doc

        left = graph(old, "old")
        split = [line.replace("G_PTR_ADD", "nuw inbounds G_PTR_ADD") for line in new]
        right = graph(split, "new")
        program = region_memory.MemoryProgram(left, dict(region_memory.memory_contract([left, right], ()), layout="little-endian"), whole=True)
        _, bounds = region_memory.subaccesses(program, right)
        self.assertEqual(len(bounds), 1)
        for before, after in (("i64 2", "i64 3"), ("i64 2", "i64 -1"), ("$vgpr0_vgpr1", "$vgpr6_vgpr7"),
                              ("addrspace 1", "addrspace 4"), ("(load ", "(volatile load "),
                              ("(load ", "(load monotonic ")):
            with self.subTest(after), self.assertRaises(region_memory.Unsupported):
                region_memory.subaccesses(program, graph([line.replace(before, after) for line in split], "new"))

    def test_access_shape(self):
        pairs = cases()
        for name, size, align in (("base_alignment", 4, 2), ("split_store", 3, 1), ("zero_extend", 3, 1)):
            text = fx.module({name: pairs[name][0]})
            effect, = region_memory.effects(region_graph.graph_of(text, name, "old").doc).values()
            self.assertEqual((effect["size"], effect["align"]), (size, align))

    def test_nonintegral_address_fields(self):
        for name, (before, after, _) in address_parts().items():
            for body in (before, after):
                text = fx.module({name: body}).replace(fx.LAYOUT, fx.LAYOUT + "-ni:1").replace("(p0)", "(p1)")
                doc = region_graph.graph_of(text, name, "old").doc
                self.assertTrue(any((i["effects"] or {}).get("unknowns") for i in doc["instrs"]
                                    if i["opKey"].startswith(("G_INSERT", "G_EXTRACT", "G_UNMERGE_VALUES"))))

    def test_descriptor_mask_has_no_integer_lowering(self):
        self.assertEqual(region_pointer.meaning("G_PTRMASK", [], ["p8"], ["p8", "i48"], region_pointer.SPACES),
                         "unmodeled-address-space")
