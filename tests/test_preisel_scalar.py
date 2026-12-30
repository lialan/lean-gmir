"""Pre-ISel scalar folds in the function checker and strict replay."""
from pathlib import Path
import tarfile
import tempfile
import types
import unittest

import legal_mir
import legal_pairs
import native_report
import region_fixtures as fx
import region_replay
import test_flags
from flag_cases import PROVED, REFUTED, shift_folds as cases
from region_core.canon import RegionError
from test_choice_production import run_texts
from test_preisel import preisel
from test_region_replay import edit, reseal


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = types.SimpleNamespace(build=cases)
    SHARDS = 2

    @native_report.retired(native_report.DOCUMENTS)
    def test_saturation_signedness_is_bound(self):
        def exchange(graph):
            shift, = [x for x in graph["instrs"] if x["opKey"] == "G_SSHLSAT"]
            shift["opKey"] = "G_USHLSAT"

        path, = self.root.glob("*/out/evidence/*-signed_endpoint")
        edit(path, "graph.new.json", exchange)
        reseal(path)
        with self.assertRaises((RegionError, region_replay.proof.Rejected)):
            region_replay.strict(path)


@fx.real_library_check
class History(unittest.TestCase):
    def compare(self, family, names, expected, mutation=None):
        # Keep the original module header, terminator, physical outputs and choice sites.
        with tarfile.open(preisel.HISTORY) as archive:
            texts = []
            for side in preisel.SIDES:
                data = archive.extractfile(f"{family}/{side}.mir").read().decode()
                header, docs = preisel.functions(data)
                body = "".join(docs[name] for name in names)
                if mutation and side == "after":
                    self.assertEqual(body.count(mutation[0]), 1)
                    body = body.replace(*mutation)
                texts.append(header + body)
                if fx.LLC:
                    self.assertIsNone(legal_mir.errors(fx.LLC, texts[-1]), side)
        with tempfile.TemporaryDirectory() as tmp:
            rows, manifests = run_texts(Path(tmp) / "pair", texts)
        replays = {m["name"]: m for m in manifests}
        self.assertCountEqual(names, rows)
        self.assertCountEqual(names, replays)
        for name in names:
            with self.subTest(name):
                r, m = rows[name], replays[name]
                self.assertEqual((r["status"], r["scope"], r["function"]["status"]), (expected, "Function", expected))
                self.assertEqual((m["status"], m["claim"]["status"], m["function"]["status"]),
                                 ("ACCEPTED", expected, expected))

    def test_pure_chains(self):
        # sshlsat_2 also calls the convergent readfirstlane intrinsic. It stays in the benchmark.
        self.compare("combine-shift-imm-chain-shlsat",
                     ("sshlsat_1", "sshlsat_i32", "sshlsat_i64", "ushlsat_1", "ushlsat_2",
                      "ushlsat_i32", "ushlsat_i64"), PROVED)

    def test_narrow_shifts(self):
        self.compare("combine-shl-from-extend-narrow.prelegal",
                     ("narrow_shl_s32_by_2_from_zext_s16", "narrow_shl_s64_by_2_from_zext_s16",
                      "narrow_shl_s16_by_2_from_zext_s8", "do_not_shl_s32_zero_by_16_from_zext_s16"), PROVED)

    def test_mask_before_saturation(self):
        self.compare("combine-shift-of-shifted-logic-shlsat", ("ushlsat_and_2",), REFUTED)

    def test_high_word(self):
        family = "combine-binop-s64-with-s32-mask"
        names = ("test_or_mask_hi_with_merge_unmerge",)
        self.compare(family, names, PROVED)
        self.compare(family, names, REFUTED, ("G_CONSTANT i32 -1", "G_CONSTANT i32 -2"))
