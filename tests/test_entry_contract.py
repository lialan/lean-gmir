"""Phase 2.10.2. The function boundary is common to the two snapshots and to replay."""
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import choice_cases
import float_memory_cases
import legal_mir
import vector_store_cases
from gmir_cli import gmir, replay
from test_regions import RETURN


def examples():
    # Only the target reads the physical register. The old poison witness for x & 0 is illegal.
    address = ["%0:_(p3) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 0"]
    store = "G_STORE %{}, %0 :: (store (s32), addrspace 3)"
    inputs = ["%2:_(i32) = COPY $vgpr1", "%3:_(i32) = G_AND %2, %1"]
    vector = vector_store_cases.build()
    choices = choice_cases.production(choice_cases.build())
    return dict(
        noundef_input=([*address, store.format(1), "SI_RETURN"], [*address, *inputs, store.format(3), "SI_RETURN"], None),
        overflow=(*([*fx.block(f"%r = {flag}G_ADD %x, %y", "%r"), RETURN] for flag in ("", "nsw ")), "REFUTED"),
        shared=([*fx.block("%r = G_ADD %x, %x", "%r", entry=1), RETURN],
                [*fx.block("%r = G_SHL %x, #1", "%r", entry=1), RETURN], "PROVED"),
        # The list of test_choice_production in native_gaps.json has the same pair.
        independent=(*(legal_mir.wide(lines) for lines in choices["c15_split"][:2]),
                     native_report.Limit("REFUTED", "UNSUPPORTED", "expected a frozen input lane")),
        vector_store=vector["swapped"], merge=vector["merged"],
        fp_store=(*([*lines, RETURN] for lines in float_memory_cases.CHOICES["joint_zero_memory"][:2]), "REFUTED"))


def snapshots():
    return [fx.module({name: pair[k] for name, pair in examples().items()}).replace(
        "void @noundef_input()", "void @noundef_input(ptr addrspace(3) %p, i32 noundef %x)") for k in (0, 1)]


class Entry(unittest.TestCase):
    def test_undeclared_read(self):
        # LLVM permits incomplete live-ins with tracking off. An explicit
        # entry list still cannot supply the missing physical declaration.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = [root / name for name in ("old.mir", "new.mir")]
            for path, op in zip(paths, ("G_ADD", "G_SUB"), strict=True):
                lines = ["liveins: $vgpr0", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                         f"%2:_(i32) = {op} %0, %1", "$vgpr0 = COPY %2(i32)", RETURN]
                text = fx.module({"f": lines}, inputs=False).replace("body:", "tracksRegLiveness: false\nbody:")
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = root / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            row = native_report.functions(out)["f"]
            self.assertEqual((row["status"], row["reason"]), ("UNSUPPORTED", "unbound GPU register"))

    @fx.real_library_check
    def test_function_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = [root / name for name in ("old.mir", "new.mir")]
            for path, text in zip(paths, snapshots(), strict=True):
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = root / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            rows = native_report.functions(out)
            again = {x["name"]: x for x in native_report.accepted(out, replay(out))}
            for name, (_, _, want) in examples().items():
                with self.subTest(name=name):
                    row = rows[name]
                    if want is None:
                        self.assertNotIn(row["status"], native_report.DECIDED, row)
                        continue
                    if isinstance(want, native_report.Limit):
                        native_report.at_limit(self, row, want, again[name])
                        continue
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row.get("reason"))
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                    self.assertEqual(again[name]["function"], row["function"])
                    if want == "REFUTED":
                        # The counterexample gives a value to each entry register, because the contract permits no poison there.
                        self.assertEqual(row["entryPolicy"], "gmir-entry-v2")
                        self.assertIn("GMIR.EntryContract.Holds", row["function"]["theorem"])
                        self.assertEqual(len(row["function"]["inputs"]), len(native_report.binding(out, row)["entry"]))

            def poison(report):
                report["runs"][0]["functions"]["overflow"]["witness"][0][0] = None

            def other(report):
                report["runs"][0]["functions"]["overflow"]["entryPolicy"] = "gmir-entry-v1"
            for k, change in enumerate((poison, other)):
                with self.subTest(change.__name__):
                    copy = native_report.forged(out, root / f"copy-{k}", "report.json", change)
                    native_report.rejected(gmir("replay", "--strict", "--evidence", copy))
