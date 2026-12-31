"""Strict replay rejects each changed file of the evidence.

`gmir replay --strict` makes each file again from the captured MIR and compares the bytes, and the kernel checks each claim again.
test_region_capture.py has the logs and the snapshots of `gmir offline`.
"""
from pathlib import Path
import shutil
import tempfile
import unittest

import native_report
import region_fixtures as fx
from slots import each
from test_region_report import compared, replay
from test_regions import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


def pairs():
    old = """%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %x
        %d = G_AND %y, #255\n%e = G_AND %d, #15\n%s = G_XOR %e, %y"""
    new = "%b = G_AND %x, #15\n%r = G_XOR %b, %x\n%e = G_AND %y, #14\n%s = G_XOR %e, %y"
    field = "%n = G_SUB %y, %y\n%k = G_UBFX %y, %x, %n\n%r = "
    return dict(two=fx.pairs()["two_consumers_wrong"], mixed=[fx.block(x, "%r %s") for x in (old, new)], proved=fx.pairs()["two_sequential"],
                unsupported=[fx.block(field + x, "%r %k") for x in ("G_ADD %x, %x", "G_SHL %x, #1")])


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.out, cls.rows, cls.again = compared(cls.root, pairs())

    def test_accepts_each_row_of_a_mixed_run(self):
        """A function without a verdict stays in the answer."""
        self.assertEqual({n: r["status"] for n, r in self.rows.items()},
                         dict(two="REFUTED", mixed="REFUTED", proved="PROVED", unsupported="UNSUPPORTED"))
        self.assertEqual({n: (x["status"], x["claim"]["status"]) for n, x in self.again.items()},
                         {n: ("ACCEPTED", r["status"]) for n, r in self.rows.items()})

    def test_accepts_an_offline_capture(self):
        out = self.root / "offline"
        source = fx.offline(self.root / "in", dict(base=fx.saved("chain-n10")), head="1" * 40)
        native_report.completed(gmir("offline", source, "--output", out))
        shutil.rmtree(source)
        found, = native_report.accepted(out, replay(out))
        self.assertEqual((found["name"], found["claim"]["status"]), ("long_chain", "PROVED"))

    def rejects(self, changes):
        """name -> (file, change, code and reason). Each change has its own copy of the evidence."""
        def one(name):
            file, change, _ = changes[name]
            copy = native_report.forged(self.out, self.root / name, file, change)
            return native_report.rejected(gmir("replay", "--evidence", copy, "--strict"))
        for name, found in zip(changes, each(one, changes)):
            with self.subTest(name):
                self.assertEqual(found, changes[name][2])

    def test_a_changed_file_is_rejected(self):
        proved = self.rows["proved"]
        binding = f"binding-{proved['index']}.json"

        def dropped(report):
            del report["runs"][0]["functions"]["unsupported"]
        self.rejects(dict(
            row=("report.json", dropped, ("REPLAY_FAILED", "mismatched report.json")),
            region=(binding, lambda d: d.update(regions=[]), ("REPLAY_FAILED", "mismatched " + binding)),
            direction=(binding, lambda d: d.update(direction="old_refines_new"), ("REPLAY_FAILED", "mismatched " + binding)),
            claim=(proved["claim"], lambda text: "theorem programVerified : True := trivial\n", ("LEAN_REPLAY_REJECTED", "claim rejected")),
            request=("request.json", lambda d: d.update(forward=False), ("LEAN_REPLAY_REJECTED", "missing reverse"))))

    def test_borrowed_certificate(self):
        """One claim about a region can not serve a region with another statement."""
        good, bad = sorted(self.rows["mixed"]["regions"], key=lambda r: r["status"])
        self.assertEqual((good["status"], bad["status"]), ("REGION_PROVED", "REGION_REFUTED"))
        self.assertNotEqual(good["statementKey"], bad["statementKey"])
        text = (self.out / good["claim"]).read_text()

        def borrow(report):
            for region in report["runs"][0]["functions"]["mixed"]["regions"]:
                region.update({k: good[k] for k in ("claim", "digest", "status")})
        self.rejects(dict(
            text=(bad["claim"], lambda _: text, ("LEAN_REPLAY_REJECTED", "claim rejected")),
            name=("report.json", borrow, ("REPLAY_FAILED", "mismatched report.json"))))

    def test_an_extra_or_missing_file_is_rejected(self):
        # The replay reads a claim before it compares the list of the files.
        for name, code in (("extra", "REPLAY_FAILED"), ("missing", "LEAN_REPLAY_REJECTED")):
            with self.subTest(name):
                copy = self.root / name
                shutil.copytree(self.out, copy)
                if name == "extra":
                    (copy / "claim-99.lean").write_text("theorem verified : True := trivial\n")
                else:
                    (copy / self.rows["proved"]["claim"]).unlink()
                self.assertEqual(native_report.rejected(gmir("replay", "--evidence", copy, "--strict"))[0], code)


if __name__ == "__main__":
    unittest.main()
