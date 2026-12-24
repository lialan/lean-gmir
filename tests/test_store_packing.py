"""Phase 2.10.3 inputs for the vector store family. No product verdict is assumed."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import unittest

import legal_mir
import region_fixtures as fx
import region_graph
import region_memory
from docs.phase28 import workloads

FIXTURES = fx.ROOT / "tests/gmir/fixtures/memory/packing"
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
SOURCE = "llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-store.mir"
LLC_SHA = "2c404c906bbdee1b01d51bd47396cf2019fd771e545d40458796f68a8a1de53f"
REAL = {f"test_store_global_v4s8_align{a}": "PROVED" for a in (1, 2, 4)}
CONTROLS = {
    "shift9": ("REFUTED", dict(second=9)),
    "swap01": ("REFUTED", dict(swap=True)),
    "mask254": ("REFUTED", dict(mask=254)),
    "strict_nsw": ("REFUTED", dict(nsw=True)),
    "freeze_lanes": ("PROVED", dict(nsw=True, early=True)),
    "freeze_word": ("REFUTED", dict(nsw=True, late=True)),
}


def control(after, *, second=8, swap=False, mask=255, nsw=False, early=False, late=False):
    """Build a pair before legalization. Only the target packs or freezes."""
    code = ["%ptr:_(p1) = COPY $vgpr0_vgpr1", *[f"%x{i} = COPY $vgpr{i + 2}" for i in range(4)]]
    lanes = [f"%x{i}" for i in range(4)]
    if nsw:
        code.append("%sum = nsw G_ADD %x1, #1")
        lanes[1] = "%sum"
    if not after:
        operands = ", ".join(x + "(i32)" for x in lanes)
        return fx.number([*code, "%v:_(<4 x i32>) = G_BUILD_VECTOR " + operands,
                          "%b:_(<4 x i8>) = G_TRUNC %v(<4 x i32>)",
                          "G_STORE %b(<4 x i8>), %ptr(p1) :: (store (<4 x i8>), align 1, addrspace 1)"])
    if swap:
        lanes[0], lanes[1] = lanes[1], lanes[0]
    if early:
        code.extend(f"%f{i} = G_FREEZE {x}" for i, x in enumerate(lanes))
        lanes = [f"%f{i}" for i in range(4)]
    code.append(f"%p0 = G_AND {lanes[0]}, #{mask}")
    for i, shift in enumerate((second, 16, 24), 1):
        code.extend([f"%b{i} = G_AND {lanes[i]}, #255", f"%s{i} = G_SHL %b{i}, #{shift}",
                     f"%p{i} = G_OR %p{i - 1}, %s{i}"])
    if late:
        code.append("%word = G_FREEZE %p3")
    value = "%word" if late else "%p3"
    return fx.number([*code, f"G_STORE {value}(i32), %ptr(p1) :: (store (i32), align 1, addrspace 1)"])


def controls(after):
    return fx.module({name: control(after, **opts) for name, (_, opts) in CONTROLS.items()})


def capture(llc, llvm, run_pass):
    """Follow workloads.inputs with a stable input filename and the same document split."""
    source = subprocess.check_output(["git", "-C", llvm, "show", f"{PIN}:{SOURCE}"])
    data = subprocess.check_output([llc, *workloads.TARGET, "-global-isel-abort=0",
                                    f"-run-pass={run_pass}", "-x", "mir", "-", "-o", "-"], input=source)
    header, docs = workloads.functions(data.decode())
    return header + "".join(docs[k] for k in REAL)


class Stores(unittest.TestCase):
    def test_controls(self):
        for side in ("before", "after"):
            self.assertEqual((FIXTURES / f"controls.{side}.mir").read_text(), controls(side == "after"))

    @unittest.skipUnless(os.environ.get("LLVM_SRC") and fx.LLC, "requires LLVM_SRC and LLC")
    def test_real_captures(self):
        with open(fx.LLC, "rb") as f:
            self.assertEqual(hashlib.file_digest(f, "sha256").hexdigest(), LLC_SHA)
        for side, run_pass in (("before", "none"), ("after", "legalizer")):
            expected = capture(fx.LLC, os.environ["LLVM_SRC"], run_pass)
            self.assertEqual((FIXTURES / f"real.{side}.mir").read_bytes(), expected.encode())

    @unittest.skipUnless(fx.LLC, "requires LLC")
    def test_machine_verifier(self):
        for group, names in (("real", REAL), ("controls", CONTROLS)):
            for side in ("before", "after"):
                with self.subTest(group=group, side=side):
                    text = (FIXTURES / f"{group}.{side}.mir").read_text()
                    self.assertEqual(set(workloads.functions(text)[1]), set(names))
                    self.assertIsNone(legal_mir.errors(fx.LLC, text))

    def test_imported_stores(self):
        """Check the production readers, including the implicit alignment of a four-byte MMO."""
        for group, names in (("real", REAL), ("controls", CONTROLS)):
            for side, role in (("before", "old"), ("after", "new")):
                text = (FIXTURES / f"{group}.{side}.mir").read_text()
                self.assertEqual(set(region_graph.read_functions(text)), set(names))
                for name in names:
                    with self.subTest(name=name, side=side):
                        ins = region_graph.graph_of(text, name, role).doc["instrs"]
                        stores = [i for i in ins if i["opKey"].startswith("G_STORE ")]
                        self.assertEqual(stores, [ins[-1]])
                        effect = region_memory.access(stores[0], {}, ())
                        align = int(name[-1]) if group == "real" else 1
                        self.assertEqual((effect["place"], effect["size"], effect["align"]), (("space", 1), 4, align))
                        self.assertEqual(effect["address"]["type"], "i64")
                        self.assertEqual(len(effect.get("lanes", ())), 4 if role == "old" else 0)
                        opts = CONTROLS[name][1] if group == "controls" else {}
                        constants = [1] if opts.get("nsw") else []
                        self.assertEqual([i["flags"] for i in ins if i["opKey"] == "G_ADD"], [["nsw"]] * len(constants))
                        if role == "new":
                            if "mask" in opts:
                                constants.append(opts["mask"])
                            constants.extend([255, opts.get("second", 8), 16, 24])
                        self.assertEqual([i["reads"][0] for i in ins if i["opKey"] == "const"],
                                         [dict(imm=f"{n:08x}", type="i32") for n in constants])

    def test_expected_results(self):
        rows = json.loads((fx.ROOT / "docs/phase210/ledger.json").read_text())["rows"]
        self.assertEqual(len(rows), len({r["id"] for r in rows}))
        pairs = [(name, row["expected"]) for row in rows for name in row.get("packingCases", [])]
        self.assertCountEqual(pairs, [*REAL.items(), *((name, want) for name, (want, _) in CONTROLS.items())])
