"""The memory part of a claim (Phase 2.8, 28G06), in `gmir diff` and in strict replay.

The report names the model, the scope, the interference assumption and the address spaces of a claim about memory. A pair with
an effect that has no model gets no verdict, and the report names the reason.
"""
from pathlib import Path
import tempfile
import unittest

import legal_pairs
import native_report
import region_fixtures as fx
from slots import each
from test_region_report import replay
from test_regions import gmir

MODEL = dict(model="sequential", scope="one-execution-context", interference="no-other-agent", spaces=[1])
LOAD = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = {}(load ({}), align 4, addrspace 1)", "%2:_(i32) = G_CONSTANT i32 {}",
        "%3:_(i32) = G_{} %1, %2", "$vgpr16 = COPY %3(i32)"]
STORE = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2", "%2:_(i32) = G_CONSTANT i32 0", "%3:_(i32) = G_ADD %1, %2",
         "G_STORE %3(i32), %0(p1) :: ({}store (s32), addrspace 1)", "$vgpr16 = COPY %1(i32)"]


def load(op, constant, *, what="G_LOAD %0(p1) :: ", ty="s32"):
    text = list(LOAD)
    text[1] = text[1].format(what, ty)
    text[2] = text[2].format(constant)
    text[3] = text[3].format(op)
    return text


def store(flags="", keep=True):
    text = [x.format(flags) for x in STORE]
    return text if keep else text[:4] + text[5:]


def order(op, *rest):
    """An atomic access or a fence beside a change that is correct without it."""
    text = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2", *rest, "%2:_(i32) = G_CONSTANT i32 0",
            f"%3:_(i32) = G_{op} %1, %2", "$vgpr16 = COPY %3(i32)"]
    return text


ATOMIC = "%4:_(i32) = G_ATOMICRMW_ADD %0(p1), %1 :: ({}load store {} (s32), addrspace 1)"
POINTER = ["%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i64) = G_CONSTANT i64 {}", "%2:_(p1) = G_PTR_ADD %0, %1(i64)", "$vgpr0_vgpr1 = COPY %2(p1)"]
# Name to (old, new).
PAIRS = {
    "after_a_load": (load("ADD", 0), load("SUB", 0)),
    "zero_extension": (load("AND", 255, what="G_ZEXTLOAD %0(p1) :: ", ty="s8"), load("OR", 0, what="G_ZEXTLOAD %0(p1) :: ", ty="s8")),
    "volatile_load": (load("ADD", 0, what="G_LOAD %0(p1) :: ").copy(), load("SUB", 0)),
    "store_removed": (store(), store(keep=False)),
    "store_added": (store(keep=False), store()),
    "volatile_store_removed": (store("volatile "), store(keep=False)),
    "atomic": tuple(order(op, ATOMIC.format("", "monotonic")) for op in ("ADD", "SUB")),
    "atomic_scope": tuple(order(op, ATOMIC.format("", 'syncscope("agent") seq_cst')) for op in ("ADD", "SUB")),
    "volatile_atomic": tuple(order(op, ATOMIC.format("volatile ", "seq_cst")) for op in ("ADD", "SUB")),
    "atomic_removed": (order("ADD", ATOMIC.format("", "monotonic")), order("ADD")),
    "atomic_load": tuple(load(op, 0, what="G_LOAD %0(p1) :: ", ty="s32").copy() for op in ("ADD", "SUB")),
    "fence": tuple(order(op, "G_FENCE 5, 3") for op in ("ADD", "SUB")),
    "fence_removed": (order("ADD", "G_FENCE 7, 1"), order("ADD")),
    "pointer_only": ([x.format(4) for x in POINTER], [x.format(4) for x in POINTER[:2]] + ["%3:_(i64) = G_CONSTANT i64 0",
                     "%4:_(p1) = G_PTR_ADD %0, %3(i64)", "%2:_(p1) = G_PTR_ADD %4, %1(i64)", POINTER[3]]),
    "add_zero": (fx.block("%a = G_ADD %x, #0\n%r = G_XOR %a, %y", "%r"), fx.block("%r = G_XOR %x, %y", "%r")),
    "add_one": (fx.block("%a = G_ADD %x, #1\n%r = G_XOR %a, %y", "%r"), fx.block("%r = G_XOR %x, %y", "%r")),
}
PAIRS["volatile_load"] = tuple([x.replace("(load", "(volatile load") for x in side] for side in PAIRS["volatile_load"])
PAIRS["atomic_load"] = tuple([x.replace("(load (s32)", "(load acquire (s32)") for x in side] for side in PAIRS["atomic_load"])
PURE = {"add_zero": "PROVED", "add_one": "REFUTED", "pointer_only": "PROVED"}
# Each effect of these pairs has a model. The two sides have one volatile load, one atomic access or one fence, in one order.
MODELED = {"after_a_load": "PROVED", "zero_extension": "PROVED", "store_removed": "REFUTED", "store_added": "REFUTED",
           "volatile_load": "PROVED", "atomic": "PROVED", "atomic_scope": "PROVED", "atomic_load": "PROVED", "fence": "PROVED"}
# The other pairs have no verdict: a volatile atomic access, or one side has the effect and the other side does not.


def diff(root, name, sides):
    paths = [root / f"{name}.{k}.mir" for k in ("before", "after")]
    for path, text in zip(paths, sides, strict=True):
        path.write_text(text)
    run = gmir("diff", *paths, "--forward", "--output", root / name)
    native_report.completed(run)
    return native_report.functions(root / name)


class Contract(unittest.TestCase):
    """The production entry."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.rows = diff(cls.root, "all", [legal_pairs.text({n: p[k] for n, p in PAIRS.items()}) for k in (0, 1)])

    def test_a_row_names_the_model_of_the_memory(self):
        for name in MODELED:
            with self.subTest(name):
                if name == "fence":     # A fence has no access.
                    self.assertNotIn("memory", self.rows[name])
                elif name == "volatile_load":
                    self.assertEqual(self.rows[name].get("memory"), dict(model="volatile-read", spaces=[1]))
                else:
                    self.assertEqual(self.rows[name].get("memory"), MODEL)
        for name in PURE:
            self.assertNotIn("memory", self.rows[name], name)

    def test_an_atomic_claim_is_about_one_thread(self):
        for name in ("atomic", "atomic_scope", "atomic_load"):
            with self.subTest(name):
                atomics = self.rows[name]["atomics"]
                self.assertEqual((len(atomics["accesses"]), atomics["model"]), (1, "one thread: load, operation, store"))

    def test_only_a_pair_with_a_model_of_each_effect_gets_a_function_verdict(self):
        """A store that only one side has is an effect too: nothing removes it, and nothing takes it as a pure operation."""
        self.assertEqual(self.rows.keys(), PAIRS.keys())
        for name, row in self.rows.items():
            with self.subTest(name):
                if want := (PURE | MODELED).get(name):
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"))
                else:
                    self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN"))
                    self.assertTrue(row["reason"])
                    self.assertIsNone(row["function"])


@fx.real_library_check
class Replay(unittest.TestCase):
    """Strict replay makes each claim again from the stored MIR."""

    def test_the_original_directories(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            names = "after_a_load", "volatile_load", "add_zero", "add_one"

            def one(name):
                rows = diff(root, name, [legal_pairs.text({name: x}) for x in PAIRS[name]])
                return rows[name]["status"], native_report.accepted(root / name, replay(root / name))
            for name, (status, (answer,)) in zip(names, each(one, names)):
                with self.subTest(name):
                    self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", status))


if __name__ == "__main__":
    unittest.main()
