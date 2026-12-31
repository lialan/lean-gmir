"""Pre-ISel F. Whole AMDGPU functions: claims with values on edges and in memory, and strict replay."""
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import join_cases
import legal_mir
import mode_cases
from control_cases import branch, graph
from gmir_cli import environment, gmir, replay
from test_flags import AXIOMS

INPUTS = """bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%p:_(p1) = COPY $vgpr2_vgpr3
"""
INVERT = """%true:_(i1) = G_CONSTANT i1 true
%inv:_(i1) = G_XOR %c, %true
"""
END = "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"


def loop(new, fault=None, count="%one"):
    """The latch exchanges two live values. Both old values must survive the transfer."""
    init = "%x" if fault == "init" else "%y"
    latch = "%b" if fault == "latch" else "%a"
    store = "%b" if fault == "exit" else "%a"
    phis = ["%a:_(i32) = G_PHI %x(i32), %bb.0, %b(i32), %bb.2",
            f"%b:_(i32) = G_PHI {init}(i32), %bb.0, {latch}(i32), %bb.2"]
    if new:
        phis.reverse()
    jump = INVERT + branch("%inv", 3, 2) if new else branch("%c", 2, 3)
    return graph(INPUTS + f"""%zero:_(i32) = G_CONSTANT i32 0
%one:_(i32) = G_CONSTANT i32 1
G_BR %bb.1
bb.1:
{phis[0]}
{phis[1]}
%i:_(i32) = G_PHI {count}(i32), %bb.0, %next(i32), %bb.2
%c:_(i1) = G_ICMP intpred(ne), %i(i32), %zero
{jump}bb.2:
%next:_(i32) = G_SUB %i, %one
G_BR %bb.1
bb.3:
G_STORE {store}(i32), %p(p1) :: (store (s32), addrspace 1)
$vgpr0 = COPY %a(i32)
$vgpr1 = COPY %b(i32)
{END}""")


def conditional(new, fault=None):
    """One successor already has PHIs. Its incoming value belongs to the edge from bb.0."""
    jump = branch("%c", 1, 2)
    if new:
        jump = INVERT + branch("%inv", 2, 1)
        if fault == "mask":
            jump = jump.replace("i1 true", "i1 false")
        if fault == "guard":
            jump = branch("%c", 2, 1)
    incoming = "%y" if fault == "phi" else "%x"
    return graph(INPUTS + f"""%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y
{jump}bb.1:
G_BR %bb.2
bb.2:
%z:_(i32) = G_PHI {incoming}(i32), %bb.0, %y(i32), %bb.1
G_STORE %z(i32), %p(p1) :: (store (s32), addrspace 1)
S_ENDPGM 0""")


def mixed(new, wrong=False):
    """Integer control selects a floating-point store. Forward the stored value to the join."""
    jump = INVERT + branch("%inv", 2, 1) if new else branch("%c", 1, 2)
    load = "" if new else "%read:_(f32) = G_LOAD %p(p1) :: (load (f32), addrspace 1)\n"
    return graph(f"""bb.0:
%x:_(f32) = COPY $vgpr0
%n:_(i32) = COPY $vgpr1
%p:_(p1) = COPY $vgpr2_vgpr3
%zero:_(i32) = G_CONSTANT i32 0
%c:_(i1) = G_ICMP intpred(ne), %n(i32), %zero
{jump}bb.1:
%sum:_(f32) = nnan G_FADD %x, %x
G_STORE {"%x" if wrong else "%sum"}(f32), %p(p1) :: (store (f32), addrspace 1)
{load}G_BR %bb.2
bb.2:
%out:_(f32) = G_PHI %x(f32), %bb.0, {"%sum" if new else "%read"}(f32), %bb.1
$vgpr0 = COPY %out(f32)
S_ENDPGM 0, implicit $vgpr0""")


def chain(new, wrong=False):
    """Two mask folds with a shared XOR between them. The first result is also live at return."""
    first = "%b = G_AND %x, #15" if new else "%a = G_AND %x, #255\n%b = G_AND %a, #15"
    second = "%e = G_AND %m, #7" if new else "%d = G_AND %m, #127\n%e = G_AND %d, #7"
    if wrong:
        first = "%b = G_AND %x, #7"
    return graph(f"""bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
{first}
%u = G_ADD %y, %x
%m = G_XOR %b, %y
G_BR %bb.1
bb.1:
{second}
%r = G_XOR %e, %u
$vgpr0 = COPY %r(i32)
$vgpr1 = COPY %b(i32)
{END}""")


def cases():
    base = join_cases.build()
    pairs = {n: base[n] for n in ("join_edge_and_mask", "join_edge_only", "arm_unreachable", "arm_reachable")}
    pairs.update(
        chain=(chain(False), chain(True), "PROVED"),
        live_bit=(chain(False), chain(True, wrong=True), "REFUTED"),
        conditional=(conditional(False), conditional(True), "PROVED"),
        mixed=(mixed(False), mixed(True), "PROVED"),
        wrong_store=(mixed(False), mixed(True, wrong=True), "REFUTED"),
        rotate=(loop(False, count="%x"), loop(True, count="%x"), "PROVED"),
        once=(loop(False), loop(True), "PROVED"))
    for fault in ("guard", "mask", "phi"):
        pairs["wrong_" + fault] = conditional(False), conditional(True, fault), "REFUTED"
    for fault in ("init", "latch", "exit"):
        pairs["wrong_" + fault] = loop(False), loop(True, fault), "REFUTED"
    return pairs


def snapshots(pairs):
    return [mode_cases.moded({n: (p[k], "preservesign" if n in ("mixed", "wrong_store") else None)
                              for n, p in pairs.items()}) for k in (0, 1)]


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.pairs = cases()
        cls.out = cls.root / "out"
        paths = [cls.root / name for name in ("old.mir", "new.mir")]
        for path, text in zip(paths, snapshots(cls.pairs), strict=True):
            if failure := legal_mir.errors(fx.LLC, text):
                raise AssertionError(failure)
            path.write_text(text)
        native_report.completed(gmir("diff", *paths, "--forward", "--output", cls.out, env=environment({})))
        cls.rows = native_report.functions(cls.out)

    def test_strict_claims(self):
        answers = {x["name"]: x for x in native_report.accepted(self.out, replay(self.out))}
        self.assertEqual(answers.keys(), self.pairs.keys())
        self.assertEqual(self.rows.keys(), self.pairs.keys())
        for name, (_, _, want) in self.pairs.items():
            with self.subTest(name=name):
                row, again = self.rows[name], answers[name]
                basis = "function-theorem" if want == "PROVED" else "function-refutation"
                self.assertEqual((row["scope"], row["status"], row["basis"]), ("Function", want, basis), row.get("reason"))
                self.assertEqual(row["direction"], "new_refines_old")
                self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                self.assertEqual((again["status"], again["function"]), ("ACCEPTED", row["function"]))
