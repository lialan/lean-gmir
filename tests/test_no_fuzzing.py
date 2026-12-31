"""Negative controls for the source and interpreter checks."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import no_fuzzing as gate
else:
    import no_fuzzing as gate


class NoFuzzing(unittest.TestCase):
    def test_stale_command_reports_missing_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / "tests" / "no_fuzzing.py"
            script.parent.mkdir()
            script.write_bytes(Path(gate.__file__).read_bytes())
            result = subprocess.run([sys.executable, "-B", "-S", script, "--stale"],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("integration/worker.py:0: stale exception", result.stderr)
            self.assertIn("<missing source>", result.stderr)

    def test_lean_roots(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Commands.lean"
            prefix = "theorem ok : True := trivial\n"
            loop = "do for x in [0,1,2,255] do discard <| rule.eval x"
            for source in [
                prefix + "#guard table.all (fun x => rule.eval x == x)",
                prefix + "#reduce table.map rule.eval",
                prefix + "#guard_expr table.map rule.eval =ₛ results",
                prefix + "set_option pp.all true in #eval [0#8,1#8,255#8].map rule.eval",
                prefix + "run_meta " + loop, prefix + "run_cmd " + loop,
                prefix + "run_elab " + loop, prefix + "initialize " + loop,
                prefix + "builtin_initialize " + loop,
                prefix + "elab_rules : command\n  | `(trial) => " + loop,
                'elab "trial" : command => ' + loop,
                "#check_failure rule.eval 2\n" + prefix,
                "#guard [0,1,2].length == 3\n" + prefix,
                "def helper (x : Nat) := rule.eval x\n#eval helper 2",
                "def main := helper\ndef helper := rule.eval 1",
                "def io : IO Unit := IO.println (rule.eval 2)",
                "instance : C T where rows := [0,1,255]\ndef main := IO.println (C.rows T)",
            ]:
                with self.subTest(source=source):
                    path.write_text(source + "\n")
                    self.assertIn("Lean evaluator or literal domain", str(gate.inspect_source(path)))
            for arms in [" | 0 => rule.eval 0 | _ => rule.eval 255",
                         "\n  | 0 => rule.eval 0\n  | n => let y := n; y",
                         " | 0 => rule.eval 0 | n => let y := n; y"]:
                with self.subTest(arms=arms):
                    path.write_text("def f : Nat → Nat" + arms + "\n#eval f 0\n")
                    self.assertIn("Lean evaluator or literal domain in f ", str(gate.inspect_source(path)))

            table = Path(tmp) / "Data.lean"
            helper = ("def holdsOn (r : Rule) : List (BitVec 8) → Bool\n"
                      "  | [] => true\n  | x :: xs => r.eval x == x && holdsOn r xs\n")
            main = "def main : IO Unit := IO.println (holdsOn rule all8)\n"
            for rows in ["(List.range 256).map (BitVec.ofNat 8)", "[0, 1, BitVec.allOnes w, BitVec.intMin w]"]:
                with self.subTest(domain=rows):
                    path.write_text(helper + "def all8 := " + rows + "\n" + main)
                    errors = gate.inspect_source(path)
                    self.assertIn(f"{path}:3: Lean evaluator or literal domain in holdsOn ", str(errors))
                    self.assertIn(f"{path}:4: Lean evaluator or literal domain in all8 ", str(errors))
            table.write_text("def pairs := [(0, 1), (255, 128)]\n")
            path.write_text("import Data\ndef check : Nat × Nat → Bool\n  | (x,y) => rule.eval x == y\n"
                            "def main : IO Unit := IO.println (pairs.all check)\n")
            errors = gate.inspect_sources([path, table])
            self.assertIn(f"{path}:3: Lean evaluator or literal domain in check ", str(errors))
            self.assertIn(f"{table}:1: Lean evaluator or literal domain in pairs ", str(errors))
            path.write_text("set_option pp.all true in\n  def f : Nat → Nat | n => rule.eval n\n#eval f 0\n")
            self.assertIn("Lean evaluator or literal domain in f ", str(gate.inspect_source(path)))
            path.write_text("def eval : Nat → Nat | n => n\n#eval eval 0\n")
            self.assertNotIn("Lean evaluator or literal domain in eval ", str(gate.inspect_source(path)))
            table.write_text("def applyRow (x : Nat) := rule.eval x\ndef relay (x : Nat) := applyRow x\n")
            path.write_text("import Data\n#eval relay 2\n")
            self.assertIn(f"{table}:1:", str(gate.inspect_sources([path, table])))
            table.write_text("namespace Data\ndef table := [0,1,255]\nend Data\n")
            path.write_text("import Data\ndef main : IO Unit := IO.println Data.table\n")
            run = subprocess.run([sys.executable, gate.__file__, path, table], capture_output=True, text=True)
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn(f"{table}:2: Lean evaluator or literal domain", run.stderr)

    def test_transports(self):
        rows = "[[0], [1], [127], [128], [254], [255]]"
        for expected, source in [
            ("CLI eval", "class C:\n def cli(self,*a): subprocess.run([gmir,*a])\n"
             " def test(self):\n  for v in range(8): self.cli('eval', p, '--inputs', v)"),
            ("CLI eval", "from subprocess import run as launch\ndef invoke(*args): launch(args)\n"
             "def relay(*args): invoke(*args)\nfor v in range(8): relay('eval', p, v)"),
            ("test_worker.check_jobs", "from test_worker import check_jobs\n"
             f"check_jobs([operation('G_CTLZ', [8], [4], {rows})])"),
            ("test_worker.evaluations", f"from test_worker import evaluations as send\nsend(d, {rows})"),
            ("test_worker.exchange", f"import test_worker as w\nw.exchange([('eval', {rows})])"),
            ("test_worker.call", f"import test_worker as w\nw.call('eval', {rows})"),
            ("test_worker.evaluate", f"import test_worker as w\nfor v in {rows}: w.evaluate(d, v)"),
            ("explicit_semantics.behaviors", "from explicit_semantics import behaviors as observe\n"
             "for v in range(8): observe(p, {'x': v})"),
            ("explicit_semantics.paths", "import explicit_semantics as s\nfor v in range(8): s.paths(p, {'x': v})"),
            ("worker.call", f"worker.call('evalBatch', {rows})"),
        ]:
            with self.subTest(source=source):
                errors = []
                gate.python_source(source, lambda _, msg: errors.append(msg), None)
                self.assertIn(expected if expected == "CLI eval" else "unbound evaluator " + expected, str(errors))

        with tempfile.TemporaryDirectory() as tmp:
            launcher = Path(tmp) / "driver.py"
            caller = Path(tmp) / "commands.py"
            launcher.write_text("import subprocess as sp\ndef launch(*args): sp.run(args)\n")
            caller.write_text("from driver import launch as go\nfor v in range(4): go('gmir', 'eval', v)\n")
            self.assertIn("CLI eval", str(gate.inspect_sources([caller, launcher])))

            launcher.write_text("import subprocess\nclass Driver:\n def invoke(self,*args): subprocess.run(args)\n")
            caller.write_text("def test(client):\n for v in range(4): client.invoke('gmir', 'eval', v)\n")
            self.assertIn("CLI eval", str(gate.inspect_sources([caller, launcher])))

            caller.write_text("def test(client):\n cmd = 'eval'\n for v in range(4): client.invoke(cmd, v)\n")
            self.assertIn("CLI eval", str(gate.inspect_sources([caller, launcher])))

            launcher = Path(tmp) / "worker.py"
            launcher.write_text("import subprocess\ndef run_tree(args): subprocess.Popen(args)\n")
            caller.write_text("import worker\nfor v in range(4): worker.run_tree(['gmir', 'eval', v])\n")
            self.assertIn("CLI eval", str(gate.inspect_sources([caller, launcher])))

    def test_cpp_sources(self):
        """The audit reads the C++ driver and the Lean text of its string literals."""
        searches = {
            "trial values": '''OS << "def samples : List (List Nat) := [";''',
            "candidate search": '''OS << R"(def found := (rows.find? separates).getD [])";''',
            "bit pattern enumeration": "Rows.push_back(APInt::getOneBitSet(W, I));",
            "fixed floating point operand": '''OS << "(32," << R << ",0x7f800001)";''',
            "nested loops over literal values": "for (unsigned X : {0, 1})\n    for (unsigned Y : {0, 1, 2})\n      check(X, Y);",
            "emitted entry values": '''OS << "def regs : List (Nat × Nat × Nat) := [";''',
            "generator": "std::mt19937 Engine(Seed);",
        }
        with tempfile.TemporaryDirectory() as tmp, patch.object(gate, "ROOT", Path(tmp).resolve()):
            path = gate.ROOT / "mir-infra/gmir/Search.cpp"
            path.parent.mkdir(parents=True)
            for reason, body in searches.items():
                with self.subTest(reason=reason):
                    path.write_text("static void emitSearch(raw_ostream &OS) {\n  " + body + "\n}\n")
                    self.assertIn(path, list(gate.sources()))
                    error, = gate.inspect_source(path)
                    self.assertIn(reason + " in emitSearch", error)
                    comment = "".join("// " + line + "\n" for line in body.splitlines())
                    path.write_text(comment + "static void emitSearch(raw_ostream &OS) {}\n")
                    self.assertEqual(gate.inspect_source(path), [])
            # The names in these forms do not say that they are trial values.
            neutral = {
                "loop over literal values": [
                    "constexpr unsigned Values[] = {1, 0, 2, 255};\n  for (unsigned V : Values)\n    Rows.push_back(V);",
                    'StringRef Digits[] = {"00", "01", "ff"};\n  for (unsigned I = 0; I < 3; ++I)\n    Rows.push_back(Digits[I]);',
                    "for (uint64_t V : {0u, 1u, ~0u})\n    Rows.push_back(V);"],
                "nested loops over literal values": [
                    "for (unsigned X : {0u, 1u, ~0u}) {\n    for (bool Y : {false, true})\n      check(X, Y);\n  }"],
                "candidate search": [
                    'OS << "def found := ([1, 0, 2, 255].filter (fun x => differs x)).head?";',
                    'OS << "(rows.filter fun x => " << Name\n     << " x)[0]?";'],
                "small domain enumeration": [
                    "for (unsigned I = 0; I < (1u << Bits); ++I)\n    Rows.push_back(APInt(Bits, I));",
                    "uint64_t End = uint64_t(1) << Bits;\n  for (uint64_t I = 0; I != End; ++I)\n    Rows.push_back(APInt(Bits, I));",
                    'OS << "(List.range (2 ^ 8)).all check";'],
                "bit pattern enumeration": [
                    "for (unsigned I = 0; I < Bits; ++I)\n    Rows.push_back(uint64_t(1) << I);",
                    "for (unsigned I : llvm::seq(0u, Bits))\n    Row.setBit(I);"],
                "fixed floating point operand": [
                    "Rows.push_back(0x7f800002);", 'OS << "(32," << R << ",0x7f800002)";', 'Rows.push_back("7c02");',
                    "Rows.push_back(APFloat::getSNaN(APFloat::IEEEsingle()));"],
            }
            for reason, bodies in neutral.items():
                for body in bodies:
                    with self.subTest(body=body):
                        path.write_text("static void emitQuery(raw_ostream &OS) {\n  " + body + "\n}\n")
                        self.assertIn(reason + " in emitQuery", str(gate.inspect_source(path)))
            for body in ["for (unsigned I = 0; I < Shape.Count; ++I)\n    use(I);", "for (bool Old : {false, true})\n    use(Old);",
                         'for (StringRef Format : {"f16", "f32", "f64"})\n    use(Format);',
                         "Mask = 0x7fffffff & 0xffff0000 & 0x7f80 & 0x7c00 & 0x7f800000;",
                         "if (N < (uint64_t(1) << Bits))\n    use(N);", "return APFloat::getSNaN(Sem, Negative, &Payload);"]:
                with self.subTest(clean=body):
                    path.write_text("static void emitQuery(raw_ostream &OS) {\n  " + body + "\n}\n")
                    self.assertEqual(gate.inspect_source(path), [])
        # Each exception for the driver names the section that permits the site.
        section = "Permitted sites in the C++ driver"
        self.assertIn("### " + section, (gate.ROOT / "docs/zero-fuzzing.md").read_text())
        for key, reason in gate.EXCEPTIONS.items():
            if key[0].endswith(gate.CPP_SUFFIXES):
                self.assertTrue(reason.startswith(f"docs/zero-fuzzing.md, {section}: "), key)

    def test_process_families(self):
        for launch in ["asyncio.create_subprocess_exec('gmir', 'eval', p)",
                       "asyncio.create_subprocess_shell('gmir eval ' + p)",
                       "os.execv(gmir, [gmir, 'eval', p])", "os.execlp(gmir, gmir, 'eval', p)",
                       "os.spawnve(mode, gmir, [gmir, 'eval', p], env)",
                       "os.posix_spawn(gmir, [gmir, 'eval', p], env)"]:
            with self.subTest(launch=launch):
                for body in [launch, launch.replace("'eval'", "cmd").replace("'gmir eval '", "cmd")]:
                    source = ("import os, asyncio\ndef invoke(cmd, p): " + body + "\n"
                              "for v in range(4): invoke(" + ("arg" if body == launch else "'eval'") + ", v)\n")
                    errors = []
                    gate.python_source(source, lambda _, msg: errors.append(msg), None)
                    self.assertIn("CLI eval", str(errors))

    def test_transport_inputs_are_pinned(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(gate, "ROOT", Path(tmp).resolve()):
            path = gate.ROOT / "fixture.py"
            for call in ["self.cli('eval', path, '--inputs', data)", "w.check_jobs(data)",
                         "explicit_semantics.paths(p, data)", "samples.append(data)",
                         "rows = data\n    return dict(rows=rows)"]:
                source = "import test_worker as w\ndef fixture(self):\n    data = source()\n    " + call + "\n"
                path.write_text(source)
                error, = gate.inspect_source(path)
                key = "fixture.py", "fixture", error.rsplit("[", 1)[1].rstrip("]")
                with patch.dict(gate.EXCEPTIONS, {key: "fixed transport fixture"}):
                    self.assertEqual(gate.inspect_source(path), [])
                    path.write_text(source.replace("source()", "changed()"))
                    errors = gate.inspect_sources([path], details=True)
                    self.assertEqual(len(errors), 2)
                    self.assertIn("stale exception", str(errors))
                    self.assertIn("data = changed()", str(errors))

    def test_release(self):
        ci = (gate.ROOT / ".github/workflows/ci.yml").read_text()
        release = (gate.ROOT / "integration/check.sh").read_text()
        self.assertIn("run: python3.13 -B tests/no_fuzzing.py\n", ci)
        self.assertIn("\npython3.13 -B -S tests/no_fuzzing.py\n", release.split("--core")[0])
        self.assertEqual(gate.inspect_source(gate.ROOT / "integration/check.sh"), [])
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / "check.sh"
            script.write_text(release.replace("import json", "import json\nevaluate(d, [[0], [1]])", 1))
            self.assertIn("unbound evaluator evaluate", str(gate.inspect_source(script)))

    def test_resolved_sinks(self):
        errors = []
        gate.python_source("import sqlite3 as sql\nwith sql.connect(path) as db:\n db.execute('SELECT 1')\n"
                           "def check(db): db.execute(program, row)\n", lambda n, _: errors.append(n), None)
        self.assertEqual(errors, [4])
        errors.clear()
        gate.python_source("import sqlite3\ndb = sqlite3.connect(path)\ndb = unknown()\n"
                           "db.execute(program, row)\nother.step(row)\n", lambda n, _: errors.append(n), None)
        self.assertEqual(errors, [4, 5])
        errors.clear()
        gate.python_source("import region_choice as choices\nchoices.refines(old, new)\n"
                           "def check(choices): choices.refines(p, row)\n"
                           "def inspect(region_context): region_context.Facts().step(row)\n",
                           lambda n, _: errors.append(n), None)
        self.assertEqual(errors, [3, 4])
        for path, source in [
            ("tests/region_context.py", "class Facts:\n def use(self): self.step(row)"),
            ("integration/pointer_cases.py", "def step(x): return x\nstep(row)"),
            ("integration/generic.py", "def timing(samples): return samples[0]"),
            ("integration/offline.py", "def run(rows): return dict(rows=rows)"),
        ]:
            with self.subTest(path=path):
                errors.clear()
                gate.python_source(source, lambda n, _: errors.append(n), path)
                self.assertTrue(errors)

    def test_static(self):
        with tempfile.TemporaryDirectory() as tmp:
            model = "row = symbolic.refute_dag(d)['witness']\n"
            chain = "row = base = symbolic.refute_dag(d)['witness']\n"
            fallback = "row = [0, 0]\n"
            check = "evaluate(d, [row])"
            for suffix, expected, source in [
                ("py", "forbidden definition boundary_rows", "def boundary_rows(g): return []"),
                ("py", "unbound evaluator evaluate", model + "for p in programs: evaluate(p, [row])"),
                ("py", "unbound evaluator evaluate", model + "[evaluate(p, [row]) for p in programs]"),
                ("py", "unbound evaluator evaluate", model + "while more(): evaluate(next_program(), [row])"),
                ("py", "unbound evaluator call", "for d in dags: call('evalBatch', [dict(dag=d, samples=[])])"),
                ("py", "unbound evaluator evaluate", model + "class C: r = row\nC.r[0] = 42\n" + check),
                ("py", "unbound evaluator worker.evaluate_for", model + "same = worker.evaluate_for('check-model', row, lambda: row)\nsame[0] = 42\n" + check),
                ("py", "unbound evaluator evaluate", model + "out = evaluate(d, [row])\nevaluate = twist\nmutate(out)\n" + check),
                ("py", "unbound evaluator evaluate", "def f(*symbolic):\n " + model + " " + check),
                ("py", "unbound evaluator evaluate", "def f(**symbolic):\n " + model + " " + check),
                ("py", "unbound evaluator evaluate", "try: f()\nexcept E as symbolic:\n " + model + " " + check),
                ("py", "unbound evaluator evaluate", model + "print(row)\n" + check),
                ("py", "unbound evaluator evaluate", model + "row.copy()\n" + check),
                ("py", "CLI eval", "for x in range(8): subprocess.run([gmir, 'eval', path, '--inputs', x])"),
                ("py", "CLI eval", "from subprocess import run as go\ncmd = ['gmir', 'eval', p]\ngo(cmd)"),
                ("sh", "unbound evaluator evaluate", "python3.13 -B - <<'PY'\nfor i in range(8): evaluate(d, [i])\nPY"),
                ("sh", "unbound evaluator evaluate", "python3 -c 'for i in range(8): evaluate(d, [i])'"),
                ("lean", "Lean evaluator or literal domain", "#eval rule.eval 2"),
                ("lean", "Lean evaluator or literal domain", "def main := rule.eval 2"),
                ("lean", "Lean evaluator or literal domain", "def helper := rule.eval 2\ndef test : IO Unit := IO.println helper"),
                ("lean", "Lean evaluator or literal domain", "def table := [0, 1, 2]\n#eval table"),
                ("py", "unbound evaluator evaluate", chain + "base[0] = 42\n" + check),
                ("py", "unbound evaluator evaluate", chain + "base.append(1)\n" + check),
                ("py", "unbound evaluator call", "row = base = call('implies', queries)[0]['value']\n"
                       "for i in range(64):\n base[0] = i\n call('evalBatch', [dict(dag=d, rows=[row])])"),
                ("py", "unbound evaluator evaluate", chain + "for i in range(64):\n flip(base, i)\n " + check),
                ("py", "unbound evaluator evaluate", "def search():\n " + chain + " while more():\n  out = evaluate(d, [row])\n"
                       "  base[0] = neighbour(out)"),
                ("py", "unbound evaluator evaluate", "row = (other := symbolic.refute_dag(d)['witness'])\nrow[0] = 42\nevaluate(d, [other])"),
                ("py", "unbound evaluator region_core.exec.run", "inputs = base = symbolic.refute(gs, c)['inputs']\nbase['x'] = 42\nregion_core.exec.run(g, inputs)"),
                ("py", "unbound evaluator evaluate", "row = cache[0] = symbolic.refute_dag(d)['witness']\ncache[0][0] = 1\n" + check),
                ("py", "unbound evaluator evaluate", "row = (reply := symbolic.refute_dag(d))['witness']\nflip(row)\nevaluate(d, [reply['witness']])"),
                ("py", "unbound evaluator evaluate", "flip(row := symbolic.refute_dag(d)['witness'])\n" + check),
                ("py", "unbound evaluator mut.run", model + "mut.run(i, row)\n" + check),
                ("py", "unbound evaluator mut.evaluate", model + "mut.evaluate(d, row)\n" + check),
                ("py", "unbound evaluator evaluate", model + "def bump(r=row): r[0] += 1\nbump()\n" + check),
                ("py", "unbound evaluator evaluate", model + "bump = lambda *, r=row: flip(r)\nbump()\n" + check),
                ("py", "unbound evaluator evaluate", model + "buf = []\nbuf += [row]\nflip(buf[0])\n" + check),
                ("py", "unbound evaluator evaluate", model + "buf = {}\nbuf |= {'row':row}\nflip(buf['row'])\n" + check),
                ("py", "unbound evaluator evaluate", model + "def take(): return row\nflip(take())\n" + check),
                ("py", "unbound evaluator evaluate", "def search():\n " + model + " " + check + "\n yield row\n " + check),
                ("py", "unbound evaluator evaluate", "def search():\n " + model + " yield from [row]\n " + check),
                ("py", "unbound evaluator evaluate", "symbolic = Table()\n" + model + check),
                ("py", "unbound evaluator evaluate", "def search(symbolic):\n " + model + " " + check),
                ("py", "unbound evaluator evaluate", "search = lambda symbolic: evaluate(d, [symbolic.refute_dag(d)['witness']])"),
                ("py", "unbound evaluator evaluate", model + "for i in range(64):\n out = evaluate(d, [row])\n row = neighbour(row, out)"),
                ("py", "unbound evaluator call", model + "for i in range(64):\n out = call('evalBatch', [dict(dag=d, samples=[row])])\n"
                       " row = neighbour(row, out)"),
                ("py", "unbound evaluator mir.evaluate", model + "while True:\n out = mir.evaluate(d, [row])\n row = neighbour(row, out)"),
                ("py", "unbound evaluator evaluate", "row = call('implies', queries)[0]['value']\n"
                       "while more:\n out = evaluate(d, [row])\n row = neighbour(row, out)"),
                ("py", "unbound evaluator evaluate", fallback + "try:\n " + model + "except KeyError: pass\n" + check),
                ("py", "unbound evaluator evaluate", fallback + "while more:\n " + model + " break\n" + check),
                ("py", "unbound evaluator evaluate", fallback + "match status:\n case 'candidate':\n  " + model + check),
                ("py", "unbound evaluator evaluate", model + "for i in range(64):\n flip(row, i)\n " + check),
                ("py", "unbound evaluator evaluate", model + "for i in range(64):\n row.__setitem__(0, i)\n " + check),
                ("py", "unbound evaluator evaluate", model + "alias = row\nflip(value=alias)\n" + check),
                ("py", "unbound evaluator evaluate", model + "for cell in row: cell[0] = 42\n" + check),
                ("py", "unbound evaluator evaluate", model + "for alias in [row]: flip(alias)\n" + check),
                ("py", "unbound evaluator evaluate", model + "buf = {}\nbuf['val'] = row\nflip(buf['val'])\n" + check),
                ("py", "unbound evaluator evaluate", model + "put = row.__setitem__\nput(0, 1)\n" + check),
                ("py", "unbound evaluator evaluate", "reply = symbolic.refute_dag(d)\nrow = reply['witness']\nflip(reply['witness'])\n" + check),
                ("py", "unbound evaluator evaluate", model + "while more:\n " + check + "\n row[0] += 1"),
                ("py", "unbound evaluator evaluate", model + "while more:\n " + check + "\n row.reverse()"),
                ("py", "unbound evaluator evaluate", model + "while more:\n " + check + "\n row += [1]"),
                ("py", "unbound evaluator evaluate", model + "try: work()\nexcept KeyError as row: " + check),
                ("py", "unbound evaluator evaluate", model + "match x:\n case {'x': row}: " + check),
                ("py", "unbound evaluator evaluate", model + "match row:\n case [cell]: flip(cell)\n" + check),
                ("py", "unbound evaluator evaluate", model + "while more:\n " + check + "\n del row[0]"),
                ("py", "unbound evaluator evaluate", model + "with ctx() as row: " + check),
                ("py", "unbound evaluator evaluate", model + "for row in others: " + check),
                ("py", "unbound evaluator evaluate", model + "[evaluate(d, [row]) for row in others]"),
                ("py", "unbound evaluator evaluate", model + "import data as row\n" + check),
                ("py", "unbound evaluator evaluate", "import data as row\ntry:\n " + model + "except KeyError: pass\n" + check),
                ("py", "unbound evaluator evaluate", "def search(row):\n try:\n  " + model + " except KeyError: pass\n " + check),
                ("py", "unbound evaluator evaluate", "def search():\n global row\n " + model + " " + check),
                ("py", "unbound evaluator evaluate", "def outer(row):\n def search():\n  nonlocal row\n  " + model + "  " + check),
                ("py", "unbound evaluator proof.evaluate", "from proof import evaluate\nevaluate(d, [[0], [1], [255]])"),
                ("py", "unbound evaluator call", 'ROWS = [[["01","00","00"]], [["ff","00","00"]]]\n'
                       'call("evalBatch", [dict(dag=d, samples=ROWS)])'),
                ("py", "unbound evaluator issue", "assignments = [[binding(w,0)], [binding(w,1)], [binding(w,(1<<w)-1)]]\n"
                       "issue([dict(dag=d, samples=assignments)])"),
                ("py", "unbound evaluator issue", "issue([dict(dag=d, samples=[[binding(w,0)], [binding(w,1)], [binding(w,(1<<w)-1)]])])"),
                ("py", "unbound evaluator region_core.exec.run", 'from region_core.exec import run\nrun(g, {"x":0})\nrun(g, {"x":1})\nrun(g, {"x":255})'),
                ("py", "unbound evaluator mir.evaluate", "mir.evaluate(d, [[0]])\nmir.evaluate(d, [[1]])\nmir.evaluate(d, [[255]])"),
                ("py", "unbound evaluator evaluate", "while v < 1 << w: evaluate(d, [[v]]); v += 1"),
                ("py", "unbound evaluator mir.evaluate", "while v < 256: mir.evaluate(d, [[v]]); v += 1"),
                ("py", "unbound evaluator call", "while v < 256: call('evalBatch', [dict(dag=d, samples=[[v]])]); v += 1"),
                ("py", "unbound evaluator call", "list(map(lambda v: call('evalBatch', [dict(dag=d, samples=[[v]])]), [0,1,255]))"),
                ("py", "unbound evaluator evaluate", "def build():\n xs=[]\n xs.append([1])\n return xs\nevaluate(d, build())"),
                ("py", "unbound evaluator issue", "def build():\n xs=[]\n xs += [[1]]\n return xs\nissue(build())"),
                ("py", "forbidden load core.differential", "go = partial(core.differential, old); go(new)"),
                ("py", "forbidden load core.sample_rows", "list(map(core.sample_rows, groups))"),
                ("py", "forbidden load core.differential", 'TABLE = {"d": core.differential}; TABLE["d"](a, b)'),
                ("py", "forbidden load core.sweep", "for f in (core.sweep, core.boundary_rows): f(g)"),
                ("py", "forbidden load trials", "list(map(trials, groups))"),
                ("py", "evaluator reference worker.call", "list(map(worker.call, methods, jobs))"),
                ("py", "evaluator reference proof.evaluate", "from proof import evaluate as apply_rule\nhandlers = [apply_rule]"),
                ("py", "evaluator reference region_core.exec.run", "from region_core.exec import run as compute\npartial(compute, g)"),
                ("py", "unbound evaluator worker.call", "worker.call(method, batch)"),
                ("py", "unbound evaluator evaluate", "def forward(rows): evaluate(d, rows)\nforward([[1]])"),
                ("py", "unbound evaluator evaluate", "def search(rows): evaluate(d, rows)"),
                ("py", "unbound evaluator evaluate", "row = [1]\nif ok: row = symbolic.refute_dag(d)['witness']\nevaluate(d, [row])"),
                ("py", "unbound evaluator evaluate", "def build(): return symbolic.refute_dag(d)['witness']\nevaluate(d, [build()])"),
                ("py", "unbound evaluator evaluate", "row = symbolic.refute_dag(d)['witness']\nlist(map(lambda row: evaluate(d, [row]), xs))"),
                ("py", "unbound evaluator region_semantics.function", "from region_semantics import function as semantics\nsemantics(op, t)(42)"),
                ("py", "evaluator reference worker.call", "from worker import call as send\npartial(send, 'evalBatch')"),
                ("py", "unbound evaluator worker.evaluate_for", "worker.evaluate_for('check-model', [1], action)"),
                ("py", "unbound evaluator evaluate", "model = symbolic.refute_dag(d)\nevaluate(d, [[1]])"),
                ("py", "unbound evaluator evaluate", "row = symbolic.refute_dag(d)['witness']\nrow = [1]\nevaluate(d, [row])"),
                ("py", "unbound evaluator evaluate", "row = symbolic.refute_dag(d)['witness']\nrow[0] = 1\nevaluate(d, [row])"),
                ("py", "fixed input loop", "for x in [0, 1, -1, 255]: probe(x)"),
                ("lean", "Lean evaluator or literal domain", "def table := [0#8, 1#8, 255#8, 128#8]"),
                ("lean", "Lean evaluator or literal domain", "def table := [(0 : BitVec 8), (255 : BitVec 8)]"),
                ("lean", "Lean evaluator or literal domain", "def table (w : Nat) := [0, 1, 2^w - 1, 2^(w-1)]"),
                ("lean", "Lean evaluator or literal domain", "def test := [0#8, 1#8, 255#8, 128#8].map (fun x => rule.eval x)"),
                ("lean", "Lean evaluator or literal domain", "def test := [0, 1, 2^w - 1, 2^(w-1)].map (evaluate r)"),
                ("lean", "Lean evaluator or literal domain", "def test := do\n  for i in List.range 256 do discard <| evaluate r i"),
                ("lean", "Lean evaluator or literal domain", "def test := do\n  while i < 256 do discard <| r.eval i"),
                ("lean", "Lean evaluator or literal domain", "def handler := GMIR.Worker.evaluate"),
                ("lean", "Lean evaluator or literal domain", "def handler := Program.step"),
                ("lean", "Lean evaluator or literal domain", "def handler := ChoiceProgram.traceEnd"),
                ("lean", "Lean evaluator or literal domain", "def runOne := MemoryProgram.follow"),
                ("py", "unbound evaluator region_semantics.Semantics.function", "from region_semantics import Semantics as S\napply = S.function(op, f, ins, outs)"),
                ("py", "unbound evaluator operation.run", "operation.run(shape)(0)"),
                ("sh", "shell gmir eval", "for v in 0x0 0x1 0xff; do gmir eval x.mir --inputs $v; done"),
                ("sh", "shell gmir eval", "seq 0 255 | while read v; do gmir eval x.mir --inputs $v; done"),
                ("sh", "shell gmir eval", '"$GMIR" eval x.mir --inputs file'),
                ("py", "unbound evaluator call", """def rows_for(d):
    ws = d["inputs"]
    sizes = set(ws).union(*(n[1] for n in d["nodes"]))
    zero = [0] * len(ws)
    yield zero
    for i,w in enumerate(ws):
        for value in sorted({1, *sizes, *((1 << k) - 1 for k in sizes)}):
            if value < 1 << w:
                xs = zero.copy()
                xs[i] = value
                yield xs
call("evalBatch", [dict(dag=d, samples=list(rows_for(d)))])"""),
                ("py", "unbound evaluator call", "CASES = [0,1,255,65535]\nfor n in CASES: call('evalBatch', [[n]])"),
                ("py", "unbound evaluator evaluate", "for x in range(256): evaluate(dag, [[x]])"),
                ("py", "unbound evaluator call", "for v in (0,1,(1 << w)-1,1 << (w-1)): call('evalBatch', [[v]])"),
                ("py", "unbound evaluator worker.exchange", "from worker import exchange as send\n[send([('evalFold', [i])]) for i in range(w)]"),
                ("py", "unbound evaluator issue", "for n in range(w): issue([dict(dag=d, samples=[[n]])])"),
                ("py", "unbound evaluator replay", "for n in range(w): replay(bundle(n))"),
                ("py", "unbound rows", "jobs = [{'rows': [v]} for v in range(8)]"),
                ("py", "unbound samples", "job = dict(samples=[[hex(i)] for i in range(8)])"),
                ("py", "unbound evaluator call", "batch = [[hex(i)] for i in range(8)]\ncall('evalBatch', batch)"),
                ("py", "unbound evaluator call", "call('evalBatch', [{'samples': [[0], [1], [255]]}])"),
                ("py", "unbound rows", "job = dict(rows=[[['00']], [['ff']]])"),
                ("py", "unbound evaluator issue", "seq = []\nfor n in range(w): seq.append([n])\nissue(seq)"),
                ("py", "unbound evaluator call", "def gen(w):\n for i in range(w): yield 1 << i\ncall('evalBatch', list(gen(w)))"),
                ("py", "unbound rows", "def xs(w): return [0, w-1, 1 << w]\nfor n in xs(w): dispatch(rows=[[n]])"),
                ("py", "unbound evaluator issue", "def xs(w): return [0, w, 1 << w]\nfor n in xs(w): issue(n)"),
                ("py", "unbound evaluator issue", "def run():\n for i in CASES: issue(i)\nCASES = [0, 1, 2]\nrun()"),
                ("py", "unbound evaluator issue", "seq = []\nfor n in range(w): seq.append([n])\nfor k in seq: issue(k)"),
                ("py", "unbound evaluator call", "def submit(x): call('evalIntrinsic', [[x]])\nfor i in range(16): submit(i)"),
                ("py", "unbound evaluator worker.call", "from worker import call as ask\nfor i in range(9): ask('evalPinnedFold', [[i]])"),
                ("py", "unbound evaluator call", "for i in range(2): call('verifyBatch', [literal_rule(i)])"),
                ("py", "zlib.crc32", "from zlib import crc32 as gen\nfor i in range(4): v = gen(bytes(i))"),
                ("py", "modular recurrence", "state = (state + 37) % 256"),
                ("py", "hash-derived value", "from time import time_ns as clock\nv = clock() & 255"),
                ("py", "unbound evaluator call", "from time import time_ns as t\ncall('evalBatch', [[t()]])"),
                ("py", "unbound evaluator issue", "from time import time as t\nstamp = t()\nissue([[stamp]])"),
                ("py", "linear congruential generator", "def advance(v): return (v * 1664525 + 1013904223) & 0xffffffff"),
                ("lean", "Lean evaluator or literal domain", "def cands : List Nat := [0, 1, 255, 65535]"),
                ("lean", "Lean evaluator or literal domain", "def run : IO Unit := do\n  for i in [:256] do IO.println i"),
                ("lean", "Lean evaluator or literal domain", "def run (n : Nat) : IO Unit := do\n  for i in [:n] do IO.println i"),
                ("py", "fixed trial table", "points = (0, 1, 2**32-1)\nrows = [evaluate(v) for v in points]"),
                ("py", "fixed input sweep", "cases = [(1,2), (2,3)]\nfor a,b in cases: evaluate((a,b))"),
                ("py", "unbound evaluator execute", "results = {n: execute(n) for n in (0,1,255)}"),
                ("py", "random", "import random\nrandom.randrange(8)"),
                ("py", "random", "import random as r\nr.choice(xs)"),
                ("py", "secrets.randbits", "from secrets import randbits as take\ntake(8)"),
                ("py", "forbidden load random", "from importlib import import_module as load\nload('ran' + 'dom')"),
                ("py", "forbidden load random", "getattr(__import__('importlib'), 'import_module')('random')"),
                ("py", "core.differential", "from core import differential as compare\ncompare(a,b)"),
                ("py", "forbidden load obj.boundary_rows", "take = obj.boundary_rows\ntake()"),
                ("py", "linear congruential generator", "state = (state * 1664525 + 1013904223) & 0xffffffff"),
                ("py", "xor shift", "def step(x):\n x ^= x << 13\n return x"),
                ("py", "hash-derived value", "import hashlib\nx = int.from_bytes(hashlib.sha256(b'x').digest())"),
                ("py", "hash-derived value", "values = [hash(i) % 256 for i in range(8)]"),
                ("py", "core.trials", "from core import trials as other\nother()"),
                ("py", "forbidden load random", "import importlib as lib\nload = lib.import_module\nload(name='random')"),
                ("py", "fixed input sweep", "xs: list[int] = [0, 1, 255]\nfor a in xs: execute(a)"),
                ("py", "Cartesian input table", "from itertools import product as cross\nfor row in cross([0, 1], repeat=3): evaluate(row)"),
                ("py", "fixed input loop", "for x in (k-1, k, k+1): check(x)"),
                ("py", "linear congruential generator", "def gen(x): return (x * 48271) % 2147483647"),
                ("py", "hash-derived byte", "import hashlib\nxs = [hashlib.md5(bytes(i)).digest()[0] for i in range(5)]"),
                ("py", "fixed trial table", "TRIALS = [[0], [1], [-1]]\nfor x in TRIALS: run(x)"),
                ("py", "fixed trial table", "points = [0,1,255]"),
                ("py", "hash-derived sequence", "import hashlib\nfor v in hashlib.sha256(b'key').digest(): execute(v)"),
                ("py", "forbidden load random", "from importlib.util import find_spec as locate\nlocate('random')"),
                ("py", "os.getrandom", "from os import getrandom as bits\nbits(1)"),
                ("lean", "Lean evaluator or literal domain", "def inputs := #[0, 1, 255]"),
                ("lean", "generator or input table", "def draw := IO.rand\ndef call := draw 1 2"),
                ("sh", "fixed shell input table", "for x in 0 1 255; do eval_case $x; done"),
                ("lean", "generator or input table", "def roll := IO.rand 0 255"),
                ("lean", "Lean evaluator or literal domain", "def step (s : Nat) := (s * 37 + 5) % 256"),
                ("sh", "echo $RANDOM", "echo $RANDOM"),
                ("sh", "random", "python3 -c 'import random as r; r.random()'"),
            ]:
                with self.subTest(source=source):
                    path = Path(tmp) / ("bad." + suffix)
                    if suffix == "lean" and source.startswith("def ") and "IO " not in source and "main" not in source:
                        source += "\n#eval " + source.split()[1]
                    path.write_text(source + "\n")
                    run = subprocess.run([sys.executable, gate.__file__, path], capture_output=True, text=True)
                    self.assertEqual(run.returncode, 1, run.stderr)
                    self.assertIn(str(path) + ":", run.stderr)
                    self.assertIn(expected, run.stderr)
            pure = Path(tmp) / "pure.lean"
            pure.write_text("def inputs := #[0, 1, 255]\ndef meaning := rule.eval 2\ntheorem identity : meaning = meaning := rfl\n"
                            "example : [1, 2, 3].length = 3 := by decide +kernel\n")
            self.assertEqual(gate.inspect_source(pure), [])
            path = Path(tmp) / "ordinary.py"
            path.write_text("def residue(a,b,c,m): return (a*b + c) % m\nkey = hash(name)\n")
            self.assertEqual(gate.inspect_source(path), [])

    def test_forbidden_loads(self):
        lines = set()
        gate.python_source("from core import differential as compare\n"
                           "handlers = [compare]\nhandler = partial(compare, old)\n"
                           "fields = [record.samples]\n", lambda line, _: lines.add(line), None)
        self.assertEqual(lines, {1, 2, 3, 4})

    def test_static_provenance(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "good.py"
            for source in [
                "row = base = symbolic.refute_dag(d)['witness']\nn = len(base)\nevaluate(d, [row])",
                "if (row := symbolic.refute_dag(d)['witness']): evaluate(d, [row])",
                "def check_model(d):\n row = symbolic.refute_dag(d)['witness']\n return evaluate(d, [row])",
                "for d in dags:\n row = symbolic.refute_dag(d)['witness']\n evaluate(d, [row])",
                "row = symbolic.refute_dag(d)['witness']\nif len(row): evaluate(d, [row])",
                "row = symbolic.refute_dag(d)['witness']\nout = evaluate(d, [row])\nassert_valid(out)",
                "row = symbolic.refute_dag(d)['witness']\nassert_valid(evaluate(d, [row]))",
                "def f():\n from worker import call as send\n row = symbolic.refute_dag(d)['witness']\n"
                " send('evalBatch', [dict(dag=d, rows=[row])])",
                "from proof import evaluate as check\ncheck(d, [])",
                "from worker import call as ask\nask('verifyBatch', [dict(dag=d, samples=[])])",
                "from worker import exchange\nexchange([('evalBatch', [{'dag':d, 'rows':[]}])])",
                "from symbolic import refute_dag as solve\nreply = solve(names, d, budget=budget)\n"
                "row = reply['witness']\nworker.evaluate_for('check-model', row, lambda: evaluate(d, [row]))",
                "import symbolic as s\nmodel = s.refute(gs, c, budget=b)\n"
                "inputs = model['inputs']\nregion_core.exec.run(g, inputs, semantics)",
                "from worker import call\nreply = call('implies', queries)[0]\n"
                "row = reply['value']\ncall('evalBatch', [dict(dag=d, rows=[row])])",
            ]:
                with self.subTest(source=source):
                    path.write_text(source + "\n")
                    self.assertEqual(gate.inspect_source(path), [])
        for filename, source in [
            ("integration/proof.py", "def decode_certificate(data):\n"
             "    package = parse(data.decode())\n    proof = package['body']['proof']\n"
             "    return evaluate(d, [proof['witness']])"),
            ("integration/mir.py", "def evaluate(dag, row):\n"
             "    return call('eval', [dict(dag=dag, inputs=row)])"),
            ("integration/worker.py", "def call(method, items):\n    return exchange(items)"),
            ("integration/worker.py", "def exchange(requests): pass\n"
             "def call(method, items):\n    return exchange([(method, items)])[0]"),
        ]:
            errors = []
            gate.python_source(source, lambda _, msg: errors.append(msg), filename)
            self.assertEqual(errors, [])
            gate.python_source(source, lambda _, msg: errors.append(msg), "tools/" + Path(filename).name)
            self.assertIn("unbound evaluator", str(errors))

    def test_exact_exception(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(gate, "ROOT", Path(tmp).resolve()):
            path = gate.ROOT / "fixture.py"
            path.write_text("def check():\n    evaluate(d, [[1]])\n")
            error, = gate.inspect_source(path)
            digest = error.rsplit("[", 1)[1].rstrip("]")
            key = "fixture.py", "check", digest
            with patch.dict(gate.EXCEPTIONS, {key: "fixed decoder regression"}):
                path.write_text("# moved\n\ndef check():\n    evaluate( d, [[1]] )\n")
                self.assertEqual(gate.inspect_source(path), [])
                path.write_text(path.read_text() + "    evaluate(d, [[1]])\n")
                self.assertIn("ambiguous exception", str(gate.inspect_source(path)))
                for source in ["def other():\n    evaluate(d, [[1]])", "def check():\n    evaluate(d, [[2]])",
                               "def check():\n    pass"]:
                    path.write_text(source + "\n")
                    errors = gate.inspect_sources([path], details=True)
                    self.assertIn("fixed decoder regression", str(errors))
                    if "[[2]]" in source:
                        self.assertIn("evaluate(d, [[2]])", str(errors))
                    self.assertIn("stale exception", str(errors))
                    if "evaluate" in source:
                        self.assertIn("unbound evaluator", str(errors))

    def test_worker_timeout(self):
        with tempfile.TemporaryDirectory() as tmp:
            env = gate.interpreter(Path(tmp))
            source = (
                "import subprocess, sys\n"
                f"sys.path.insert(0, {str(gate.ROOT / 'integration')!r})\n"
                "from worker import run_tree\n"
                "try:\n"
                "    run_tree([sys.executable, '-c', 'import time; time.sleep(10)'], timeout=0.25)\n"
                "except subprocess.TimeoutExpired:\n"
                "    print('timeout')\n")
            cmd = ["python3", "-E", "-s", "-S", "-c"]
            self.assertEqual(gate.audited([*cmd, source], env).strip(), "timeout")
            with self.assertRaisesRegex(RuntimeError, "forbidden"):
                gate.audited([*cmd, "import subprocess; subprocess.run(['ps','-A','-o','pid=,ppid='])"], env)

    def test_native_parser(self):
        with tempfile.TemporaryDirectory() as tmp:
            env = gate.interpreter(Path(tmp))
            cmd = ["python3", "-E", "-s", "-S", "-c"]
            prefix = ("import subprocess, sys; "
                      f"sys.path.insert(0, {str(gate.ROOT / 'integration')!r}); "
                      "from worker import native_run; ")
            binary = str(gate.ROOT / ".build/mir/gmir-native")
            parse = "print(native_run('mir-text', 'modules', '', text='')['modules'])"
            self.assertEqual(gate.audited([*cmd, prefix + parse], env).strip(), "[]")
            with self.assertRaisesRegex(RuntimeError, "direct native parser launch"):
                gate.audited([*cmd, prefix + f"subprocess.run([{binary!r}, 'mir-text', 'modules', ''])"], env)
            with self.assertRaisesRegex(RuntimeError, "unaudited native command"):
                gate.audited([*cmd, prefix + "native_run('verify', '--help')"], env)

    def test_children(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = gate.interpreter(root)
            child = root / "child.py"
            flags = ["-E", "-s", "-S"]
            parent = ("import sys, subprocess; "
                      "subprocess.run([sys.executable, '-E', '-s', '-S', sys.argv[1]])")
            for code in ["import random as r; r.getrandbits(8)", "def trials(): pass\ntrials()",
                         "from os import urandom as draw; draw(1)"]:
                with self.subTest(code=code):
                    child.write_text(code + "\n")
                    with self.assertRaisesRegex(RuntimeError, "forbidden"):
                        gate.audited(["python3", *flags, "-c", parent, child], env)
                    self.assertIn("start " + str(child), Path(env["GMIR_AUDIT"]).read_text())
            child.write_text("import random\nrandom.getrandbits(8)\n")
            prefix = ("import os, shlex, subprocess, sys; "
                      f"argv = [{sys.executable!r}, '-E', '-s', '-S', sys.argv[1]]; ")
            for spawn in [
                "os.system(shlex.join(argv))",
                "subprocess.run(['/bin/sh', '-c', shlex.join(argv)])",
                "subprocess.run(shlex.join(argv), shell=True)",
                "os.posix_spawn(argv[0], argv, os.environ)",
                "os.execv(argv[0], argv)",
                "os.spawnv(os.P_WAIT, argv[0], argv)",
                "subprocess.run(argv)",
                "subprocess.run([sys.executable, sys.argv[1]], env={})",
                "subprocess.run(['lake', 'env', *argv])",
            ]:
                with self.subTest(spawn=spawn):
                    with self.assertRaisesRegex(RuntimeError, "forbidden"):
                        gate.audited(["python3", *flags, "-c", prefix + spawn, child], env)
            child.write_text("import tempfile\nwith tempfile.TemporaryDirectory(): print('ok')\n")
            self.assertEqual(gate.audited(["python3", *flags, child], env).strip(), "ok")
            self.assertEqual(gate.audited(["python3", *flags, "-c", parent, child], env).strip(), "ok")
            # A newer glibc makes subprocess prefer os.posix_spawn for the same audited child.
            newer = "import os, subprocess; os.POSIX_SPAWN_CLOSEFROM = 2; subprocess._HAVE_POSIX_SPAWN_CLOSEFROM = True; "
            self.assertEqual(gate.audited(["python3", *flags, "-c", newer + parent, child], env).strip(), "ok")

    def test_search_cannot_execute(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = gate.interpreter(root)
            (root / "proof.py").write_text("def evaluate(dag, rows): return rows\n")
            path = root / "search.py"
            path.write_text("from proof import evaluate as run\ndef search(): return run({}, [[42]])\nsearch()\n")
            with self.assertRaisesRegex(RuntimeError, "forbidden"):
                gate.audited(["python3", "-E", "-s", "-S", path], env)

    def test_external_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = gate.interpreter(root)
            command = root / "gmir"
            command.write_text('#!/bin/sh\nexec python3 -E -s -S "$0.py" "$@"\n')
            command.chmod(0o755)
            (root / "worker.py").write_text(
                "def evaluate_for(purpose, inputs, action): return action()\n"
                "def exchange(requests): pass\n")
            (root / "mir.py").write_text(
                "from worker import exchange\n"
                "def encode_inputs(bindings): return [bindings['x']]\n"
                "def evaluate_inputs(purpose, bindings):\n"
                "    item = dict(rows=[encode_inputs(bindings)], purpose=purpose)\n"
                "    exchange([('evalBatch', [item])])\n")
            (root / "proof.py").write_text(
                "from mir import evaluate_inputs\nfrom worker import evaluate_for\n"
                "def check(purpose, inputs):\n"
                "    evaluate_for(purpose, inputs, lambda: evaluate_inputs(purpose, inputs))\n"
                "def decode_certificate(data, inputs): check('replay-witness', inputs)\n")
            script = root / "gmir.py"
            script.write_text(
                "import sys, proof\nfrom pathlib import Path\n"
                "row = dict(x=7)\n"
                "if sys.argv[1] == 'eval': proof.check('user-eval', row)\n"
                "else: proof.decode_certificate(Path(sys.argv[2]).read_bytes(), row)\n")
            data = root / "input.json"
            for purpose, args, raw in [
                ("user-eval", ["eval", "--inputs", data], '{"x":7}'),
                ("replay-witness", ["replay", data], '{"body":{"proof":{"witness":{"x":7}}}}'),
            ]:
                with self.subTest(purpose=purpose):
                    data.write_text(raw)
                    gate.audited([command, *args], env)
                    self.assertIn("evaluate " + purpose + " worker.evalBatch", Path(env["GMIR_AUDIT"]).read_text())
                    data.write_text(raw.replace("7", "9"))
                    with self.assertRaisesRegex(RuntimeError, "forbidden"):
                        gate.audited([command, *args], env)

    def test_memory_model_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = gate.interpreter(root)
            (root / "region_memory_search.py").write_text(
                'def refutation(): return {"x": 1}, {}, {}\n')
            (root / "worker.py").write_text(
                "def evaluate_for(purpose, inputs, action): return action()\n")
            script = root / "search.py"
            start = ("from worker import evaluate_for\nfrom region_memory_search import refutation\n"
                     "inputs, _, _ = refutation()\n")
            check = 'evaluate_for("check-model", inputs, lambda: None)\n'
            command = ["python3", "-E", "-s", "-S", script]
            script.write_text(start + check)
            gate.audited(command, env)
            script.write_text(start + 'inputs["x"] = 2\n' + check)
            with self.assertRaisesRegex(RuntimeError, "forbidden"):
                gate.audited(command, env)

    def test_model_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = gate.interpreter(root)
            (root / "symbolic.py").write_text(
                'def refute_dag(): return dict(status="candidate", witness=[["01","00","00"]])\n'
                'def refute(): return dict(status="none")\n')
            (root / "worker.py").write_text(
                "def evaluate_for(purpose, inputs, action): return action()\n"
                "def exchange(requests): pass\n")
            (root / "proof.py").write_text(
                "from worker import exchange\n"
                "def evaluate(dag, rows): exchange([('evalBatch', [dict(rows=rows, purpose='check-model')])])\n")
            script = root / "search.py"
            imports = ("from worker import evaluate_for, exchange\nfrom proof import evaluate\n"
                       "from symbolic import refute_dag, refute\n")
            model = 'row = refute_dag()["witness"]\n'
            check = 'evaluate_for("check-model", row, lambda: evaluate({}, [row]))\n'
            command = ["python3", "-E", "-s", "-S", script]
            script.write_text(imports + model + check)
            gate.audited(command, env)
            trace = Path(env["GMIR_AUDIT"]).read_text()
            self.assertIn("evaluate check-model worker.evalBatch", trace)
            for method in ("evalFold", "evalPinnedFold", "evalIntrinsic", "unknown"):
                with self.subTest(method=method):
                    request = f"exchange([({method!r}, [dict(value=42)])])"
                    for action in (request, check.replace("evaluate({}, [row])", request)):
                        script.write_text(imports + model + action)
                        with self.assertRaisesRegex(RuntimeError, "forbidden"):
                            gate.audited(command, env)
            for misuse in [
                'row = [["01","00","00"]]\n' + check,
                model + 'row[0][0] = "02"\n' + check,
                model + 'refute()\n' + check,
                model + check + check,
                model + check.replace("[row]", "[[42]]"),
                model + check.replace("[row]", "[row, row]"),
                model + check.replace("check-model", "user-eval"),
                model + check.replace("check-model", "replay-witness"),
                model + "exchange([('evalBatch', [dict(rows=[row])])])\n",
                model + "exchange([('verifyBatch', [dict(rows=[row])])])\n",
                model + "exchange([('verifyBatch', [dict(samples=[row])])])\n",
                model + "exchange([('verifyBatch', [dict(dag=dict(inputs=[], "
                        "outputs=[[['lit',8,'00'],['lit',8,'01']]]), samples=[])])])\n",
                model + check.replace("evaluate({}, [row])",
                    "exchange([('evalBatch', [dict(rows=[row], samples=[[42]], purpose='check-model')])])"),
            ]:
                with self.subTest(misuse=misuse):
                    script.write_text(imports + misuse)
                    with self.assertRaisesRegex(RuntimeError, "forbidden"):
                        gate.audited(command, env)

    def test_semantics_steps(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = gate.interpreter(root)
            core = root / "region_core"
            core.mkdir()
            (core / "exec.py").write_text(
                "from region_semantics import apply\ndef run(graph, inputs): return apply(inputs)\n")
            (root / "region_semantics.py").write_text("def apply(value): return value\n")
            (root / "symbolic.py").write_text('def refute(): return dict(status="candidate", inputs={"x":7})\n')
            (root / "worker.py").write_text("def evaluate_for(purpose, inputs, action): return action()\n")
            script = root / "search.py"
            imports = ("from region_core.exec import run, apply\nfrom worker import evaluate_for\n"
                       "from symbolic import refute\nx = refute()['inputs']\n")
            wrap = 'evaluate_for("check-model", x, lambda: {})'
            command = ["python3", "-E", "-s", "-S", script]
            script.write_text(imports + wrap.format("run(None, x)"))
            gate.audited(command, env)
            self.assertIn("evaluate check-model region_semantics.apply", Path(env["GMIR_AUDIT"]).read_text())
            for expr in ["apply(3)", "run(None, x)", wrap.format("apply(3)"), wrap.format("run(None, {'x':8})")]:
                with self.subTest(expr=expr):
                    script.write_text(imports + expr)
                    with self.assertRaisesRegex(RuntimeError, "forbidden"):
                        gate.audited(command, env)


if __name__ == "__main__":
    unittest.main()
