"""Region path from snapshots to replayed evidence. One Lean batch covers it."""
import json
from pathlib import Path
import re
import tempfile
import unittest

import native_report
import region_fixtures as fx
from gmir_cli import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

FIXTURES = fx.ROOT / "tests/gmir/fixtures/24.0.0git"
RETURN = "S_ENDPGM 0, implicit $vgpr0"


def chain(count, constants):
    """Repeat one local change, each behind a shared XOR with %y."""
    old, new, x = [], [], "%x"
    for k in range(count):
        c = constants(k)
        old += [f"%a{k} = G_AND {x}, #255", f"%b{k} = G_AND %a{k}, #{c}", f"%c{k} = G_ADD %b{k}, #0", f"%x{k} = G_XOR %c{k}, %y"]
        new += [f"%b{k} = G_AND {x}, #{c}", f"%x{k} = G_XOR %b{k}, %y"]
        x = f"%x{k}"
    return tuple(fx.block("\n".join(s), x) for s in (old, new))


def frozen(name, which, rename=None, s32=None):
    """One frozen function body under a new name, optionally renumbered."""
    text = (FIXTURES / name / (which + ".mir")).read_text()
    body = re.search(r"^body: *\|\n(.*?)^\.\.\.", text, re.M | re.S)[1]
    if rename:
        body = fx.renumber(body, rename)
    if s32:
        body = re.sub(r"\([si]32\)", f"({s32})", body)
    return [s.strip() for s in body.splitlines() if s.strip()]


def cases():
    pairs = {**fx.pairs(), **fx.special()}
    for name, size in (("chain_n10", "chain-n10"), ("chain_n100", "chain-n100"), ("count_mask", "count-mask")):
        pairs[name] = tuple(frozen(size, w) for w in ("before", "after"))
    text = "".join((FIXTURES / f"chain-n10/{side}.mir").read_text() for side in ("before", "after"))
    registers = sorted({int(v) for v in re.findall(r"%(\d+)\b", text)})
    ids = dict(zip(registers, reversed(registers))).__getitem__
    for name, kw in (("chain_n10_shift20000", dict(rename=lambda k: k + 20000)), ("chain_n10_permuted", dict(rename=ids)),
                     ("chain_n10_s32", dict(s32="s32")), ("chain_n10_i32", dict(s32="i32"))):
        pairs[name] = tuple(frozen("chain-n10", w, **kw) for w in ("before", "after"))
    old, new = pairs["chain_n100"]
    pairs["chain_n100_mask14"] = old, [s.replace("G_CONSTANT i32 15", "G_CONSTANT i32 14") for s in new]
    old, new = pairs["count_mask"]
    phi = next(s for s in new if "G_PHI %1" in s)
    own, latch = phi.partition(":")[0], re.search(r"%bb\.0, (%\d+)", phi)[1]
    pairs["count_mask_bad_backedge"] = old, [s.replace(latch + "(", own + "(").replace(latch + ",", own + ",")
                                             if s == phi else s for s in new]
    two = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%c = G_AND %y, #127\n%d = G_AND %c, #7\n%r = G_XOR %b, %y\n%s = G_XOR %d, %x"
    swapped = "%c = G_AND %y, #127\n%a = G_AND %x, #255\n%d = G_AND %c, #7\n%b = G_AND %a, #15\n%r = G_XOR %b, %y\n%s = G_XOR %d, %x"
    after = "%b = G_AND %x, #15\n%d = G_AND %y, #7\n%r = G_XOR %b, %y\n%s = G_XOR %d, %x"
    pairs["reorder_first"] = fx.block(two, "%r %s"), fx.block(after, "%r %s")
    pairs["reorder_second"] = fx.block(swapped, "%r %s"), fx.block(after, "%r %s")
    pairs["same_256"] = chain(256, lambda k: 15)
    pairs["distinct_32"] = chain(32, lambda k: 2 * k + 1)
    pairs["unchanged"] = (fx.block("%r = G_ADD %x, %y", "%r"),) * 2
    return pairs


UNWRITTEN = ("no proof, and no counterexample because the tool does not use a fact of the LLVM IR: "
             "a load of private memory that the entry function did not write")


@real_library_check
class NativeBatch(unittest.TestCase):
    def test_native_composition(self):
        corpus = cases()
        proved = """and_zero_forward chain_i16 chain_n10 chain_n100 chain_n10_i32 chain_n10_permuted
                    chain_n10_s32 chain_n10_shift20000 changed_48 changed_70 count_mask diamond distinct_32 drop_nuw
                    drop_samesign dup_input nondeterministic_value reorder_first reorder_second same_256 seventeen_live_ins suffix_mask swapped_outputs_same
                    two_adjacent two_consumers_ok two_independent two_sequential virtual_output volatile_same""".split()
        refuted = """add_nuw add_samesign and_zero_exchanged chain_n100_mask14 count_mask_bad_backedge
                     diamond_swapped extra_store multi_result_wrong_slot same_name_different_source swapped_outputs_crossed
                     two_consumers_wrong""".split()
        gaps = "irreducible_loop no_observation unknown_implicit_write volatile_op".split()
        expected = {name: status for status, group in (("PROVED", proved), ("REFUTED", refuted),
                    ("UNSUPPORTED", gaps)) for name in group}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            out = d / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (d / side).write_text(fx.module({n: pair[k] for n, pair in corpus.items()}))
            run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--strict-ci",
                       "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            report = json.loads(run.stdout)
            self.assertEqual(report["engine"], "llvm-cpp")
            result, = report["runs"]
            rows = result["functions"]
            self.assertEqual(result["unchangedFunctions"], ["unchanged"])
            self.assertEqual(set(rows), set(corpus) - {"unchanged"})
            self.assertEqual(set(rows), set(expected))
            self.assertEqual(rows["volatile_same"]["composition"], "volatile-read")
            store = rows["extra_store"]
            self.assertEqual(store["memory"]["model"], "sequential")
            self.assertEqual(store["memory"]["spaces"], [1])
            self.assertEqual(store["ends"], {"old": "returns", "new": "returns"})
            self.assertIn([[0, 7], [1, 0]], store["witness"][1])
            self.assertEqual(rows["nondeterministic_value"]["composition"], "choice-lockstep")
            for name, status in expected.items():
                row = rows[name]
                self.assertEqual(row["status"], status, name)
                if status in ("PROVED", "REFUTED"):
                    self.assertEqual(row["scope"], "Function")
                    self.assertEqual(row["theorem"], "programVerified")
                    self.assertTrue((out / row["claim"]).is_file())
                    if status == "REFUTED":
                        self.assertTrue(row["witness"])
                else:
                    self.assertTrue(row["reason"])
            for name in proved + ["extra_store"]:
                self.assertTrue(rows[name]["regions"], name)
                for r in rows[name]["regions"]:
                    self.assertEqual(r["status"], "REGION_PROVED", (name, r))
            for name, count, distinct in (("same_256", 256, 1), ("distinct_32", 32, 32),
                                           ("changed_48", 1, 1), ("changed_70", 1, 1),
                                           ("seventeen_live_ins", 1, 1), ("swapped_outputs_crossed", 1, 1)):
                regions = rows[name]["regions"]
                self.assertEqual(len(regions), count)
                self.assertEqual(len({r["statementKey"] for r in regions}), distinct)
                if name in proved:
                    self.assertTrue(all(r["status"] == "REGION_PROVED" for r in regions))
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            checked = json.loads(replay.stdout)
            self.assertEqual(checked["status"], "ACCEPTED")
            self.assertEqual(checked["summary"], report["summary"])

    def test_large_sum_counterexamples(self):
        pairs = fx.pairs()
        long, folded = pairs["changed_70"]
        total, reverse = pairs["seventeen_live_ins"]
        wrong = [s.replace("G_CONSTANT i32 70", "G_CONSTANT i32 69") for s in folded]
        repeated = [s.replace("G_ADD %31, %0", "G_ADD %31, %1") for s in reverse]
        rows = self.check_scalar_pairs({
            "wrong_sum": (long, wrong, "REFUTED"),
            "repeated_input": (total, repeated, "REFUTED"),
        })
        for row in rows.values():
            region, = row["regions"]
            self.assertEqual(region["status"], "REGION_REFUTED")
        inputs, outputs = rows["repeated_input"]["witness"]
        self.assertEqual(len(inputs), 17)
        (old, new), = outputs
        self.assertNotIn(None, (old, new))
        self.assertNotEqual(old, new)

    def test_independent_outputs(self):
        ty = "<2 x i32>"
        live = [f"%{i}:_({ty}) = COPY $vgpr{2*i}_vgpr{2*i+1}" for i in range(3)]
        use = [f"$vgpr6_vgpr7 = COPY %8({ty})"]
        expanded = [*live, "%3:_(i32) = G_CONSTANT i32 32",
                    f"%4:_({ty}) = G_SPLAT_VECTOR %3(i32)", f"%5:_({ty}) = G_SUB %4, %2",
                    f"%6:_({ty}) = G_SHL %0, %2", f"%7:_({ty}) = G_LSHR %1, %5",
                    f"%8:_({ty}) = G_OR %7, %6", *use]
        folded = [*live, f"%8:_({ty}) = G_FSHL %0, %1, %2", *use]
        swapped = [*live, f"%8:_({ty}) = G_FSHL %1, %0, %2", *use]
        self.check_scalar_pairs({
            "funnel": (expanded, folded, "PROVED"),
            "swapped": (expanded, swapped, "REFUTED"),
        })

    def test_shift_folds(self):
        from flag_cases import shift_folds

        pairs = shift_folds()
        for op, mask, expected in (("OR", -1073741821, "PROVED"), ("AND", 1073741820, "REFUTED")):
            old = f"%a = G_USHLSAT %x, #2\n%b = G_{op} %a, #{mask}\n%r = G_USHLSAT %b, #2"
            new = f"%a = G_USHLSAT %x, #4\n%b = G_USHLSAT #{mask}, #2\n%r = G_{op} %a, %b"
            pairs["masked_" + op] = fx.block(old, "%r", 1), fx.block(new, "%r", 1), expected
        rows = self.check_scalar_pairs(pairs)
        self.assertEqual(rows["masked_AND"]["witness"], [[1 << 28], [[0, 0xfffffff0]]])

    def test_introduced_choices(self):
        def shifted(n):
            return ["%0:_(s64) = COPY $vgpr0_vgpr1", f"%1:_(s32) = G_CONSTANT i32 {n}",
                    "%2:_(s64) = G_SHL %0, %1(s32)", "$vgpr0_vgpr1 = COPY %2(s64)"]

        arbitrary = ["liveins: $vgpr0_vgpr1", "%0:_(s64) = G_IMPLICIT_DEF",
                     "$vgpr0_vgpr1 = COPY %0(s64)"]
        rows = self.check_scalar_pairs({
            "over": (shifted(65), arbitrary, "PROVED"),
            "width": (shifted(64), arbitrary, "PROVED"),
            "defined": (shifted(63), arbitrary, "REFUTED"),
        })
        self.assertEqual([end[2] for end in rows["defined"]["witness"][1]], [[0], [1]])

    def test_vector_insert(self):
        ty = "<2 x s32>"
        live = [f"%0:_({ty}) = COPY $vgpr0_vgpr1", "%1:_(s32) = COPY $vgpr2"]
        output = f"$vgpr3_vgpr4 = COPY %4({ty})"

        def insert(n):
            return [*live, f"%2:_(s32) = G_CONSTANT i32 {n}",
                    f"%4:_({ty}) = G_INSERT_VECTOR_ELT %0, %1(s32), %2(s32)", output]

        build = [*live, "%2:_(s32), %3:_(s32) = G_UNMERGE_VALUES %0",
                 f"%4:_({ty}) = G_BUILD_VECTOR %2(s32), %1(s32)", output]
        undef = [f"%0:_({ty}) = G_IMPLICIT_DEF", "%1:_(s32) = G_CONSTANT i32 7",
                 "%2:_(s32) = G_CONSTANT i32 0", "%3:_(s32) = G_CONSTANT i32 1",
                 f"%5:_({ty}) = G_INSERT_VECTOR_ELT %0, %1(s32), %2(s32)",
                 f"%4:_({ty}) = G_INSERT_VECTOR_ELT %5, %1(s32), %3(s32)", output]
        splat = [undef[1], f"%4:_({ty}) = G_SPLAT_VECTOR %1(s32)", output]
        self.check_scalar_pairs({
            "preserve_low": (insert(1), build, "PROVED"),
            "different_lane": (insert(0), build, "REFUTED"),
            "past_end": (insert(2), build, "PROVED"),
            "new_poison": (build, insert(2), "REFUTED"),
            "fill_both": (undef, splat, "PROVED"),
        })

    def test_resolved_extensions(self):
        source = ["%0:_(s32) = COPY $vgpr0", "%1:_(s64) = G_ANYEXT %0",
                  "%2:_(s32), %3:_(s32) = G_UNMERGE_VALUES %1",
                  "$vgpr0 = COPY %2", "$vgpr1 = COPY %3", RETURN + ", implicit $vgpr1"]
        target = [source[0], "%1:_(s32) = G_CONSTANT i32 0",
                  "$vgpr0 = COPY %0", "$vgpr1 = COPY %1", source[-1]]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for name, a, b in (("before", source, target), ("after", target, source)):
                (root / f"{name}.mir").write_text(fx.module({"resolve": a, "introduce": b}))
            trial = gmir("diff", root / "before.mir", root / "after.mir",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stdout + trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(rows["resolve"]["forwardStatus"], "PROVED", rows)
            self.assertEqual(rows["introduce"]["reverse"]["status"], "PROVED", rows)
            for name in ("resolve", "introduce"):
                self.assertEqual(rows[name]["status"], "REFUTED", rows[name])
                self.assertEqual(rows[name]["composition"], "choice-extension")
            for bad in (rows["resolve"]["reverse"], rows["introduce"]):
                self.assertEqual(bad["conclusion"], "counterexample")
                self.assertEqual(bad["scope"], "Function")
                self.assertEqual([end[2] for end in bad["witness"][1]], [[0, 0], [0, 1]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")

    def test_choice_outputs(self):
        prefix = ["%0:_(s32) = COPY $vgpr0", "%1:_(s32) = G_CONSTANT i32 0",
                  "%2:_(s32) = G_ADD %0, %1"]
        split = ["%3:_(s64) = G_ANYEXT %2", "%4:_(s32), %5:_(s32) = G_UNMERGE_VALUES %3",
                 "$vgpr0 = COPY %4", "$vgpr1 = COPY %5", RETURN + ", implicit $vgpr1"]
        freeze = ["%3:_(s32) = G_FREEZE %2", "%4:_(s1) = samesign G_ICMP intpred(ult), %3, %2",
                  "%5:_(s32) = G_ZEXT %4", "$vgpr0 = COPY %5", RETURN]
        shorter = [*prefix[:1], "%2:_(s32) = COPY %0"]
        crossed = split[:2] + ["$vgpr0 = COPY %5", "$vgpr1 = COPY %4", split[-1]]
        jump = "S_SETPC_B64_return undef $sgpr30_sgpr31, implicit $vgpr0, implicit $vgpr1"
        old_pc = prefix + split[:-1] + [jump]
        new_pc = shorter + split[:-1] + [jump]
        pairs = {
            "indirect": (old_pc, new_pc),
            "defined_pc": (old_pc, new_pc[:-1] + [jump.replace("undef ", "")]),
            "changed_pc": (old_pc, new_pc[:-1] + [jump.replace("30_sgpr31", "28_sgpr29")]),
            "missing_value": (old_pc, new_pc[:-1] + [jump.split(", implicit $vgpr1")[0]]),
            "extend": (prefix + split, shorter + split),
            "frozen": (prefix + freeze, shorter + freeze),
            "crossed": (prefix + split, shorter + crossed),
            "extra_choice": (prefix + split, shorter + ["%6:_(s32) = G_FREEZE %2"] +
                             [split[0].replace("%2", "%6"), *split[1:]]),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 6, trial.stdout + trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            for name in ("extend", "frozen", "indirect"):
                self.assertEqual(rows[name]["status"], "PROVED", rows[name])
                self.assertEqual(rows[name]["composition"], "choice-lockstep")
                self.assertEqual(rows[name]["theorem"], "programVerified")
            for name in ("defined_pc", "changed_pc", "missing_value"):
                self.assertEqual(rows[name]["status"], "UNSUPPORTED", rows[name])
            pc = json.loads((out / f"binding-{rows['indirect']['index']}.json").read_text())
            for program in pc["effects"]:
                self.assertEqual(program["undefPC"], "SGPR30_SGPR31")
                self.assertEqual(program["observations"][-1], [64, 1048576 + 255])
                self.assertEqual(len(program["observations"]), 3)
            self.assertEqual(rows["crossed"]["status"], "UNSUPPORTED", rows["crossed"])
            self.assertEqual(rows["crossed"]["reason"], "unresolved effect")
            # An inserted freeze has a claim. The proof of this one does not close.
            self.assertEqual(rows["extra_choice"]["status"], "UNKNOWN", rows["extra_choice"])
            self.assertEqual(rows["extra_choice"]["composition"], "choice-freeze")
            self.assertEqual(rows["extra_choice"]["reason"], "kernel did not discharge the complete claim")
            binding = out / f"binding-{rows['extend']['index']}.json"
            task = json.loads(binding.read_text())
            for program in task["effects"]:
                self.assertEqual(program["observations"], [[32, 1048576], [32, 1048578]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            task["effects"][1]["observations"].reverse()
            binding.write_text(json.dumps(task, sort_keys=True, separators=(",", ":")) + "\n")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(replay.returncode, 0)

    def test_division_execution_conditions(self):
        plain = "%r = G_ADD %x, #1"
        quotient = "%r = G_UDIV %x, %y"
        pairs = {
            "dead_divisor": (plain, "%u = G_UDIV %x, %y\n" + plain, "REFUTED", "PROVED"),
            "dead_signed": (plain, "%u = G_SREM %x, #-1\n" + plain, "REFUTED", "PROVED"),
            "safe_constant": (plain, "%u = G_SDIV %x, #7\n" + plain, "PROVED", "PROVED"),
            "two_traps": ("%a = G_UREM %x, %y\n" + plain,
                          "%a = G_UREM %x, %y\n%b = G_UDIV %y, %x\n" + plain, "REFUTED", "PROVED"),
            "exact_result": (quotient, "%r = exact G_UDIV %x, %y", "REFUTED", "PROVED"),
            "power": ("%d = G_SHL #8, %y\n%r = G_UDIV %x, %d",
                      "%a = G_ADD %y, #3\n%r = G_LSHR %x, %a", "PROVED", "REFUTED"),
            "exact_power": ("%d = G_SHL #8, %y\n%r = exact G_UDIV %x, %d",
                            "%a = G_ADD %y, #3\n%r = exact G_LSHR %x, %a", "PROVED", "REFUTED"),
            "right_power": ("%d = G_LSHR #4096, %y\n%r = G_UREM %x, %d",
                            "%d = G_LSHR #4096, %y\n%m = G_ADD %d, #-1\n%r = G_AND %x, %m",
                            "PROVED", "REFUTED"),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: fx.block(pair[k], "%r") for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--strict-ci",
                         "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name, (_, _, forward, reverse) in pairs.items():
                row = rows[name]
                self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), (forward, reverse), row)
                for result in (row, row["reverse"]):
                    self.assertEqual(result["theorem"], "programVerified")
                    self.assertEqual(result["scope"], "Function")
            for name in ("dead_divisor", "dead_signed", "two_traps"):
                self.assertEqual(rows[name]["ends"], {"old": "returns", "new": "undefined"})
            self.assertEqual(rows["dead_signed"]["witness"][0][0], 1 << 31)
            self.assertEqual(rows["exact_result"]["ends"], {"old": "returns", "new": "returns"})
            self.assertEqual(rows["power"]["reverse"]["ends"], {"old": "returns", "new": "undefined"})
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            path = out / f"binding-{rows['two_traps']['index']}.json"
            task = json.loads(path.read_text())
            task["reverseDag"]["outputs"].pop()
            path.write_text(json.dumps(task, sort_keys=True, separators=(",", ":")) + "\n")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(replay.returncode, 0)

    def test_integer_assertions(self):
        pairs = {}
        for kind, amount, use in (("SEXT", 8, "G_SEXT_INREG %a, 8"),
                                  ("ZEXT", 8, "G_AND %a, #255"),
                                  ("ALIGN", 16, "G_AND %a, #-16")):
            promise = f"%a = G_ASSERT_{kind} %x, {amount}"
            pairs[f"fold_{kind}"] = (fx.block(f"{promise}\n%r = {use}", "%r", entry=1),
                                     fx.block(promise, "%a", entry=1))
            pairs[f"added_{kind}"] = (fx.block("", "%x", entry=1), fx.block(promise, "%a", entry=1))
        # The source stays defined even when the unused assertion fails.
        pairs["unused"] = (fx.block("%a = G_ASSERT_ZEXT %x, 8", "%x", entry=1),
                           fx.block("%r = G_AND %x, #255", "%r", entry=1))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--strict-ci",
                         "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name, row in rows.items():
                expected = "PROVED" if name.startswith("fold_") else "REFUTED"
                self.assertEqual(row["forwardStatus"], expected, row)
                self.assertEqual(row["reverse"]["status"], "REFUTED" if name == "unused" else "PROVED", row)
                for result in (row, row["reverse"]):
                    self.assertEqual(result["scope"], "Function")
                    self.assertEqual(result["theorem"], "programVerified")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")

    def test_load_address_spaces(self):
        import load_cases
        import memory_cases

        spaces = {"flat": (0, 64, 0), "local": (3, 32, 3),
                  "constant": (4, 64, 0), "private": (5, 32, 5)}
        cases = load_cases.build()
        pairs = {f"space_{name}{suffix}": info for name, info in spaces.items()
                 for suffix in ("", "_wrong")}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(memory_cases.module({n: cases[n][k] for n in pairs}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name, (space, width, store) in pairs.items():
                row = rows[name]
                self.assertEqual(row["memory"]["spaces"], [space])
                if name == "space_private_wrong":
                    # b0bccf8e: the entry function did not write the byte, so a refutation needs a fact of the LLVM IR.
                    self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", UNWRITTEN))
                    continue
                self.assertEqual(row["status"], cases[name][2], row)
                self.assertEqual(row["scope"], "Function")
                binding = json.loads((out / f"binding-{row['index']}.json").read_text())
                self.assertEqual(binding["loadFormat"], "OrderedLoads/v2")
                for stream in binding["effects"]:
                    self.assertEqual(stream["loads"][0][6:], [space, width])
                claim = (out / row["claim"]).read_text()
                self.assertIn(f"place := .space {space}, aw := {width}", claim)
                if name.endswith("_wrong"):
                    self.assertEqual(row["ends"], {"old": "returns", "new": "returns"})
                    self.assertEqual(row["witness"][0][1][0], [[store, [1, [1, 1]]]])
                    self.assertEqual(row["witness"][1], [[4294967168], [128]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            request = out / f"binding-{rows['space_flat']['index']}.json"
            original = request.read_bytes()
            for slot, value in ((6, 1), (7, 32)):
                changed = json.loads(original)
                changed["effects"][1]["loads"][0][slot] = value
                request.write_text(json.dumps(changed))
                self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_load_choices(self):
        import load_cases
        import memory_cases

        cases = load_cases.build()
        names = ("fuse_any", "fuse_any_back", "range_min", "any_to_sign", "any_to_zero",
                 "zero_to_any", "sign_to_any", "any_shifts", "any_shifts_back",
                 "any_mask_more", "any_mask_more_back", "any_used_twice",
                 "any_one_bit", "any_wrong_low")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(memory_cases.module({n: cases[n][k] for n in names}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(names))
            for name in names:
                row = rows[name]
                self.assertEqual(row["status"], cases[name][2], row)
                self.assertEqual(row["scope"], "Function")
                claim = (out / row["claim"]).read_text()
                if name.startswith("fuse_any"):
                    self.assertIn("ChoicesSim.sameCode", claim)
                if name == "any_to_sign":
                    self.assertIn("Fix.extend true", claim)
                if name == "any_wrong_low":
                    self.assertIn("MemoryProgram.not_refinesOn_of_refutes", claim)
                    self.assertIn("beforeSites", claim)
                    self.assertEqual(row["witness"][1], [[0], [1]])
                if name == "any_one_bit":
                    self.assertIn(1024, row["witness"][0][1][1][1][0])
                    self.assertEqual(row["witness"][1], [[0], [1]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{rows['any_to_sign']['index']}.json"
            changed = json.loads(binding.read_bytes())
            self.assertEqual(changed.pop("loadFix"), "sign")
            binding.write_text(json.dumps(changed))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_one_sided_loads(self):
        import load_cases
        import memory_cases

        cases = load_cases.build()
        names = ("extending_unused", "extending_new", "any_extending_unused", "any_extending_new",
                 "range_compare", "range_compare_small", "range_shift", "range_shift_small",
                 "operand_volatile", "operand_volatile_new")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(memory_cases.module({n: cases[n][k] for n in names}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(names))
            for name, row in rows.items():
                if "volatile" in name:
                    self.assertEqual(row["status"], "UNSUPPORTED", row)
                    continue
                self.assertEqual(row["status"], cases[name][2], row)
                self.assertEqual(row["scope"], "Function")
                claim = (out / row["claim"]).read_text()
                if row["status"] == "PROVED":
                    self.assertIn("MemorySim.oldLoad", claim)
                    self.assertIn("InstsSim.hideInputs", claim)
                elif name.endswith("_new"):
                    self.assertEqual(row["ends"], {"old": "returns", "new": "undefined"})
                    # No permission holds. The byte and the choice have no effect.
                    byte = [[0, [0, 0]]]
                    self.assertEqual(row["witness"][0][1],
                                     [[], byte if name == "extending_new" else [byte, [[]]]])
                    self.assertIn("theorem targetEnding : MemoryProgram.traps contract afterP witness = targetTraps", claim)
                else:
                    self.assertEqual(row["ends"], {"old": "returns", "new": "returns"})
                    self.assertEqual(row["witness"][1], [[0], [1]] if "compare" in name else [[1], [0]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{rows['extending_new']['index']}.json"
            changed = json.loads(binding.read_bytes())
            changed["effects"][1].pop("loads")
            binding.write_text(json.dumps(changed))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_one_sided_loads_in_both_directions(self):
        """A load that one side adds gives an answer in each direction, and it does not stop the other functions."""
        import load_cases
        import memory_cases

        cases = load_cases.build()
        # Name: the forward status and the status of the other direction. None: no claim for the pair.
        expected = {**dict.fromkeys(("whole_new", "extending_new", "any_extending_new"), ("REFUTED", "PROVED")),
                    **dict.fromkeys(("whole_unused", "any_extending_unused"), ("PROVED", "REFUTED")),
                    **dict.fromkeys(("repeat_dead", "repeat_unused", "repeat_sum"), ("PROVED", "PROVED")),
                    "repeat_sum_wrong": ("REFUTED", "REFUTED"), "operand_volatile_new": None, "operand_atomic_new": None,
                    "narrow_read_zero": ("PROVED", "PROVED")}
        cases["narrow_read_zero"] = cases["fuse_zero"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(memory_cases.module({n: cases[n][k] for n in expected}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(expected))
            for name, status in expected.items():
                row = rows[name]
                if status is None:
                    self.assertIn(row["status"], ("UNKNOWN", "UNSUPPORTED"), row)
                    self.assertTrue(row["reason"], row)
                    continue
                self.assertEqual((row.get("forwardStatus", row["status"]), row["reverse"]["status"]), status, row)
            for name in ("whole_new", "extending_new", "any_extending_new"):
                self.assertEqual(rows[name]["ends"], {"old": "returns", "new": "undefined"})
                self.assertIn("InstsSim.hideInputs", (out / rows[name]["reverse"]["claim"]).read_text())
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")

    def test_repeated_loads(self):
        import load_cases
        import memory_cases

        cases = load_cases.build()
        names = ("repeat_zero", "repeat_mixed", "repeat_any", "repeat_any_split",
                 "repeat_any_split_wide", "repeat_zero_split", "repeat_zero_split_wide", "repeat_volatile")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(memory_cases.module({n: cases[n][k] for n in names}))
            trial = gmir("diff", root / "before.mir", root / "after.mir",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(names))
            for name in ("repeat_zero", "repeat_mixed"):
                row = rows[name]
                self.assertEqual(row["forwardStatus"], "PROVED", row)
                self.assertEqual(row["reverse"]["status"], "PROVED", row)
                self.assertIn("MemorySim.oldLoad", (out / row["claim"]).read_text())
                self.assertIn("MemorySim.newLoad", (out / row["reverse"]["claim"]).read_text())
            for name in ("repeat_any", "repeat_any_split", "repeat_any_split_wide"):
                row = rows[name]
                merged, split = (row, row["reverse"]) if name == "repeat_any" else (row["reverse"], row)
                self.assertEqual(merged.get("forwardStatus", merged["status"]), "PROVED", row)
                self.assertEqual(split.get("forwardStatus", split["status"]), "UNKNOWN", row)
                self.assertIn("each LLVM reading", split["reason"])
                self.assertNotIn("witness", split)
            for name in ("repeat_zero_split", "repeat_zero_split_wide"):
                split = rows[name]
                self.assertEqual(split["forwardStatus"], "REFUTED", split)
                self.assertEqual(split["scope"], "Function")
                self.assertEqual(split["ends"], {"old": "returns", "new": "returns"})
                self.assertEqual(split["witness"][1],
                                 [[0], [0xff00 if name == "repeat_zero_split" else 0xffffff00]])
                self.assertIn("MemoryProgram.not_refinesOn_through", (out / split["claim"]).read_text())
            self.assertEqual(rows["repeat_volatile"]["status"], "UNSUPPORTED")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{rows['repeat_zero_split_wide']['index']}.json"
            changed = json.loads(binding.read_bytes())
            loads = changed["effects"][1]["loads"]
            self.assertNotEqual(loads[0][2], loads[1][2])
            loads[1][2] = loads[0][2]
            binding.write_text(json.dumps(changed))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_intervening_stores(self):
        import load_cases
        import memory_cases

        cases = load_cases.build()
        names = ("narrow_read_store", "range_after_store", "range_other_load",
                 "repeat_store_local", "repeat_store_other", "payload")
        # The returned byte is identical. Only the write distinguishes the executions.
        cases["payload"] = tuple(load_cases.lines(
            f"%d = add i32 %x, %y\n%r = zload i32 s8 %p\nstore i32 %{reg}, %p")
            for reg in ("x", "y")) + ("REFUTED",)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(memory_cases.module({n: cases[n][k] for n in names}))
            trial = gmir("diff", root / "before.mir", root / "after.mir",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(names))
            for name, row in rows.items():
                self.assertEqual(row["forwardStatus"], cases[name][2], row)
                self.assertEqual(row["reverse"]["status"], cases[name][2], row)
                for direction in (row, row["reverse"]):
                    self.assertEqual(direction["scope"], "Function")
                    if direction["status"] == "PROVED":
                        claim = (out / direction["claim"]).read_text()
                        self.assertIn("MemorySim.store", claim)
                    else:
                        self.assertEqual(direction["ends"], {"old": "returns", "new": "returns"})
                evidence = out / f"binding-{row['index']}.json"
                binding = json.loads(evidence.read_bytes())
                self.assertEqual(binding["loadFormat"], "OrderedAccesses/v1")
                left, right = binding["effects"]
                self.assertEqual(left["store"][4], 1)
                self.assertEqual(right["store"][4], 0 if name == "narrow_read_store" else 1)
            self.assertEqual(rows["repeat_store_local"]["memory"]["spaces"], [1, 3])
            for name in ("narrow_read_store", "repeat_store_other", "range_other_load"):
                values = [[0], [1]] if name == "range_other_load" else [[1], [0]]
                self.assertEqual(rows[name]["witness"][1], values)
                self.assertEqual(rows[name]["reverse"]["witness"][1], values[::-1])
            for row, change in ((rows["payload"], [0, 1]), (rows["payload"]["reverse"], [1, 0])):
                self.assertEqual(row["witness"][1], [[0], [0]])
                self.assertIn([[0, 4], change], row["witness"][0][1][1][1])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            evidence = out / f"binding-{rows['narrow_read_store']['index']}.json"
            changed = json.loads(evidence.read_bytes())
            changed["effects"][1]["store"][4] = 1
            evidence.write_text(json.dumps(changed))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_merge_loaded_words(self):
        ptr = "%0:_(p1) = COPY $vgpr0_vgpr1"
        out = "$vgpr0_vgpr1_vgpr2_vgpr3 = COPY "
        mem = "%0(p1) :: (load (i64), addrspace 1)"

        def extended(op):
            return [ptr, f"%1:_(i128) = {op} {mem}", out + "%1(i128)"]

        def merged(shift):
            high = (["%2:_(i32) = G_CONSTANT i32 63", "%3:_(i64) = G_ASHR %1, %2(i32)"]
                    if shift else ["%3:_(i64) = G_CONSTANT i64 0"])
            return [ptr, f"%1:_(i64) = G_LOAD {mem}", *high,
                    "%4:_(i128) = G_MERGE_VALUES %1(i64), %3(i64)", out + "%4(i128)"]

        def address(value):
            return ["%0:_(i32) = COPY $vgpr0", f"%1:_(i32) = G_CONSTANT i32 {value}",
                    "%2:_(p1) = G_MERGE_VALUES %0(i32), %1(i32)",
                    "%3:_(i32) = G_LOAD %2(p1) :: (load (i32), addrspace 1)", "$vgpr2 = COPY %3(i32)"]

        pairs = {"sign": (extended("G_SEXTLOAD"), merged(True)),
                 "zero": (extended("G_ZEXTLOAD"), merged(False)),
                 "wrong_high": (extended("G_SEXTLOAD"), merged(False)),
                 "address": (address(0), address(1))}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            evidence = root / "proof"
            paths = [root / name for name in ("before.mir", "after.mir")]
            for k, path in enumerate(paths):
                path.write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            run = gmir("diff", *paths, "--strict-ci", "--output", evidence, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name in ("sign", "zero", "wrong_high"):
                row = rows[name]
                status = "REFUTED" if name == "wrong_high" else "PROVED"
                self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), (status, status), row)
                self.assertEqual(row["scope"], "Function")
                binding = json.loads((evidence / f"binding-{row['index']}.json").read_bytes())
                old, new = binding["effects"]
                self.assertEqual(old["loads"], new["loads"])
                self.assertEqual(new["insts"][-2][3], "G_MERGE_VALUES")
                self.assertEqual(new["width"], 128)
            (old,), (new,) = rows["wrong_high"]["witness"][1]
            self.assertEqual(new, 1 << 63)
            self.assertEqual(old, str((1 << 128) - (1 << 63)))
            self.assertEqual(rows["wrong_high"]["reverse"]["witness"][1], [[new], [old]])
            self.assertEqual(rows["address"]["status"], "UNSUPPORTED")
            self.assertEqual(rows["address"]["reason"], "load address requires two entry words")
            replay = gmir("replay", "--strict", "--evidence", evidence, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            report = evidence / "report.json"
            self.assertIn(old, report.read_text())
            report.write_text(report.read_text().replace(old, str(int(old) + 1)))
            rejected = gmir("replay", "--strict", "--evidence", evidence, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("mismatched report.json", rejected.stderr)

    def test_padded_loads(self):
        def load(bits, promoted=False, opcode="G_SEXTLOAD"):
            width = (bits + 7) // 8 * 8 if promoted else bits
            op = "G_LOAD" if promoted else opcode
            body = ["%0:_(p1) = COPY $vgpr0_vgpr1",
                    f"%1:_(i32) = {op} %0(p1) :: (load (s{width}), addrspace 1)"]
            if promoted:
                check = "G_SEXT_INREG" if opcode == "G_SEXTLOAD" else "G_ASSERT_ZEXT"
                body.append(f"%2:_(i32) = {check} %1, {bits}")
            return body + ["$vgpr2 = COPY " + ("%2" if promoted else "%1") + "(i32)"]

        widths = (1, 7, 30, 31)
        pairs = {f"s{bits}": (load(bits), load(bits, True)) for bits in widths}
        pairs["wrong_sign"] = load(7), load(8)
        pairs["padded_zero"] = load(7, opcode="G_ZEXTLOAD"), load(8, opcode="G_ZEXTLOAD")
        pairs["padded_plain"] = load(7, opcode="G_LOAD"), load(7, opcode="G_ZEXTLOAD")
        for bits in (7, 30):
            pairs[f"assert{bits}"] = load(bits, opcode="G_ZEXTLOAD"), load(bits, True, "G_ZEXTLOAD")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for bits in widths:
                row = rows[f"s{bits}"]
                self.assertEqual(row["forwardStatus"], "PROVED", row)
                reverse = row["reverse"]
                self.assertEqual(reverse["status"], "REFUTED", row)
                self.assertEqual(reverse["witness"][1], [[0], [None]])
                cells = reverse["witness"][0][1][1]
                base = 1 if bits < 8 else 4
                self.assertEqual(cells[-1], [0, [base + bits // 8, 1 << (bits % 8)]])
                self.assertEqual(row["scope"], "Function")
                binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
                src, dst = binding["effects"]
                self.assertEqual(src["loads"], dst["loads"])
                storage = 8 if bits < 8 else 32
                self.assertEqual(src["loads"][0][3], storage)
                self.assertEqual(src["insts"][1][1:4], [storage, 1, f"G_ASSERT_ZEXT:{bits}"])
                self.assertEqual(src["insts"][2][1:4], [bits, 2, "G_TRUNC"])
                self.assertEqual(binding["dag"]["nodes"][2][0], "require")
            bad = rows["wrong_sign"]
            self.assertEqual(bad["forwardStatus"], "REFUTED", bad)
            self.assertEqual(bad["witness"][1], [[4294967232], [64]])
            for name, values in (("padded_zero", [[128], [None]]), ("padded_plain", [[0], [128]])):
                self.assertEqual(rows[name]["forwardStatus"], "PROVED", rows[name])
                self.assertEqual(rows[name]["reverse"]["witness"][1], values)
            # A widened byte read can choose a nonzero high bit and poison the assertion.
            self.assertEqual(rows["assert7"]["forwardStatus"], "REFUTED", rows["assert7"])
            self.assertEqual(rows["assert7"]["witness"][1], [[0], [None]])
            self.assertEqual(rows["assert30"]["status"], "PROVED", rows["assert30"])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            evidence = out / f"binding-{rows['s7']['index']}.json"
            changed = json.loads(evidence.read_bytes())
            changed["effects"][0]["insts"][1][3] = "G_ASSERT_ZEXT:6"
            evidence.write_text(json.dumps(changed))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_ordered_loads(self):
        ptr = "%0:_(p1) = COPY $vgpr0_vgpr1"

        def scalar(op, mem="load (i8)", extra=False):
            code = [ptr, f"%1:_(i32) = {op} %0(p1) :: ({mem}, addrspace 1)"]
            if extra:
                code.append("%2:_(i32) = G_SEXT_INREG %1, 8")
            return code + ["$vgpr2 = COPY " + ("%2" if extra else "%1") + "(i32)"]

        def vector(extra, access="load"):
            code = [ptr, f"%1:_(<2 x i8>) = G_LOAD %0(p1) :: ({access} (<2 x i8>), addrspace 1)",
                    "%2:_(<2 x i32>) = G_SEXT %1(<2 x i8>)"]
            if extra:
                code.append("%3:_(<2 x i32>) = G_SEXT_INREG %2, 8")
            return code + ["$vgpr2_vgpr3 = COPY " + ("%3" if extra else "%2") + "(<2 x i32>)"]

        def masked(mask, access="load"):
            return [ptr, f"%1:_(i32) = G_LOAD %0(p1) :: ({access} (i32), align 4, addrspace 1)",
                    f"%2:_(i32) = G_CONSTANT i32 {mask}", "%3:_(i32) = G_AND %1, %2",
                    "$vgpr2 = COPY %3(i32)"]

        byte = scalar("G_ZEXTLOAD", "load (i8), align 4")
        signed = scalar("G_SEXTLOAD")
        volatile = scalar("G_SEXTLOAD", "volatile load (i8)")
        twice = [*volatile[:-1], "%3:_(i32) = G_SEXTLOAD %0(p1) :: (volatile load (i8), addrspace 1)",
                 volatile[-1]]
        pairs = {
            "offset": (scalar("G_ZEXTLOAD", "load (i8) from unknown-address + 4, align 4"),
                       [ptr, "%1:_(i8) = G_LOAD %0(p1) :: (load (i8) from unknown-address - 4, align 4, addrspace 1)",
                        "%2:_(i32) = G_ZEXT %1(i8)", "$vgpr2 = COPY %2(i32)"]),
            "offset_alignment": (scalar("G_ZEXTLOAD", "load (i8) from unknown-address + 2, basealign 8"), byte),
            "narrow": (masked(255), byte),
            "wrong_mask": (masked(127), byte),
            "narrow_volatile": (masked(255, "volatile load"),
                                scalar("G_ZEXTLOAD", "volatile load (i8), align 4")),
            "narrow_aligned": (masked(255), scalar("G_ZEXTLOAD", "load (i8), align 8")),
            "choose_zero": (scalar("G_LOAD"), scalar("G_ZEXTLOAD")),
            "choose_volatile": (scalar("G_LOAD", "volatile load (i8)"),
                                scalar("G_ZEXTLOAD", "volatile load (i8)")),
            "introduced_choice": (scalar("G_ZEXTLOAD"), scalar("G_LOAD")),
            "sign_after_choice": (signed, scalar("G_LOAD", extra=True)),
            "volatile_sign_after_choice": (volatile, scalar("G_LOAD", "volatile load (i8)", extra=True)),
            "both_choices": (scalar("G_LOAD", extra=True),
                             [*scalar("G_LOAD", extra=True)[:-1], "%3:_(i32) = G_SEXT_INREG %2, 8",
                              "$vgpr2 = COPY %3(i32)"]),
            "second_output": (signed + ["$vgpr3 = COPY %1(i32)"],
                              scalar("G_LOAD", extra=True) + ["$vgpr3 = COPY %1(i32)"]),
            "redundant": (scalar("G_SEXTLOAD", extra=True), signed),
            "wrong_extension": (signed, scalar("G_ZEXTLOAD")),
            "two_lanes": (vector(True), vector(False)),
            "volatile_read": (signed, volatile),
            "volatile_vector": (vector(True, "volatile load"), vector(False, "volatile load")),
            "volatile_wrong": (volatile, scalar("G_ZEXTLOAD", "volatile load (i8)")),
            "volatile_twice": (twice, volatile),
            "volatile_aligned": (volatile, scalar("G_SEXTLOAD", "volatile load (i8), align 4")),
            "wider_read": (signed, scalar("G_SEXTLOAD", "load (i16)")),
            "more_aligned": (signed, scalar("G_SEXTLOAD", "load (i8), align 4")),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            for name in ("choose_zero", "choose_volatile"):
                row = rows[name]
                self.assertEqual(row["forwardStatus"], "PROVED", row)
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["reverse"]["status"], "REFUTED", row)
                self.assertEqual(row["status"], "REFUTED")
                claim = (out / row["claim"]).read_text()
                self.assertIn(".anyext 8 32", claim)
                self.assertIn("ChoicesSim.fixed", claim)
            narrow = rows["narrow"]
            self.assertEqual(narrow["forwardStatus"], "PROVED", narrow)
            self.assertEqual(narrow["scope"], "Function")
            self.assertIn("MemorySim.narrow", (out / narrow["claim"]).read_text())
            # The other direction makes the load wider inside its aligned block, which AMDGPU permits.
            self.assertEqual(narrow["status"], "UNKNOWN")
            self.assertEqual(narrow["reverse"]["status"], "UNKNOWN")
            self.assertIn("can read the aligned block of a load", narrow["reverse"]["reason"])
            self.assertNotIn("witness", narrow["reverse"])
            for bad in (rows["wider_read"], rows["more_aligned"], rows["narrow_aligned"]):
                self.assertEqual(bad.get("forwardStatus", bad["status"]), "REFUTED", bad)
                self.assertEqual(bad["scope"], "Function")
                self.assertEqual(bad["ends"], {"old": "returns", "new": "undefined"})
                self.assertEqual(bad["witness"][1][1], [])
                self.assertIn("theorem targetEnding", (out / bad["claim"]).read_text())
            self.assertEqual(rows["more_aligned"]["witness"][0][1][0], [[0, [1, [1, 1]]]])
            self.assertEqual(rows["narrow_aligned"]["witness"][0][1][0], [[0, [4, [4, 1]]]])
            self.assertEqual(rows["more_aligned"]["reverse"]["status"], "PROVED")
            wrong = rows["wrong_mask"]
            self.assertEqual(wrong["forwardStatus"], "REFUTED", wrong)
            self.assertEqual(wrong["ends"], {"old": "returns", "new": "returns"})
            self.assertEqual(wrong["witness"][1], [[0], [128]])
            self.assertEqual(rows["narrow_volatile"]["status"], "UNSUPPORTED")
            introduced = rows["introduced_choice"]
            self.assertEqual(introduced["reverse"]["status"], "PROVED", introduced)
            for bad in (introduced, rows["choose_zero"]["reverse"], rows["choose_volatile"]["reverse"]):
                self.assertEqual(bad.get("forwardStatus", bad["status"]), "REFUTED", bad)
                self.assertEqual(bad["scope"], "Function")
                self.assertEqual(bad["ends"], {"old": "returns", "new": "returns"})
                self.assertEqual(bad["witness"][1], [[0], [256]])
                self.assertRegex((out / bad["claim"]).read_text(), r"follow (witness\.coins|picks) ")
            for name in ("sign_after_choice", "volatile_sign_after_choice", "both_choices"):
                row = rows[name]
                self.assertEqual(row["status"], "PROVED", row)
                self.assertEqual(row["reverse"]["status"], "PROVED", row)
                self.assertEqual(row["scope"], "Function")
                self.assertIn("ChoicesSim.readResults", (out / row["claim"]).read_text())
            second = rows["second_output"]
            self.assertEqual(second["forwardStatus"], "REFUTED", second)
            self.assertEqual(second["witness"][1], [[0, 0], [0, 256]])
            alignment = rows["offset_alignment"]
            self.assertEqual(alignment["forwardStatus"], "REFUTED", alignment)
            self.assertEqual(alignment["ends"], {"old": "returns", "new": "undefined"})
            self.assertEqual(alignment["witness"][0][1][0], [[0, [2, [1, 1]]]])
            self.assertEqual(alignment["reverse"]["status"], "PROVED")
            for name in ("redundant", "two_lanes", "offset"):
                row = rows[name]
                self.assertEqual(row["status"], "PROVED", row)
                self.assertEqual(row["reverse"]["status"], "PROVED")
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["memory"]["model"], "sequential")
            bad = rows["wrong_extension"]
            self.assertEqual(bad["status"], "REFUTED", bad)
            self.assertEqual(bad["ends"], {"old": "returns", "new": "returns"})
            self.assertEqual(bad["witness"][1], [[4294967168], [128]])
            self.assertEqual(bad["reverse"]["witness"][1], [[128], [4294967168]])
            event = rows["volatile_vector"]
            self.assertEqual(event["status"], "PROVED", event)
            self.assertEqual(event["reverse"]["status"], "PROVED")
            self.assertEqual(event["memory"]["model"], "volatile-read")
            self.assertEqual(event["scope"], "Function")
            wrong = rows["volatile_wrong"]
            self.assertEqual(wrong["status"], "REFUTED", wrong)
            self.assertEqual(wrong["ends"], {"old": "returns", "new": "returns"})
            self.assertEqual(wrong["witness"], [[[1, [1, [8, 1]]], [128]], [[4294967168], [128]]])
            self.assertEqual(wrong["reverse"]["witness"][1], [[128], [4294967168]])
            for name in ("volatile_read", "volatile_twice", "volatile_aligned"):
                self.assertEqual(rows[name]["status"], "UNSUPPORTED", rows[name])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            request = out / f"binding-{rows['narrow']['index']}.json"
            original = request.read_bytes()
            changed = json.loads(original)
            self.assertEqual([side["loads"][0][3] for side in changed["effects"]], [32, 8])
            changed["effects"][1]["loads"][0][3] = 32
            request.write_text(json.dumps(changed))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)
            request.write_bytes(original)
            request = out / f"binding-{event['index']}.json"
            original = request.read_bytes()
            changed = json.loads(original)
            for stream in changed["effects"]:
                self.assertEqual(stream["loads"][0].pop(), "volatile")
            request.write_text(json.dumps(changed))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)
            request.write_bytes(original)
            binding = out / f"binding-{rows['two_lanes']['index']}.json"
            task = json.loads(binding.read_text())
            for stream in task["effects"]:
                stream["loads"][0][4] = 1
            binding.write_text(json.dumps(task))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_intrinsic_context(self):
        def lane(selector=None, mask=True, local=False):
            code = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $sgpr0",
                    "%2:_(i32) = COPY $sgpr1", "%3:_(i32) = G_CONSTANT i32 255",
                    "%4:_(i32) = G_AND %0, %3"]
            op = "readfirstlane" if selector is None else "readlane"
            index = "" if selector is None else f", %{selector}(i32)"
            code.append(f"%5:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.{op}), %4(i32){index}")
            if mask:
                code.append("%6:_(i32) = G_AND %5, " + ("%0" if local else "%3"))
            return code + ["$sgpr3 = COPY " + ("%6" if mask else "%5") + "(i32)"]

        group = ["%0:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.groupstaticsize)",
                 "%1:_(i32) = G_CONSTANT i32 131071", "%2:_(i32) = G_AND %0, %1",
                 "$vgpr1 = COPY %2(i32)"]
        single = [group[0], "$vgpr1 = COPY %0(i32)"]
        pairs = {
            "group": (group, single),
            "wrong_size": (single, ["%0:_(i32) = G_CONSTANT i32 1", single[-1]]),
            "first": (lane(), lane(mask=False)),
            "indexed": (lane(1), lane(1, False)),
            "wrong_lane_value": (lane(1), [s.replace("G_CONSTANT i32 255", "G_CONSTANT i32 0")
                                           for s in lane(1, False)]),
            "local_virtual": (lane()[:-1] + ["S_ENDPGM 0, implicit %6(i32)"],
                              lane(mask=False)[:-1] + ["S_ENDPGM 0, implicit %0(i32)"]),
            "different_index": (lane(1), lane(2, False)),
            "different_read": (lane(), lane(1, False)),
            "divergent": (lane(0), lane(0, False)),
            "local_use": (lane(local=True), lane(mask=False)),
            "local_write": (lane(), lane(mask=False)[:-1] + ["$sgpr3 = COPY %0(i32)"]),
            "removed_read": (lane(), lane(mask=False)[:-2] + ["$sgpr3 = COPY %4(i32)"]),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stdout + trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            for name in ("group", "first", "indexed"):
                row = rows[name]
                self.assertEqual(row["status"], "PROVED", row)
                self.assertEqual(row["reverse"]["status"], "PROVED")
                self.assertEqual(row["theorem"], "programVerified")
            self.assertEqual(rows["first"]["wave"]["width"], 32)
            self.assertEqual(rows["first"]["wave"]["selectors"], [None])
            self.assertEqual(rows["indexed"]["wave"]["selectors"], [0])
            self.assertEqual(rows["wrong_size"]["status"], "REFUTED")
            self.assertEqual(rows["wrong_size"]["witness"][1], [[0, 1]])
            self.assertEqual(rows["group"]["ldsSize"], 0)
            bad = rows["wrong_lane_value"]
            self.assertEqual(bad["status"], "REFUTED", bad)
            self.assertEqual(bad["wave"]["witnessEntry"], "all active, replicated inputs")
            self.assertEqual(bad["witness"][1], [[1, 0]])
            for name in list(pairs)[5:]:
                self.assertEqual(rows[name]["status"], "UNSUPPORTED", rows[name])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{rows['indexed']['index']}.json"
            task = json.loads(binding.read_text())
            task["wave"]["selectors"] = [None]
            binding.write_text(json.dumps(task, sort_keys=True, separators=(",", ":")) + "\n")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(replay.returncode, 0)

    def test_workitem_x(self):
        live = "liveins: $vgpr31"
        read = "%3:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.x)"
        addr = [live, "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                "%2:_(p0) = G_MERGE_VALUES %0(i32), %1(i32)"]
        store = ["G_STORE %5(i32), %2(p0) :: (store (i32))", "SI_RETURN"]
        zero = [*addr, "%5:_(i32) = G_CONSTANT i32 0", *store]

        def shift(op, count):
            return [*addr, read, f"%4:_(i32) = G_CONSTANT i32 {count}",
                    f"%5:_(i32) = {op} %3, %4(i32)", *store]

        masked = ["%0:_(i32) = COPY $vgpr31", "%1:_(i32) = G_CONSTANT i32 1023",
                  "%2:_(i32) = G_AND %0, %1", "$vgpr1 = COPY %2(i32)"]
        direct = [live, read, "$vgpr1 = COPY %3(i32)"]
        pairs = {
            "ashr": (shift("G_ASHR", 10), zero),
            "lshr": (shift("G_LSHR", 10), zero),
            "wrong_count": (shift("G_LSHR", 9), zero),
            "same_word": (direct, masked),
            "missing": (direct[1:], masked),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()},
                                                  cpu="gfx600", features="", triple="amdgpu6.00"))
            run = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                       "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stdout + run.stderr)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            for name in ("ashr", "lshr", "same_word"):
                row = rows[name]
                self.assertEqual(row["status"], "PROVED", row)
                self.assertEqual(row["theorem"], "programVerified")
                self.assertEqual(row["workitemX"], {"reg": "VGPR31", "mask": 1023,
                                                    "max": 1023, "input": 0 if name == "same_word" else 2})
            for name in ("ashr", "lshr", "same_word", "wrong_count"):
                claim = (out / rows[name]["claim"]).read_text()
                self.assertIn("AMDGPUGMIR.workitem_steps", claim)
                self.assertIn("``expansion0", claim)
            self.assertEqual(rows["missing"]["status"], "UNSUPPORTED", rows["missing"])
            bad = rows["wrong_count"]
            self.assertEqual(bad["status"], "REFUTED", bad)
            self.assertEqual(bad["ends"], {"old": "returns", "new": "returns"})
            # The new side stores 0 and the old side stores 1. The address of the word is a choice of the search.
            self.assertEqual([change for _, change in bad["witness"][1]], [[1, 0], [0, 0], [0, 0], [0, 0]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{bad['index']}.json"
            task = json.loads(binding.read_text())
            task["workitemX"]["mask"] = 511
            binding.write_text(json.dumps(task, sort_keys=True, separators=(",", ":")) + "\n")
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_wide_stores(self):
        ptr = "%0:_(p1) = COPY $vgpr0_vgpr1"
        pair = "$vgpr2_vgpr3"
        quad = pair + "_vgpr4_vgpr5"

        def store(reg, ty, align=4):
            return f"G_STORE %{reg}({ty}), %0(p1) :: (store ({ty}), align {align}, addrspace 1)"

        def rebuild(swap):
            ty = "<2 x s32>"
            args = "%3(s32), %2(s32)" if swap else "%2(s32), %3(s32)"
            return [ptr, f"%1:_({ty}) = COPY {pair}",
                    "%2:_(s32), %3:_(s32) = G_UNMERGE_VALUES %1(<2 x s32>)",
                    f"%4:_({ty}) = G_BUILD_VECTOR {args}", store(4, ty), "S_ENDPGM 0"]

        def direct(ty, src):
            return [ptr, f"%1:_({ty}) = COPY {src}", store(1, ty), "S_ENDPGM 0"]

        def copied(ty, src):
            return [*direct(ty, src)[:2], f"%2:_({ty}) = COPY %1({ty})", store(2, ty), "S_ENDPGM 0"]

        def wide(value):
            return [ptr, f"%1:_(s128) = G_CONSTANT i128 {value}", store(1, "s128", 16)]

        lanes = direct("<2 x s32>", pair)
        pairs = {"rebuild": (lanes, rebuild(False)), "swap": (lanes, rebuild(True)),
                 "top_byte": (wide(0), wide(1 << 120)),
                 "volatile": (lanes, [*lanes[:2], lanes[2].replace("(store", "(volatile store"), lanes[3]])}
        for name, ty, src in (("doubleword", "s64", pair), ("quadword", "s128", quad),
                              ("vector", "<4 x s32>", quad)):
            pairs[name] = direct(ty, src), copied(ty, src)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            paths = [root / name for name in ("old.mir", "new.mir")]
            for k, path in enumerate(paths):
                path.write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            run = gmir("diff", *paths, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name in ("rebuild", "doubleword", "quadword", "vector"):
                row = rows[name]
                self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), ("PROVED", "PROVED"), row)
                self.assertEqual(row["scope"], "Function")
            for name, addr, values in (("swap", 4, [0, 1]), ("top_byte", 31, [0, 1])):
                row = rows[name]
                self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), ("REFUTED", "REFUTED"), row)
                self.assertEqual(row["ends"], {"old": "returns", "new": "returns"})
                self.assertIn([[0, addr], values], row["witness"][1])
                self.assertIn([[0, addr], values[::-1]], row["reverse"]["witness"][1])
            self.assertEqual(rows["volatile"]["status"], "UNSUPPORTED")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            path = out / f"binding-{rows['vector']['index']}.json"
            binding = json.loads(path.read_bytes())
            self.assertEqual(len(binding["dag"]["outputs"]), 5)
            write = binding["effects"][1]["insts"][-1]
            # The width of the address, and the number of lanes.
            self.assertEqual(write[7:], [64, 4])
            write[8] = 2
            path.write_text(json.dumps(binding))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_narrow_stores(self):
        ptr = "%0:_(p1) = COPY $vgpr0_vgpr1"
        arg = "%1:_(i32) = COPY $vgpr2"

        def store(reg, width, bits):
            return f"G_STORE %{reg}(s{width}), %0(p1) :: (store (s{bits}), addrspace 1)"

        def narrow(bits):
            return [ptr, arg, f"%2:_(s{bits}) = G_TRUNC %1(i32)", store(2, bits, bits)]

        def masked(bits):
            return [ptr, arg, f"%2:_(i32) = G_CONSTANT i32 {(1 << bits) - 1}",
                    "%3:_(i32) = G_AND %1, %2", store(3, 32, (bits + 7) // 8 * 8)]

        def constant(bits):
            return [ptr, "%1:_(s32) = G_CONSTANT i32 -1", store(1, 32, bits)]

        pairs = {f"padded{bits}": (narrow(bits), masked(bits)) for bits in (1, 7, 23, 31)}
        pairs["byte"] = narrow(8), [ptr, arg, store(1, 32, 8)]
        pairs["wrong_padding"] = constant(7), constant(8)
        pairs["wrong_high_byte"] = constant(23), constant(24)
        pairs["extra_store"] = constant(7), [*constant(7), store(1, 32, 8)]
        pairs["different_exit"] = narrow(7), [*masked(7), "S_ENDPGM 0"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            paths = [root / name for name in ("old.mir", "new.mir")]
            for k, path in enumerate(paths):
                path.write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            run = gmir("diff", *paths, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name in ("byte", "padded1", "padded7", "padded23", "padded31"):
                row = rows[name]
                self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), ("PROVED", "PROVED"), row)
                self.assertEqual(row["scope"], "Function")
            for name, addr in (("wrong_padding", 1), ("extra_store", 1), ("wrong_high_byte", 6)):
                row = rows[name]
                self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), ("REFUTED", "REFUTED"), row)
                self.assertEqual(row["ends"], {"old": "returns", "new": "returns"})
                self.assertIn([[0, addr], [127, 255]], row["witness"][1])
                self.assertIn([[0, addr], [255, 127]], row["reverse"]["witness"][1])
            self.assertEqual(rows["different_exit"]["status"], "UNSUPPORTED", rows["different_exit"])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            path = out / f"binding-{rows['wrong_padding']['index']}.json"
            binding = json.loads(path.read_bytes())
            before = binding["effects"][0]
            self.assertEqual(before["terminal"], "fallthrough")
            self.assertEqual([i[3] for i in before["insts"][-3:]], ["G_TRUNC", "G_ZEXT", "G_STORE"])
            before["insts"][-2][3] = "G_SEXT"
            path.write_text(json.dumps(binding))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_terminal_stores(self):
        def flat(address, value, volatile=False):
            return ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                    f"%2:_(i32) = G_CONSTANT i32 {address}",
                    "%3:_(p0) = G_MERGE_VALUES %2(i32), %1(i32)",
                    f"%4:_(i32) = G_CONSTANT i32 {value}",
                    "G_STORE %4(i32), %3(p0) :: (" + ("volatile " if volatile else "") + "store (i32))",
                    "SI_RETURN"]

        # A COPY from VGPR to SGPR breaks the bank rule: the pointer can be different in each lane.
        varying = ["%0:sgpr(p1) = COPY $vgpr0_vgpr1"]
        unbanked = ["%0:_(p1) = COPY $vgpr0_vgpr1"]

        def banked(op, pred="ne", pointer=varying):
            return [*pointer, "%1:sgpr(i32) = COPY $sgpr0",
                    "%2:sgpr(i32) = G_CONSTANT i32 1",
                    f"%3:sreg_32(i32) = G_ICMP intpred({pred}), %1, %2",
                    f"%4:sgpr(i32) = {op}",
                    "G_STORE %4(i32), %0(p1) :: (store (i32), addrspace 1)", "S_ENDPGM 0"]

        old = flat(4096, 1)
        folded = [*old[:4], "%4:_(i32) = G_CONSTANT i32 2", "%5:_(i32) = G_CONSTANT i32 1",
                  "%6:_(i32) = G_ASHR %4, %5(i32)", old[-2].replace("%4", "%6"), "SI_RETURN"]
        pairs = {
            "flat": (folded, old),
            "offset_store": (folded, [*old[:-2], old[-2].replace("store (i32)", "store (i32) into unknown-address + 4"),
                                      old[-1]]),
            "address": (old, flat(4100, 1)),
            "value": (old, flat(4096, 2)),
            "volatile": (old, flat(4096, 1, True)),
            "second": (old, [*old[:-1], *old[-2:]]),
            "banked": (banked("G_AND %3, %2"), banked("COPY %3(i32)")),
            "predicate": (banked("COPY %3(i32)"), banked("COPY %3(i32)", "eq")),
            "banked_right": (banked("G_AND %3, %2", pointer=unbanked), banked("COPY %3(i32)", pointer=unbanked)),
            "predicate_right": (banked("COPY %3(i32)", pointer=unbanked), banked("COPY %3(i32)", "eq", unbanked)),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            run = gmir("diff", root / "before.mir", root / "after.mir",
                       "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            for name, space in (("flat", 0), ("offset_store", 0), ("banked_right", 1)):
                row = rows[name]
                self.assertEqual(row["status"], "PROVED", row)
                self.assertEqual(row["reverse"]["status"], "PROVED")
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["memory"]["spaces"], [space])
            # The binding refuses these two, so they have no reverse direction.
            for name in ("banked", "predicate"):
                self.assertEqual((rows[name]["status"], rows[name]["reason"]), ("UNSUPPORTED", "lane-varying input to scalar bank"))
            for name, addr, change in (("address", 4096, [1, 0]), ("value", 4096, [1, 2]), ("predicate_right", 4, [1, 0])):
                row = rows[name]
                self.assertEqual(row["status"], "REFUTED", row)
                self.assertEqual(row["ends"], {"old": "returns", "new": "returns"})
                self.assertIn([[0, addr], change], row["witness"][1])
                self.assertIn([[0, addr], change[::-1]], row["reverse"]["witness"][1])
            self.assertIn([[0, 4100], [0, 1]], rows["address"]["witness"][1])
            self.assertEqual(rows["volatile"]["status"], "UNSUPPORTED", rows["volatile"])
            self.assertEqual(rows["volatile"]["reason"], "unsupported store")
            # Two stores bind in execution order. The proof does not close in either direction.
            for row in (rows["second"], rows["second"]["reverse"]):
                self.assertEqual(row["status"], "UNKNOWN", rows["second"])
                self.assertEqual(row["reason"], "kernel did not discharge the complete claim")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{rows['flat']['index']}.json"
            task = json.loads(binding.read_text())
            task["effects"][1]["insts"][-1][4] = 0
            binding.write_text(json.dumps(task))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_floating_sign_bits(self):
        triple = "$vgpr0_vgpr1_vgpr2"
        ty = "<3 x f32>"

        def vector(ops):
            return [f"%0:_({ty}) = COPY {triple}",
                    *(f"%{k + 1}:_({ty}) = {op} %{k}" for k, op in enumerate(ops)),
                    f"{triple} = COPY %{len(ops)}({ty})"]

        def copy_sign(op):
            return ["%0:_(f32) = COPY $vgpr0", "%1:_(f64) = COPY $vgpr1_vgpr2",
                    f"%2:_(f32) = {op}", "$vgpr3 = COPY %2(f32)"]

        neg = ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_FNEG %0", "$vgpr1 = COPY %1(f32)"]
        xor = [neg[0], "%2:_(i32) = G_BITCAST %0(f32)", "%3:_(i32) = G_CONSTANT i32 -2147483648",
               "%4:_(i32) = G_XOR %2, %3", "%1:_(f32) = G_BITCAST %4(i32)", neg[-1]]
        def bit_or(flag):
            return ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                    f"%2:_(i32) = {flag}G_OR %0, %1", "$vgpr2 = COPY %2(i32)"]

        def masked_or(flag, mask=2147483647):
            return ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                    f"%2:_(i32) = G_CONSTANT i32 {mask}", "%3:_(i32) = G_CONSTANT i32 -2147483648",
                    "%4:_(i32) = G_AND %0, %2", "%5:_(i32) = G_AND %1, %3",
                    f"%6:_(i32) = {flag}disjoint G_OR %4, %5", "$vgpr2 = COPY %6(i32)"]

        def two_ors(flag):
            return [*masked_or(flag)[:-1], f"%7:_(i32) = {flag}disjoint G_OR %6, %0",
                    "$vgpr2 = COPY %7(i32)"]

        half = ["%0:_(i32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(i16) = G_TRUNC %0"]
        result = ["%9:_(i32) = G_ANYEXT %8", "$vgpr0 = COPY %9(i32)"]
        original = [*half, "%3:_(f16) = G_BITCAST %2(i16)", "%4:_(f16) = nnan G_FCOPYSIGN %3, %1",
                    "%8:_(i16) = G_BITCAST %4(f16)", *result]

        def lowered(flag):
            return [*half, "%3:_(i32) = G_BITCAST %1(f32)", "%4:_(i32) = G_CONSTANT i32 16",
                    "%5:_(i32) = G_LSHR %3, %4", "%6:_(i16) = G_TRUNC %5",
                    "%10:_(i16) = G_CONSTANT i16 32767", "%11:_(i16) = G_CONSTANT i16 -32768",
                    "%7:_(i16) = G_AND %2, %10", "%12:_(i16) = G_AND %6, %11",
                    f"%8:_(i16) = {flag}disjoint G_OR %7, %12", *result]

        def unrelated_half(flag):
            ops = lowered(flag)
            return [*ops[:3], "%13:_(f16) = G_BITCAST %2(i16)",
                    "%14:_(f16) = G_FCOPYSIGN %13, %1", *ops[3:]]

        def sign_only(flag):
            return ["%0:_(i32) = G_CONSTANT i32 0", "%1:_(f32) = G_BITCAST %0(i32)",
                    "%2:_(f32) = COPY $vgpr0", f"%3:_(f32) = {flag}G_FCOPYSIGN %1, %2",
                    "$vgpr1 = COPY %3(f32)"]

        pairs = {
            "lowered_half": (original, lowered("nnan ")),
            "ambiguous_half": (lowered(""), lowered("nnan ")),
            "unrelated_half": (unrelated_half(""), unrelated_half("nnan ")),
            "two_ors": (two_ors(""), two_ors("nnan ")),
            "masked_nan": (masked_or(""), masked_or("nnan ")),
            "wrong_mask": (masked_or(""), masked_or("nnan ", 2147483646)),
            "overlap": (bit_or(""), bit_or("nnan disjoint ")),
            "sign_nan": (sign_only(""), sign_only("nnan ")),
            "other_flags": (copy_sign("ninf G_FCOPYSIGN %0, %1"), copy_sign("G_FCOPYSIGN %0, %1")),
            "magnitude": (vector(["G_FNEG", "G_FABS"]), vector(["G_FABS"])),
            "cancel": (vector(["G_FNEG", "G_FNEG"]), vector([])),
            "flip": (neg, xor),
            "wrong_sign": (copy_sign("G_FCOPYSIGN %0, %1"), copy_sign("G_FABS %0")),
            "flags": (copy_sign("nnan G_FCOPYSIGN %0, %1"), copy_sign("G_FCOPYSIGN %0, %1")),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "proof"
            paths = [root / name for name in ("before.mir", "after.mir")]
            for k, path in enumerate(paths):
                path.write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            run = gmir("diff", *paths, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name in ("magnitude", "cancel", "flip", "wrong_sign"):
                row = rows[name]
                status = "REFUTED" if name == "wrong_sign" else "PROVED"
                self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), (status, status), row)
                self.assertEqual(row["scope"], "Function")
            self.assertEqual(rows["other_flags"]["status"], "UNSUPPORTED")
            flags = rows["flags"]
            self.assertEqual((flags["forwardStatus"], flags["reverse"]["status"]),
                             ("PROVED", "REFUTED"), flags)
            sign = rows["sign_nan"]
            self.assertEqual((sign["forwardStatus"], sign["reverse"]["status"]),
                             ("REFUTED", "PROVED"), sign)
            (bits,), [(old, new)] = sign["witness"]
            self.assertGreater(bits & 0x7fffffff, 0x7f800000)
            # The flag makes only the new result poison.
            self.assertIsNotNone(old)
            self.assertIsNone(new)
            half_row = rows["lowered_half"]
            self.assertEqual(half_row["forwardStatus"], "PROVED", half_row)
            self.assertEqual(rows["ambiguous_half"]["status"], "UNSUPPORTED")
            self.assertEqual(rows["unrelated_half"]["status"], "UNSUPPORTED")
            masked = rows["masked_nan"]
            self.assertEqual((masked["forwardStatus"], masked["reverse"]["status"]),
                             ("REFUTED", "PROVED"), masked)
            _, [(old, new)] = masked["witness"]
            self.assertGreater(old & 0x7fffffff, 0x7f800000)
            self.assertIsNone(new)
            for name in ("overlap", "wrong_mask", "two_ors"):
                row = rows[name]
                self.assertEqual(row["status"], "UNSUPPORTED", row)
                self.assertTrue(row["reason"].startswith("unsupported flag nnan on G_OR: "), row)
            inputs, [(old, new)] = rows["wrong_sign"]["witness"]
            self.assertEqual(inputs[1] >> 63, 1)
            self.assertEqual(old ^ new, 1 << 31)
            binding = out / f"binding-{rows['magnitude']['index']}.json"
            task = json.loads(binding.read_bytes())
            self.assertEqual(task["dag"]["inputs"], [32] * 3)
            self.assertEqual(len(task["dag"]["outputs"]), 3)
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            task["dag"]["outputs"][2] = task["dag"]["outputs"][1]
            binding.write_text(json.dumps(task))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_unused_tuple_input(self):
        live = "liveins: $vgpr0, $vgpr2_vgpr3"
        code = ["%0:_(i32) = COPY $vgpr0", "$vgpr1 = COPY %0(i32)"]
        before = [live, "%1:_(i64) = COPY $vgpr2_vgpr3", *code]
        after = [live, *code]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            old, new = root / "old.mir", root / "new.mir"
            old.write_text(fx.module({"unused": before, "missing": before}))
            new.write_text(fx.module({"unused": after, "missing": code}))
            trial = gmir("diff", old, new, "--output", out, timeout=fx.COMMAND_LIMIT)
            native_report.completed(trial)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(rows["missing"]["status"], "UNSUPPORTED")
            row = rows["unused"]
            self.assertEqual(row["forwardStatus"], "PROVED", row)
            self.assertEqual(row["reverse"]["status"], "PROVED")
            self.assertEqual(row["scope"], "Function")
            # Only the unused COPY disappears. Both physical inputs still
            # belong to the function contract, including the 64-bit tuple.
            self.assertEqual(row["structural"], {"regions": 0, "ports": 0, "gaps": []})
            machine = json.loads((out / "machine.json").read_text())
            analysis = machine["pairs"][row["index"]]["analysis"]
            self.assertEqual(analysis["old"]["owner"], ["unused", "context", "context"])
            self.assertEqual(analysis["new"]["owner"], ["context", "context"])
            self.assertEqual(rows["missing"]["reason"], "unbound GPU register")
            task = json.loads((out / f"binding-{row['index']}.json").read_text())
            self.assertEqual(task["entry"], [["VGPR0", 0], ["VGPR2_VGPR3", 1]])
            self.assertEqual(task["dag"]["inputs"], [32, 64])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")

    def test_vector_division_endings(self):
        ty = "<2 x i32>"

        def body(op, high, result=4):
            return [f"%0:_({ty}) = COPY $vgpr0_vgpr1",
                    "%1:_(i32) = G_CONSTANT i32 1", f"%2:_(i32) = G_CONSTANT i32 {high}",
                    f"%3:_({ty}) = G_BUILD_VECTOR %1(i32), %2(i32)",
                    f"%6:_({ty}) = {op} %0, %3",
                    f"%4:_(i32), %5:_(i32) = G_UNMERGE_VALUES %6({ty})",
                    f"$vgpr2 = COPY %{result}(i32)"]

        pairs = {
            "second_zero": (body("G_UDIV", 1), body("G_UDIV", 0)),
            "second_overflow": (body("G_SREM", 1), body("G_SREM", -1)),
            "second_poison": (body("G_UDIV", 2), body("exact G_UDIV", 2)),
            "observe_high": (body("G_UDIV", 1, 5), body("G_UDIV", 2, 5)),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--strict-ci",
                         "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name, row in rows.items():
                for side in (row, row["reverse"]):
                    self.assertEqual(side["scope"], "Function")
                    self.assertEqual(side["theorem"], "programVerified")
                self.assertEqual(row["forwardStatus"], "PROVED" if name == "second_poison" else "REFUTED", row)
                self.assertEqual(row["reverse"]["status"], "REFUTED" if name == "observe_high" else "PROVED", row)
            for name in ("second_zero", "second_overflow"):
                self.assertEqual(rows[name]["ends"], {"old": "returns", "new": "undefined"})
            self.assertEqual(rows["second_overflow"]["witness"][0][1], 1 << 31)
            high = rows["observe_high"]
            self.assertEqual(high["ends"], {"old": "returns", "new": "returns"})
            path = out / f"binding-{high['index']}.json"
            binding = json.loads(path.read_text())
            for side in binding["sourceMap"]:
                split, = [record for record in side if len(record) == 5]
                self.assertEqual(split[2][0], "unobserved")
                self.assertEqual(split[4][0], "n")
                self.assertEqual(split[4][2], 0)
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            split[4][2] = 1
            path.write_text(json.dumps(binding, sort_keys=True, separators=(",", ":")) + "\n")
            rejected = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn(f"mismatched {path.name}", rejected.stderr)

    def test_vector_partitions(self):
        def partition(count, part, order):
            vector = f"<{count * part} x i{32 // part}>"
            element = "i32" if part == 1 else "<2 x i16>"
            reg = "_".join(f"vgpr{k}" for k in range(count))
            start = f"%0:_({vector}) = COPY ${reg}"
            end = f"${reg} = COPY %9({vector})"
            defs = ", ".join(f"%{i + 1}:_({element})" for i in range(count))
            args = ", ".join(f"%{i + 1}({element})" for i in order)
            op = "G_BUILD_VECTOR" if part == 1 else "G_CONCAT_VECTORS"
            return ([start, f"%9:_({vector}) = COPY %0", end],
                    [start, f"{defs} = G_UNMERGE_VALUES %0({vector})",
                     f"%9:_({vector}) = {op} {args}", end])

        rows = self.check_scalar_pairs({
            "three_words": (*partition(3, 1, [0, 1, 2]), "PROVED"),
            "repeat_second": (*partition(3, 1, [0, 1, 1]), "REFUTED"),
            "two_halves": (*partition(2, 2, [0, 1]), "PROVED"),
            "swap_halves": (*partition(2, 2, [1, 0]), "REFUTED"),
        })
        for name, order in (("repeat_second", [0, 1, 1]), ("swap_halves", [2, 3, 0, 1])):
            inputs, outputs = rows[name]["witness"]
            self.assertEqual(outputs, [[x, inputs[i]] for x, i in zip(inputs, order, strict=True)])

    def test_fixed_vector_lanes(self):
        reg = "$vgpr0_vgpr1"
        ty = "<2 x i32>"

        def body(*ops, view=ty):
            return ["bb.0:", f"%0:_({view}) = COPY {reg}", *ops, f"{reg} = COPY %1({view})"]

        unchanged = body(f"%1:_({ty}) = COPY %0")
        constants = ["%2:_(i32) = G_CONSTANT i32 0", "%3:_(i32) = G_CONSTANT i32 1",
                     f"%4:_({ty}) = G_BUILD_VECTOR %2(i32), %3(i32)"]

        def extract(index):
            return [f"%0:_({ty}) = COPY {reg}", f"%1:_(i32) = G_CONSTANT i32 {index}",
                    f"%2:_(i32) = G_EXTRACT_VECTOR_ELT %0({ty}), %1(i32)", "$vgpr2 = COPY %2(i32)"]

        def unpack(lane):
            return [f"%0:_(i64) = COPY {reg}", f"%1:_({ty}) = G_BITCAST %0(i64)",
                    f"%2:_(i32) = G_CONSTANT i32 {lane}",
                    f"%3:_(i32) = G_EXTRACT_VECTOR_ELT %1({ty}), %2(i32)", "$vgpr2 = COPY %3(i32)"]

        def shared(low):
            return ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                    f"%2:_({ty}) = G_SPLAT_VECTOR %0(i32)", f"%3:_(i64) = G_BITCAST %2({ty})",
                    f"%4:_(i32) = G_EXTRACT_VECTOR_ELT %2({ty}), %1(i32)",
                    f"%5:_(i32) = {low}", "$vgpr2 = COPY %4(i32)", "$vgpr3 = COPY %5(i32)",
                    "$vgpr4_vgpr5 = COPY %3(i64)"]

        pairs = {
            "shared": (shared("G_TRUNC %3(i64)"), shared("COPY %0(i32)")),
            "out_of_range": (extract(1), extract(2)),
            "high_lane": (unpack(1), unpack(0)),
            "sign": (body("%2:_(<2 x i8>) = G_TRUNC %0",
                          f"%1:_({ty}) = G_SEXT %2"), body(f"%1:_({ty}) = G_SEXT_INREG %0, 8")),
            "last_lane": (unchanged, body(*constants, f"%1:_({ty}) = G_ADD %0, %4")),
            "overflow": (body(*constants, f"%1:_({ty}) = G_ADD %0, %4"),
                         body(*constants, f"%1:_({ty}) = nuw G_ADD %0, %4")),
            "different_view": (unchanged, body("%1:_(i64) = COPY %0", view="i64")),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--strict-ci",
                         "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            self.assertEqual(rows["different_view"]["status"], "UNSUPPORTED", rows["different_view"])
            for name in ("sign", "last_lane", "overflow"):
                row = rows[name]
                self.assertEqual(row["forwardStatus"], "PROVED" if name == "sign" else "REFUTED", row)
                self.assertEqual(row["reverse"]["status"], "REFUTED" if name == "last_lane" else "PROVED", row)
                self.assertEqual(row["theorem"], "programVerified")
                if name != "sign":
                    first, last = row["witness"][1]
                    self.assertEqual(first[0], first[1])
                    self.assertNotEqual(last[0], last[1])
            self.assertEqual(rows["overflow"]["witness"][1][1], [0, None])
            shared_row = rows["shared"]
            self.assertEqual(shared_row["forwardStatus"], "PROVED", shared_row)
            self.assertEqual(shared_row["reverse"]["status"], "PROVED", shared_row)
            shared_binding = json.loads((out / f"binding-{shared_row['index']}.json").read_text())
            self.assertEqual(len(shared_binding["dag"]["outputs"]), 3)
            self.assertEqual(shared_binding["exit"], "VGPR2,VGPR3,VGPR4_VGPR5")
            outside = rows["out_of_range"]
            self.assertEqual(outside["forwardStatus"], "REFUTED", outside)
            self.assertIsNone(outside["witness"][1][0][1])
            self.assertEqual(outside["reverse"]["status"], "PROVED", outside)
            high = rows["high_lane"]
            self.assertEqual(high["forwardStatus"], "REFUTED", high)
            self.assertEqual(high["reverse"]["status"], "REFUTED", high)
            high_binding = json.loads((out / f"binding-{high['index']}.json").read_text())
            for side in high_binding["sourceMap"]:
                self.assertEqual([ref[2] for ref in side[1][2][1]], [0, 1])
            path = out / f"binding-{rows['sign']['index']}.json"
            binding = json.loads(path.read_text())
            self.assertEqual(binding["entry"], [["VGPR0_VGPR1[0:2xi32]", 0], ["VGPR0_VGPR1[1:2xi32]", 1]])
            self.assertEqual(binding["programs"][1]["observations"], [[32, 1048576], [32, 1048577]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding["programs"][1]["observations"].reverse()
            path.write_text(json.dumps(binding, sort_keys=True, separators=(",", ":")) + "\n")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(replay.returncode, 0)

    def test_amdgpu_median(self):
        pairs = {}
        for order in ("S", "U"):
            code = (f"%lo = G_{order}MIN %x, #-1\n%hi = G_{order}MAX %x, #-1\n"
                    f"%t = G_{order}MIN %hi, #0\n%r = G_{order}MAX %lo, %t")
            for target in ("S", "U"):
                med = f"%r = G_AMDGPU_{target}MED3 %x, #-1, #0"
                status = "PROVED" if order == target else "REFUTED"
                pairs["median_" + order + target] = fx.block(code, "%r", 1), fx.block(med, "%r", 1), status
        self.check_scalar_pairs(pairs)

    def test_umin_masks_and_entry(self):
        def body(bound, swap, masked):
            args = f"#{bound}, %x" if swap else f"%x, #{bound}"
            code = ["%ptr:_(p1) = COPY $vgpr0_vgpr1", "%x = COPY $vgpr2",
                    f"%min = G_UMIN {args}"]
            if masked:
                code.append("%result = G_AND %min, #63")
            code += ["$vgpr0 = COPY " + ("%result" if masked else "%min") + "(i32)",
                     "SI_RETURN implicit $vgpr0"]
            return ["bb.0:", "liveins: $vgpr3, $vgpr4, $vgpr5", *fx.number(code)]

        pairs = {}
        for bound, status in ((63, "PROVED"), (64, "REFUTED")):
            for swap in (False, True):
                pairs[f"umin_{bound}_{swap}"] = (body(bound, swap, True),
                                                 body(bound, False, False), status)
        rows = self.check_scalar_pairs(pairs)
        for swap in (False, True):
            inputs, outputs = rows[f"umin_64_{swap}"]["witness"]
            self.assertEqual(len(inputs), 5)
            self.assertEqual(outputs, [[0, 64]])

    def test_signed_word_shift(self):
        start = ["%0:_(i64) = COPY $vgpr0_vgpr1"]
        end = ["%7:_(i64) = G_SEXT_INREG %6, 32", "$vgpr2_vgpr3 = COPY %7(i64)"]
        wide = [*start, "%1:_(i32) = G_CONSTANT i32 45", "%6:_(i64) = G_ASHR %0, %1(i32)", *end]

        def split(amount):
            return [*start, "%1:_(i32), %2:_(i32) = G_UNMERGE_VALUES %0(i64)",
                    f"%3:_(i32) = G_CONSTANT i32 {amount}", "%4:_(i32) = G_ASHR %2, %3(i32)",
                    "%5:_(i32) = G_CONSTANT i32 0", "%6:_(i64) = G_MERGE_VALUES %4(i32), %5(i32)", *end]

        self.check_scalar_pairs({"upper_word": (wide, split(13), "PROVED"),
                                 "wrong_distance": (wide, split(14), "REFUTED")})

    def test_word_masks(self):
        pairs = {}
        for distance in (3, 17):
            high = -(1 << (32 - distance))
            shift = f"%a = G_LSHR %x, #{distance}\n%b = G_XOR %a, #-1"
            old = shift + f"\n%c = G_AND %y, #{high}\n%r = G_OR %b, %c"
            for delta, status in ((0, "PROVED"), (1, "REFUTED")):
                code = old.replace(f"#{high}", f"#{high + delta}")
                pairs[f"high_{distance}_{delta}"] = fx.block(code, "%r"), fx.block(shift, "%b"), status
        for mask, status in ((15, "PROVED"), (511, "REFUTED")):
            base = "%a = G_OR %x, #255"
            code = base + f"\n%r = G_OR %a, #{mask}"
            pairs[f"nested_{mask}"] = fx.block(code, "%r"), fx.block(base, "%a"), status
        self.check_scalar_pairs(pairs)

    def check_scalar_pairs(self, pairs):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: pair[k] for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name, (_, _, status) in pairs.items():
                row = rows[name]
                self.assertEqual(row["status"], status, (name, row))
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["theorem"], "programVerified")
                if status == "REFUTED":
                    self.assertTrue(row["witness"])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            return rows

    def test_bitfield_ranges(self):
        old = "%a = G_LSHR %x, #8\n%r = G_AND %a, #31"
        signed = "%a = G_ASHR %x, #4\n%r = G_SEXT_INREG %a, 16"
        pairs = {
            "unsigned_field": (old, "%k = COPY #5\n%r = G_UBFX %x, #8, %k"),
            "signed_field": (signed, "%r = G_SBFX %x, #4, #16"),
            "wrong_sign": (old, "%r = G_SBFX %x, #8, #5"),
            "empty_field": (old, "%r = G_UBFX %x, #8, #0"),
            "past_end": (old, "%r = G_SBFX %x, #31, #2"),
            "dynamic_field": (old, "%r = G_UBFX %x, %y, #5"),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: fx.block(pair[k], "%r") for n, pair in pairs.items()}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stderr)
            rows = json.loads(trial.stdout)["runs"][0]["functions"]
            for name in ("unsigned_field", "signed_field", "wrong_sign"):
                self.assertEqual(rows[name]["status"], "REFUTED" if name == "wrong_sign" else "PROVED", rows[name])
                self.assertEqual(rows[name]["theorem"], "programVerified")
            self.assertTrue(rows["wrong_sign"]["witness"])
            # The field starts at the value of %y, and the field of the old side starts at 8.
            dynamic = rows["dynamic_field"]
            self.assertEqual((dynamic["status"], dynamic["basis"]), ("REFUTED", "function-refutation"), dynamic)
            self.assertIn("RefutedInRange", (out / dynamic["claim"]).read_text())
            for name in ("empty_field", "past_end"):
                self.assertEqual(rows[name]["status"], "UNSUPPORTED")
                self.assertIn("bitfield range", rows[name]["reason"])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{rows['signed_field']['index']}.json"
            task = json.loads(binding.read_text())
            inst, = [mi for mi in task["programs"][1]["insts"] if mi[3] == "G_SBFX"]
            inst[4][1][2] = "5"
            binding.write_text(json.dumps(task, sort_keys=True, separators=(",", ":")) + "\n")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(replay.returncode, 0)

    def test_partition_and_liveouts(self):
        # Reuse the exact E03 and E04 inputs of Batch with the public C++ path.
        inputs = fx.pairs()
        sizes = dict(two_independent=2, two_sequential=2, two_adjacent=1)
        names = [*sizes, "two_consumers_wrong", "unchanged"]
        inputs["unchanged"] = (inputs["two_adjacent"][0],) * 2
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: inputs[n][k] for n in names}))
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, (trial.stdout, trial.stderr))
            doc = json.loads(trial.stdout)
            self.assertEqual(doc["engine"], "llvm-cpp")
            self.assertEqual(doc["counts"], {"PROVED": 3, "REFUTED": 1})
            run, = doc["runs"]
            self.assertEqual(run["unchangedFunctions"], ["unchanged"])
            rows = run["functions"]
            local = set()
            for name, count in sizes.items():
                self.assertEqual(rows[name]["status"], "PROVED")
                regions = rows[name]["regions"]
                self.assertEqual(len(regions), count)
                for region in regions:
                    self.assertEqual(region["status"], "REGION_PROVED")
                    local.add((region["statementKey"], region["claim"]))
            self.assertEqual(len(local), 1)
            bad = rows["two_consumers_wrong"]
            self.assertEqual((bad["scope"], bad["status"]), ("Function", "REFUTED"))
            region, = bad["regions"]
            self.assertEqual((region["scope"], region["status"]), ("ValueSlice", "REGION_REFUTED"))
            for row in (region, bad):
                first, second = row["witness"][1]
                self.assertEqual(*first)
                self.assertNotEqual(*second)
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            verified = json.loads(replay.stdout)
            self.assertEqual(verified["status"], "ACCEPTED")
            self.assertEqual(verified["summary"], doc["summary"])


@real_library_check
class Batch(unittest.TestCase):
    """The complete corpus without --strict-ci: the regions of the functions and their statements. NativeBatch.test_native_composition
    has the verdict of each function."""
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        d = Path(cls.tmp.name)
        pairs = cases()
        for k, name in enumerate(("before", "after")):
            (d / (name + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
        cls.out = d / "out"
        native_report.completed(gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", cls.out))
        cls.rows = native_report.functions(cls.out)

    def region(self, name, k=0):
        return self.rows[name]["regions"][k]

    def expect(self, name, status, regions, states="REGION_PROVED"):
        row = self.rows[name]
        with self.subTest(name=name):
            self.assertEqual(row["status"], status, row.get("reason"))
            self.assertEqual(len(row["regions"]), regions)
            self.assertEqual({r["status"] for r in row["regions"]}, {states} if regions else set(), row["regions"])
        return row

    def test_chains(self):
        # E01
        self.expect("chain_n10", "PROVED", 1)
        row = self.expect("chain_n100", "PROVED", 1)
        self.assertEqual(row["basis"], "function-theorem")
        self.assertEqual((self.region("chain_n100")["oldOps"], self.region("chain_n100")["newOps"]), (3, 1))
        self.assertEqual(self.region("chain_n100")["statementKey"], self.region("chain_n10")["statementKey"])
        self.expect("chain_n100_mask14", "REFUTED", 1, "REGION_REFUTED")
        (a, b), = self.region("chain_n100_mask14")["witness"][1]
        self.assertEqual(a ^ b, 1)

    def test_renaming(self):
        # E02
        base = self.region("chain_n10")
        for name in ("chain_n10_shift20000", "chain_n10_permuted", "chain_n10_s32", "chain_n10_i32"):
            self.expect(name, "PROVED", 1)
            self.assertEqual(self.region(name)["statementKey"], base["statementKey"])
        keys = [{r["statementKey"] for r in self.rows[n]["regions"]} for n in ("reorder_first", "reorder_second")]
        self.assertEqual(*keys)

    def test_partition(self):
        # E03
        for name in ("two_independent", "two_sequential"):
            self.assertEqual(self.expect(name, "PROVED", 2)["uniqueGoals"], 1)
        # E25. One obligation has all seventeen inputs, and one has 70 instructions.
        for name in ("two_adjacent", "seventeen_live_ins", "changed_48", "changed_70"):
            self.expect(name, "PROVED", 1)

    def test_effects(self):
        # E06
        for name in ("volatile_op", "unknown_implicit_write", "irreducible_loop"):
            row = self.rows[name]
            with self.subTest(name=name):
                self.assertEqual((row["status"], row["function"]), ("UNSUPPORTED", None))
                self.assertTrue(row["reason"])
        # Phase 2.8: memory is observed at a return, so an additional plain store is a difference of the functions.
        # The changed region is still correct. test_strict_replay replays this refutation.
        row = self.expect("extra_store", "REFUTED", 1)
        self.assertEqual((row["scope"], row["basis"]), ("Function", "function-refutation"))
        self.assertEqual(row["function"]["ends"], dict(old="returns", new="returns"))
        self.assertTrue(row["function"]["memory"]["probes"])
        self.assertEqual([row["memory"][k] for k in ("model", "scope", "interference", "spaces")],
                         ["sequential", "one-execution-context", "no-other-agent", [1]])
        # Phase 2.6: both sides have the same undefined value, with one use. The theorem includes it, and the gap stays listed.
        row = self.rows["nondeterministic_value"]
        self.assertEqual((row["status"], row["coverage"], row["scope"]), ("PROVED", "partial", "Function"))
        self.assertIn("nondeterministic-value", [g["name"] for g in row["gaps"]])

    def test_control_flow(self):
        # E10 and the join part of E30. Lean checks the theorem about the whole loop.
        row = self.rows["count_mask"]
        self.assertEqual((row["status"], row["scope"], row["composition"]), ("PROVED", "Function", "block-lockstep"))
        self.assertEqual({r["status"] for r in row["regions"]}, {"REGION_PROVED"})
        bad = self.rows["count_mask_bad_backedge"]
        self.assertEqual((bad["status"], bad["scope"]), ("REFUTED", "Function"))
        self.assertIn("$sgpr0", bad["function"]["inputs"])
        self.expect("diamond", "PROVED", 1)
        self.expect("diamond_swapped", "REFUTED", 2, "REGION_REFUTED")

    def test_observation(self):
        # E35
        row = self.rows["no_observation"]
        self.assertEqual((row["status"], row["function"], row.get("regions", [])), ("UNSUPPORTED", None, []))
        self.assertTrue(row["reason"])
        # The observed value is a virtual register with a different name on each side. The name is
        # not part of the observation. `dead_refuted` in refinement_cases.py returns a wrong value.
        row = self.expect("virtual_output", "PROVED", 1)
        self.assertEqual((row["scope"], row["function"]["status"]), ("Function", "PROVED"))

    def test_counts(self):
        # E09 and E24
        row = self.expect("same_256", "PROVED", 256)
        self.assertEqual(row["uniqueGoals"], 1)
        self.assertEqual(len({r["instanceKey"] for r in row["regions"]}), 256)
        self.assertEqual(self.expect("distinct_32", "PROVED", 32)["uniqueGoals"], 32)

    def test_each_verdict_has_its_basis_and_its_theorem(self):
        # E28
        for name, row in self.rows.items():
            with self.subTest(name=name):
                self.assertEqual(row.get("basis") == "function-refutation", row["status"] == "REFUTED")
                self.assertEqual(row["function"] is not None, row["status"] in native_report.DECIDED)
                # The theorem about a volatile read has its own form, because it is about each reply of the memory.
                if row["function"] and name != "volatile_same":
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])

    def test_index(self):
        # E26
        self.assertEqual(set(self.rows), set(cases()))
        self.assertEqual([self.rows[n]["status"] for n in ("chain_n100", "unchanged", "no_observation")],
                         ["PROVED", native_report.UNCHANGED, "UNSUPPORTED"])

    def test_strict_replay(self):
        run = gmir("replay", "--evidence", self.out, "--strict")
        rows = {m["name"]: m for m in native_report.accepted(self.out, (run.returncode, json.loads(run.stdout or "null"), run.stderr))}
        store = rows["extra_store"]
        self.assertEqual((store["claim"]["status"], store["claim"]["basis"], store["claim"]["memory"]["interference"]),
                         ("REFUTED", "function-refutation", "no-other-agent"))


if __name__ == "__main__":
    unittest.main()
