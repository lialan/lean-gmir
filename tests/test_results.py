from copy import deepcopy
from pathlib import Path
import json
import random
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from codegen import ARMS, CASES
from results import cohorts, measurements, parallel_runs, probes
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class Measurements(unittest.TestCase):
    def test_frozen_observations(self):
        from applications import check_sharing
        freeze = "%a:_(i32) = G_FREEZE %input"
        returns = [f"$vgpr{i} = COPY %a(i32)" for i in range(3)]
        good = [freeze, *returns]
        split = [freeze, returns[0], "%other:_(i32) = G_FREEZE %input",
                 "$vgpr1 = COPY %other(i32)", returns[2]]
        for order in ("%a, %z", "%z, %a"):
            before = [freeze, "%r:_(i32) = G_XOR " + order,
                      *[line.replace("%a", "%r") for line in returns[:2]], returns[2]]
            with patch("applications.subprocess.run") as run:
                sites = check_sharing(before, good, split)
                self.assertEqual(sites, dict(applied=[(0,0)] * 3, rejected=[(0,0),(0,1),(0,0)]))
                self.assertEqual(run.call_args.kwargs["env"]["GMIR_XOR_SITES"],
                                 json.dumps([sites["applied"],sites["rejected"]]))
            with self.assertRaisesRegex(ValueError, "missing freeze observer"):
                check_sharing(before, good[:-1], split)

    def test_guard_coverage(self):
        from results import guard_coverage
        first = dict(id="r", role="disjuncts", schedules=[[[8,8]]], witnesses=[None])
        other = dict(first, role="unselected_disjuncts", witnesses=[["sample"]])
        q = dict(rule="r", clause=0, selected=True, mapping=[[8,8]], result=dict(status="vacuous"))
        r = dict(q, clause=1, selected=False, result=dict(status="proved"))
        guard_coverage([first,other], [q,r,dict(q,dropped=0)])
        for bad in [[r], [q,dict(r,selected=True)], [q,dict(r,mapping=[[8,16]])],
                    [dict(q,result=r["result"]),dict(r,result=q["result"])]]:
            with self.assertRaisesRegex(ValueError, "inconsistent guard coverage"):
                guard_coverage([first,other], bad)

    def test_client_inventory(self):
        from results import solver_clients
        direct = ["tools/oracle.py"]
        clients = dict(direct=direct, indirect={"tools/fp.py":["tools/fp.py", *direct]},
                       lazy=["tools/fp.py"])
        matrix = dict(clients=dict(patched=clients), roles={"fp":dict(unresolved="strict effects")})
        with patch("results.scan",return_value=matrix):
            self.assertEqual(solver_clients(matrix, direct),
                             dict(indirect=clients["indirect"], lazy=clients["lazy"],
                                  unresolved={"fp":"strict effects"}))
            for field, altered in [("roles",{}), ("clients",dict(patched=dict(clients,lazy=[])))]:
                with self.assertRaisesRegex(ValueError, "client inventory"):
                    solver_clients({**matrix,field:altered},direct)
            with self.assertRaisesRegex(ValueError, "solver imports"):
                solver_clients(matrix,[])

    def test_target_coverage(self):
        from catalog import obligations
        certs = [dict(dag=d, status="proved") for _,_,_,d in obligations()]
        data = [dict(body=dict(certificates=certs + [{}]*4))]
        report = cohorts(data)
        self.assertEqual(report["integer"]["dnf"], dict(ids=29,maps=137))
        self.assertEqual(report["logic"]["joint"], dict(ids=0,maps=0))
        certs[0]["status"] = "unknown"
        with self.assertRaisesRegex(ValueError,"wrong target proof"):
            cohorts(data)
        data[0]["body"]["certificates"].pop(0)
        with self.assertRaises(ValueError):
            cohorts(data)

    def test_incomplete_or_mixed(self):
        rng = random.Random(17)
        groups = []
        for case in CASES:
            for pair in range(2):
                runs = {a:dict(arm=a,pair=pair,source="hash",seconds=0.01,
                             command=[],instructions=2,code="abcd",assembly="hash",log="hash") for a in ARMS}
                groups.append(dict(case=case,order=rng.sample(ARMS,len(ARMS)),runs=runs))
        data = dict(instructions=2,code="abcd",assembly="hash",log="hash")
        with (patch("results.check_codegen"), patch("results.file_digest",return_value="hash"),
              patch("results.metrics",return_value=data), patch("results.command",return_value=[])):
            measurements(groups,2,17)
            for seed in [29, True]:
                with self.assertRaisesRegex(ValueError,"order"):
                    measurements(groups,2,seed)
            for order in [ARMS[:-1], ARMS[:1]*3, groups[0]["order"][::-1]]:
                with self.assertRaisesRegex(ValueError,"order"):
                    measurements([dict(groups[0], order=order), *groups[1:]],2,17)
            for bad in [groups[:-1],groups[1:]+groups[1:2]]:
                with self.assertRaisesRegex(ValueError,"missing or duplicate"):
                    measurements(bad,2,17)
            for k,v in (("seconds",0),("seconds",True),("seconds",float("inf")),
                        ("pair",False),("arm","off"),("pair",1),("source","changed")):
                bad = deepcopy(groups)
                bad[0]["runs"]["pilot"][k] = v
                with self.assertRaisesRegex(ValueError,"identity"):
                    measurements(bad,2,17)
            for k in ("assembly","log","instructions","code","command"):
                bad = deepcopy(groups)
                bad[1]["runs"]["off"][k] = "wrong"
                with self.assertRaisesRegex(ValueError,"compiler output"):
                    measurements(bad,2,17)

    def test_paired_codegen(self):
        from codegen import compare
        samples = []
        for i in range(5):
            runs = {}
            for arm in ARMS:
                off = arm == "off"
                runs[arm] = dict(seconds=0.25 if off else 0.125, pair=i, command=[str(i)],
                                 code="ffff" if off else "ff", instructions=2 if off else 1,
                                 codeLenInByte=2 if off else 1, TotalNumSgprs=32, NumVgprs=2,
                                 ScratchSize=0, trace="trace")
            samples.append(dict(case="xor", runs=runs))
        report = compare(samples, 0.95, 17)
        self.assertEqual(report["xor"]["pilot"]["seconds"],
                         dict(mean=-0.125, interval=[-0.125, -0.125]))
        self.assertEqual(report["xor"]["historical"]["delta"],
                         dict(instructions=-1, codeLenInByte=-1, TotalNumSgprs=0,
                              NumVgprs=0, ScratchSize=0))
        for field, value in [("code","01"), ("trace","other"), ("NumVgprs",3),
                             ("ScratchSize",1), ("TotalNumSgprs",33), ("instructions",True)]:
            bad = deepcopy(samples)
            for arm in ARMS[1:]:
                bad[-1]["runs"][arm][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError,"unstable"):
                compare(bad, 0.95, 17)

    def test_guard_alone_cannot_establish_a_change(self):
        from codegen import ROOT, XOR, check_trace
        before = (ROOT / "tests/codegen/xor.before").read_text()
        after = before.split("  %1:")[0] + (
            "  $vgpr0 = COPY %0:_(i32)\n  SI_RETURN implicit $vgpr0\n\n"
            "# End machine code for function xor_known_zero.\n")
        log = f"gisel-synth: guard passed: {XOR}\n"

        def trace(result):
            joint = "GISynthJointCombiner (gisynth-joint-combiner) ***:\n"
            ordinary = "GISynthAMDGPUCombiner (gisynth-amdgpu-combiner) ***:\n"
            return (f"# *** IR Dump Before {joint}{before}\n# *** IR Dump After {joint}{before}\n"
                    f"# *** IR Dump Before {ordinary}{before}\n{log}# *** IR Dump After {ordinary}{result}\n")

        self.assertEqual(check_trace("xor", "pilot", trace(after), log), ["amdgpu"])
        for body in [before, "", after.replace("COPY %0", "COPY %1"),
                     after.replace("SI_RETURN", "$vgpr1 = COPY %0:_(i32)\n  SI_RETURN")]:
            with self.assertRaisesRegex(ValueError, "pass effect"):
                check_trace("xor", "pilot", trace(body), log)
        with self.assertRaisesRegex(ValueError, "matcher trace"):
            check_trace("xor", "pilot", trace(after), "")
        with self.assertRaisesRegex(ValueError, "disabled"):
            check_trace("xor", "off", trace(after), log)

    @real_library_check
    def test_compiler_replay(self):
        from codegen import replay_output, command
        from tempfile import TemporaryDirectory
        from subprocess import CompletedProcess
        with TemporaryDirectory() as tmp:
            asm, log = Path(tmp)/"case.s", Path(tmp)/"case.log"
            asm.write_bytes(b"code")
            log.write_bytes(b"firing")
            cmd = command("case.ll","pilot",asm)
            result = CompletedProcess(cmd,0,b"code",b"firing")
            with patch("codegen.subprocess.run", return_value=result) as run:
                replay_output(cmd,asm,log)
                self.assertEqual(run.call_args.args[0],command("case.ll","pilot","-"))
                for path in (asm,log):
                    saved = path.read_bytes()
                    path.write_bytes(b"changed")
                    with self.assertRaisesRegex(ValueError,"codegen replay"):
                        replay_output(cmd,asm,log)
                    self.assertEqual(path.read_bytes(),b"changed")
                    path.write_bytes(saved)

    @patch("results.render", return_value=["matcher"])
    def test_parallel_runs(self, render):
        from worker import digest
        records = {key:dict(evidence=dict(body=dict(certificates=[key]))) for key in "abc"}
        pilot = dict(selected=dict(records=[]))
        policy = dict(minimumPairs=2, workers=16, seeds=[17,29], confidence=0.95)
        samples = []
        for seed in policy["seeds"]:
            rng = random.Random(seed)
            for i in range(2):
                windows = rng.sample(list(records), 3)
                for n in rng.sample([1,16], 2):
                    samples.append(dict(seed=seed, pair=i, workers=n, windows=windows,
                                        proofs=digest([[key] for key in windows]),
                                        generated=digest(["matcher"]), seconds=1.0 if n == 1 else 0.5))
        data = dict(scope="frozen XOR and joint windows only", checker="a",
                    corpus=digest(records), pilot=digest(pilot), samples=samples)
        args = records, pilot, policy, "a"
        summary = parallel_runs(data,*args)
        self.assertEqual(summary["runs"],8)
        for seed in ("17","29"):
            self.assertEqual(summary["seconds"][seed],dict(mean=-0.5,interval=[-0.5,-0.5]))
        render.assert_called_once_with([["a"],["b"],["c"]], [])
        for key in ("checker","corpus","pilot","scope"):
            with self.assertRaisesRegex(ValueError,"stale"):
                parallel_runs({**data,key:"changed"},*args)
        for other in [samples[:4], samples[:4]*2, samples[::-1]]:
            with self.assertRaisesRegex(ValueError,"parallel run"):
                parallel_runs(dict(data,samples=other),*args)
        for k,v in (("pair",1),("pair",False),("workers",True),("workers",2),("seconds",float("inf")),
                    ("windows",samples[0]["windows"][::-1]),("seed",17.0),("seed",29),
                    ("proofs","other"),("generated","other")):
            with self.subTest(k=k,v=v), self.assertRaises(ValueError):
                parallel_runs(dict(data,samples=[{**samples[0],k:v}, *samples[1:]]),*args)

    def test_probe_evidence(self):
        folds = dict(dump="original",counts={"G_ADD":1})
        intrinsics = dict(opt="compiler",records=[["query","result"]])
        with (patch("results.collect_folds",return_value=folds),
              patch("results.collect_intrinsics",return_value=intrinsics)):
            self.assertEqual(probes(folds,intrinsics),1)
            for bad in (dict(intrinsics,records=[]),dict(intrinsics,opt="other"),
                        dict(intrinsics,records=[["query","wrong"]])):
                with self.assertRaisesRegex(ValueError,"intrinsic samples"):
                    probes(folds,bad)
            for bad in (dict(folds,dump="other"),dict(folds,counts={"G_SUB":1})):
                with self.assertRaisesRegex(ValueError,"fold samples"):
                    probes(bad,intrinsics)

    def test_fold_coverage(self):
        from opcheck import validate
        for name, statuses, checked in (("G_STRICT_FADD",0,1), ("G_FADD",1,1), ("G_INSERT",0,0)):
            with self.assertRaisesRegex(ValueError,"fold coverage"):
                validate({name:dict(samples=1,checked=checked,statuses=statuses)})

    def test_archive_coverage(self):
        from archive import classify
        from worker import canonical
        widths = [[32,32]]
        proof = dict(width_map=widths, result="unsat", smt2_file="a")
        rule = dict(id="r", proofs=[proof], plan=dict(guards=dict(width_maps=[widths])))
        statements = {canonical({"n":1}): "kernel"}
        for dag, coverage in [({"n":1},"kernel"), ({"n":2},"unproved"), (None,"unsupported")]:
            with patch("archive.joint",return_value=dag):
                row, = classify([rule],set(),statements)
                self.assertEqual(row["coverage"], coverage)
                self.assertFalse(row["present"])
        with self.assertRaisesRegex(ValueError,"saved domain mismatch"):
            list(classify([dict(rule,proofs=[])],{"a"},statements))
        with self.assertRaisesRegex(ValueError,"historical result"):
            list(classify([dict(rule,proofs=[dict(proof,result="unknown")])],{"a"},statements))

    @real_library_check
    def test_historical_replay(self):
        from results import historical_replay
        def row(name, coverage):
            return dict(id=name, widths=[[8,8]], record=name, statement=name, coverage=coverage,
                        legacyFile=name, present=False)
        overlap = [row("a","registry"), row("b","kernel"), row("c","unproved"),
                   dict(row("d","unsupported"), statement=None)]
        full = [*overlap[:2], row("c","kernel"), dict(row("d","kernel"),retainedOutput=0)]
        self.assertEqual(historical_replay(overlap,full),
                         dict(coverage={"registry":1,"kernel":3}, unresolved=[]))
        # Two maps can share a statement. Keep both in the review list.
        other = dict(overlap[2], widths=[[8,16]])
        partial = [*overlap[:3], full[3], other]
        self.assertEqual(historical_replay([*overlap,other],partial),
                         dict(coverage={"registry":1,"kernel":2,"unproved":2},
                              unresolved=[overlap[2],other]))
        # A new proof for c cannot compensate for losing b at the same count.
        with self.assertRaisesRegex(ValueError, "lost proof"):
            historical_replay(overlap, [overlap[0], row("b","unproved"), full[2], overlap[3]])
        for bad in [full[:-1], full[::-1], [full[0], dict(full[1],coverage="unproved"), *full[2:]],
                    [dict(full[0],statement="z"), *full[1:]],
                    [*full[:3], dict(full[3],retainedOutput=1)],
                    [*full[:2], dict(full[2],coverage="registry"), full[3]],
                    [*full[:2], dict(full[2],coverage="unsupported"), full[3]],
                    [*full[:2], dict(full[2],widths=[[8,16]]),full[3]]]:
            with self.assertRaises(ValueError):
                historical_replay(overlap,bad)
