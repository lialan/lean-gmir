"""No process of a run stays after the run ends, for each cause of the end: a signal to gmir, to its process group, or to one process.

Each case starts one command and waits for Lean. Then it records the processes of the run, sends one signal and looks again. The list has
the processes with the variable STOP_CHILDREN of the run in their environment. Only Linux can tell a process that its parent ended."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
import legal_pairs

gm = ".lake/build/bin/gmir"
OLD, NEW, EVIDENCE = Path("stop-old.mir"), Path("stop-new.mir"), Path("stop-evidence")
# The product of two 32-bit values is not one of these numbers. The solver needs more than one minute for each.
NUMBERS = {"first": 12925633738429871479, "second": 13184742897359486227}
# name -> (the process that gets the signal, the signal)
CASES = {"term": ("gmir", signal.SIGTERM), "int": ("gmir", signal.SIGINT), "hup": ("gmir", signal.SIGHUP), "kill": ("gmir", signal.SIGKILL),
         "group": ("group", signal.SIGKILL), "driver": ("driver", signal.SIGKILL), "worker": ("worker", signal.SIGKILL),
         "bridge": ("bridge", signal.SIGKILL)}


def inputs():
    for side, path in enumerate((OLD, NEW)):
        functions = {}
        for name, number in NUMBERS.items():
            result = "%2:_(i32) = G_CONSTANT i32 1" if side else f"""%3:_(i64) = G_ZEXT %0(i32)
                %4:_(i64) = G_ZEXT %1(i32)
                %5:_(i64) = G_MUL %3, %4
                %6:_(i64) = G_CONSTANT i64 {number}
                %7:_(i1) = G_ICMP intpred(ne), %5(i64), %6
                %2:_(i32) = G_ZEXT %7(i1)"""
            functions[name] = f"""%0:_(i32) = COPY $vgpr0
                %1:_(i32) = COPY $vgpr1
                {result}
                $vgpr0 = COPY %2(i32)"""
        path.write_text(legal_pairs.text(functions))


def processes(mark):
    """(process, start time) -> (parent, command) of each process of the run that did not end."""
    found = {}
    for path in Path("/proc").glob("[0-9]*"):
        try:
            if f"STOP_CHILDREN={mark}".encode() not in (path / "environ").read_bytes().split(b"\0"):
                continue
            fields = (path / "stat").read_text().rsplit(")", 1)[1].split()
            if fields[0] not in "ZX":
                found[int(path.name), fields[19]] = int(fields[1]), (path / "cmdline").read_bytes().replace(b"\0", b" ").decode()
        except OSError:
            pass
    return found


def below(found, root):
    """The process root and each process that it started, directly or not."""
    ids = {root}
    while more := {key[0] for key, (parent, _) in found.items() if parent in ids} - ids:
        ids |= more
    return {key for key in found if key[0] in ids}


def kinds(found):
    """How many processes of each program."""
    names = ["bridge" if "lean_bridge" in command else os.path.basename(command.split(" ")[0]) for _, command in found.values()]
    return " ".join(f"{name}:{names.count(name)}" for name in sorted(set(names))) or "none"


def case(name, target, number, command, program="cadical", gmir=gm):
    """Return the processes before the signal and those that stay 2 seconds after it.

    If the program is Lean, its proof can be short. So the case stops it with SIGSTOP first, and then it cannot end without a SIGKILL."""
    mark = f"{os.getpid()}-{name}"

    def defaults():
        for each in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            signal.signal(each, signal.SIG_DFL)

    with open(f"stop-{name}.log", "wb") as log:
        child = subprocess.Popen([gmir, *map(str, command)], stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True,
                                 preexec_fn=defaults, env=dict(os.environ, GMIR_JOBS="4", STOP_CHILDREN=mark))
    try:
        end = time.monotonic() + 1800
        before = {}
        # A replay can also start Lean for the checks of the library, without this bridge.
        while not (any(text.split(" ")[0].endswith(f"/{program}") or text.startswith(f"{program} ") for _, text in before.values())
                   and any("lean_bridge.py kernel" in text for _, text in before.values())):
            assert child.poll() is None and time.monotonic() < end, (name, child.poll(), Path(f"stop-{name}.log").read_text())
            time.sleep(0.1)
            before = processes(mark)
        bridge = next(key[0] for key, (_, text) in before.items() if "lean_bridge.py kernel" in text)
        # A worker is a child of the driver. Between it and the bridge can be a process that watches the bridge.
        parents = {key[0]: parent for key, (parent, _) in before.items()}
        driver = next(pid for pid, parent in parents.items() if parent == child.pid)
        worker = bridge
        while parents[worker] != driver:
            worker = parents[worker]
        victim = {"gmir": child.pid, "group": child.pid, "driver": driver, "worker": worker, "bridge": bridge}[target]
        if program == "lean":
            os.kill(next(key[0] for key, (_, text) in before.items() if text.startswith("lean ")), signal.SIGSTOP)
        # A run continues without one worker or one bridge, so only their processes must end.
        doomed = below(before, victim) if target in ("worker", "bridge") else None
        (os.killpg if target == "group" else os.kill)(victim, number)
        time.sleep(2)
        child.poll()
        after = processes(mark)
        if doomed is not None:
            before = {key: before[key] for key in doomed}
            after = {key: after[key] for key in doomed & after.keys()}
        print(f"{name}: before {kinds(before)}; after 2 seconds {kinds(after)}", flush=True)
        return before, after
    finally:
        # A test that fails must not leave a process.
        for _ in range(100):
            if not (rest := processes(mark)):
                break
            for pid, _ in rest:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            time.sleep(0.1)
        child.wait()


if sys.platform != "linux":
    print("only Linux stops the processes of a run that a signal ends")
elif sys.argv[1] == "prove":
    inputs()
    for name, (target, number) in CASES.items():
        before, after = case(name, target, number, ["diff", OLD, NEW, "--forward", "--lean-seconds", 600, "--output", f"stop-{name}"])
        assert len(before) > 3 and not after, (name, after)
    # A replay makes no model, and isolated.sh removes the program mir before the second phase. So make the evidence here.
    for path, operands in ((OLD, "%0, %1"), (NEW, "%1, %0")):
        path.write_text(legal_pairs.text({"sum": f"""%0:_(i32) = COPY $vgpr0
                %1:_(i32) = COPY $vgpr1
                %2:_(i32) = G_ADD {operands}
                $vgpr0 = COPY %2(i32)"""}))
    subprocess.run([gm, "diff", OLD, NEW, "--output", EVIDENCE], check=True, stdout=subprocess.DEVNULL)
else:
    # A replay gives each claim to Lean again.
    for name, number in (("replay-term", signal.SIGTERM), ("replay-kill", signal.SIGKILL)):
        before, after = case(name, "gmir", number, ["replay", "--strict", "--evidence", EVIDENCE], program="lean")
        assert len(before) > 3 and not after, (name, after)
    print("No process of a run stays after a signal")
