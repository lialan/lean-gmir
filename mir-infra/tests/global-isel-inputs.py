"""List pinned GlobalISel .ll inputs for mir-files.sh without executing RUN lines."""

from pathlib import Path
import re
import shlex
import sys

from lit import TestRunner


# Include explicit GlobalISel requests outside the usual test directories.
# Match the complete option so that -global-isel=0 and -global-isel-abort
# do not select a SelectionDAG run.
global_isel = re.compile(
    r"(?<!\S)--?(?:global-isel(?:=1|=true)?|"
    r"stop-(?:before|after)=(?:ir-translator|legalizer|reg-bank-select|instruction-select))(?!\S)"
)


def run_lines(source):
    return [
        re.fullmatch(TestRunner.kPdbgRegex, line.command)[2].strip()
        for line in TestRunner._parseKeywords(str(source))["RUN:"]
        if isinstance(line, TestRunner.CommandDirective)
    ]


# For explicit later stops keep each target configuration and its FileCheck
# prefixes. Never execute a RUN line or forward arbitrary options to llc.
stop = re.compile(
    r"(?<!\S)--?stop-(before|after)=(legalizer|reg-bank-select|instruction-select|"
    r"amdgpu-reg-bank-legalize|localizer|aarch64-(?:pre|post)legalizer-combiner|"
    r"riscv-prelegalizer-combiner)(?!\S)"
)


def stopped_runs(source):
    pairs = {}
    for line in run_lines(source):
        match = stop.search(line)
        if not match:
            continue
        side, stage = match.groups()
        llc, check = line.split("|")
        args = shlex.split(llc)
        if args[0] != "llc":
            raise ValueError(f"{source}: unexpected command {llc}")
        flags = []
        options = iter(args[1:])
        for arg in options:
            if arg in (
                "%s",
                "-o",
                "-",
                "<",
                "2>&1",
                match[0],
                "-global-isel-abort=1",
                "-global-isel-abort=2",
            ):
                continue
            if arg in ("-global-isel", "-global-isel=1", "-global-isel=true"):
                flags.extend(["-global-isel", "-global-isel-abort=1"])
                continue
            if arg == "-mtriple":
                arg += "=" + next(options)
            if not re.fullmatch(
                r"-(?:O[01]|simplify-mir|regbankselect-(?:fast|greedy)|"
                r"debugify-and-strip-all-safe|verify-machineinstrs|force-legal-indexing|"
                r"amdgpu-global-isel-new-legality|(?:mtriple|mattr|mcpu|"
                r"amdgpu-atomic-optimizer-strategy|amdgpu-enable-remove-incompatible-functions|"
                r"amdgpu-enable-vopd)=[-a-zA-Z0-9_+.,]+)",
                arg,
            ):
                raise ValueError(f"{source}: unexpected llc option {arg}")
            flags.append(arg)
        args = shlex.split(check)
        args.remove("%s")
        if args[0] != "FileCheck" or len(args) > 2:
            raise ValueError(f"{source}: unexpected check {check}")
        prefix = args[1] if len(args) == 2 else "--check-prefix=CHECK"
        if not re.fullmatch(r"--?check-prefix(?:es)?=[-a-zA-Z0-9_,]+", prefix):
            raise ValueError(f"{source}: unexpected prefix {prefix}")
        key = stage, " ".join(flags)
        checks = pairs.setdefault(key, {})
        if side in checks:
            raise ValueError(f"{source}: duplicate {side} check for {key}")
        checks[side] = prefix
    for (stage, flags), checks in pairs.items():
        yield stage, checks.get("before", ""), checks.get("after", ""), flags


def arguments(source, outside):
    commands = run_lines(source)
    runs = [cmd for cmd in commands if "llc " in cmd]
    if outside:
        runs = [r for r in runs if global_isel.search(r)]
        if not runs:
            return None
    if not runs:
        raise ValueError(f"{source}: missing llc RUN line")
    run = next((r for r in runs if not r.startswith("not ")), runs[0])
    # Some tests pass the triple to opt before piping IR to llc.
    options = {}
    features = []
    args = iter(shlex.split(run))
    for arg in args:
        key, sep, value = arg.lstrip("-").partition("=")
        if arg in (
            "-O0",
            "-O1",
            "-O2",
            "-O3",
            "-simplify-mir",
            "-aarch64-enable-gisel-sve",
            "-arm64ec-generate-thunks=false",
        ):
            options[key] = arg
        elif key in (
            "mtriple",
            "mcpu",
            "march",
            "code-model",
            "relocation-model",
            "mattr",
            "target-abi",
            "spirv-ext",
            "aarch64-enable-gisel-sve",
        ):
            if not sep:
                value = next(args)
            if not re.fullmatch(r"[-a-zA-Z0-9_+.,]+", value):
                raise ValueError(f"{source}: unexpected {key} value {value}")
            if key == "mattr":
                features.append(value)
                value = ",".join(features)
            options[key] = f"-{key}={value}"
    # Use the experimental SVE translator for scalable AArch64 IR.
    if outside and "AArch64" in source.parts and b"vscale" in source.read_bytes():
        options.setdefault("aarch64-enable-gisel-sve", "-aarch64-enable-gisel-sve=1")
    prep = "none"
    setup = run if run.startswith("sed ") else commands[0]
    if setup.startswith("sed "):
        args = shlex.split(setup)
        prep = args[2] if args[1] == "-e" else args[1]
        if not re.fullmatch(r"s/\w+/\w+/g?", prep):
            raise ValueError(f"{source}: unexpected input substitution {prep}")
    elif "split-file" in commands[0]:
        part = re.search(r" (?:%t/)?([\w.-]+\.ll)(?= |$)", run)
        if not part:
            raise ValueError(f"{source}: missing split input in {run}")
        prep = part[1]
    return prep, *options.values()


root = Path(sys.argv[1])
if sys.argv[2:] == ["--stops"]:
    for source in sorted(root.rglob("*.ll")):
        if b"-stop-" in source.read_bytes():
            for args in stopped_runs(source):
                print(source.relative_to(root).with_suffix(""), *args, sep="|")
    sys.exit()

outside = sys.argv[2:] == ["--outside"]
manifest = "mir-outside-failures.txt" if outside else "mir-failed-isel.txt"
failed = {}
for line in Path(__file__).with_name(manifest).read_text().splitlines():
    name, functions = line.split(maxsplit=1)
    if name in failed:
        raise ValueError(f"duplicate failure case: {name}")
    failed[name] = functions

for source in sorted(root.glob("**/*.ll" if outside else "*/GlobalISel/**/*.ll")):
    path = source.relative_to(root)
    if path.parts[0] == "Generic" or path == Path(
        "AMDGPU/GlobalISel/inline-asm-mismatched-size.ll"
    ):
        continue  # Checked separately by mir-files.sh.
    if outside:
        if path.parts[1] == "GlobalISel":
            continue
        text = source.read_bytes()
        if b"-global-isel" not in text and b"-stop-" not in text:
            continue
    args = arguments(source, outside)
    if args is None:
        continue
    name = str(path.with_suffix(""))
    prep, *flags = args
    print(name, prep, failed.pop(name, ""), " ".join(flags), sep="|")
if failed:
    raise ValueError(f"unused failure cases: {sorted(failed)}")
