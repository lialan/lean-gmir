"""List pinned GlobalISel .ll inputs for mir-files.sh without executing RUN lines."""

from pathlib import Path
import re
import shlex
import sys

from lit import TestRunner


def arguments(source):
    commands = [
        re.fullmatch(TestRunner.kPdbgRegex, line.command)[2].strip()
        for line in TestRunner._parseKeywords(str(source))["RUN:"]
        if isinstance(line, TestRunner.CommandDirective)
    ]
    runs = [cmd for cmd in commands if "llc " in cmd]
    if not runs:
        raise ValueError(f"{source}: missing llc RUN line")
    run = next((r for r in runs if not r.startswith("not ")), runs[0])
    # Some tests pass the triple to opt before piping IR to llc.
    options = {}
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
        ):
            options[key] = arg
        elif key in (
            "mtriple",
            "mcpu",
            "mattr",
            "target-abi",
            "spirv-ext",
            "aarch64-enable-gisel-sve",
        ):
            if not sep:
                value = next(args)
            if not re.fullmatch(r"[-a-zA-Z0-9_+.,]+", value):
                raise ValueError(f"{source}: unexpected {key} value {value}")
            options[key] = f"-{key}={value}"
    prep = "none"
    if commands[0].startswith("sed "):
        prep = shlex.split(commands[0])[1]
        if not re.fullmatch(r"s/\w+/\w+/g", prep):
            raise ValueError(f"{source}: unexpected input substitution {prep}")
    elif "split-file" in commands[0]:
        prep = "split"
    return prep, *options.values()


failed = {}
for line in Path(__file__).with_name("mir-failed-isel.txt").read_text().splitlines():
    name, functions = line.split(maxsplit=1)
    if name in failed:
        raise ValueError(f"duplicate failedISel case: {name}")
    failed[name] = functions

root = Path(sys.argv[1])
for source in sorted(root.glob("*/GlobalISel/**/*.ll")):
    path = source.relative_to(root)
    if path.parts[0] == "Generic" or path == Path(
        "AMDGPU/GlobalISel/inline-asm-mismatched-size.ll"
    ):
        continue  # Checked separately by mir-files.sh.
    name = str(path.with_suffix(""))
    prep, *flags = arguments(source)
    print(name, prep, failed.pop(name, ""), " ".join(flags), sep="|")
if failed:
    raise ValueError(f"unused failedISel cases: {sorted(failed)}")
