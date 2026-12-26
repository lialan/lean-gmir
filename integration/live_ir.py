"""Extract IR test obligations using isolated builds of the two LLVM trees."""
import re
import subprocess

import compilers
import gisel
from live_slices import interleave, lane_arguments, riscv_select
from slices import OUTPUT, fresh_prefix
from worker import require


def definitions(text):
    """Index supported IR definitions by name and one-based line range."""
    result = {}
    lines = gisel.yaml_breaks(text).split("\n")
    active = None
    for number, line in enumerate(lines, 1):
        if re.match(r"\s*define\b", line):
            m = re.match(r"define [^@]*@([-\w.]+)\(.*\)[^{]*\{", line)
            require(m and active is None, "unsupported IR function header")
            active, start = m[1], number
            require(active not in result, "duplicate IR function")
            # A one-line body has no separate closing line.
            if not re.search(r"\}\s*$", line[m.end():].split(";", 1)[0]):
                continue
        elif active is None or not re.fullmatch(r"\s*\}\s*(?:;.*)?", line):
            continue
        result[active] = (range(start, number + 1), "\n".join(lines[start-1:number]))
        active = None
    require(active is None, "incomplete IR function")
    return result


def selected(index, changed):
    return {name: body for name, (span, body) in index.items()
            if changed is None or not changed.isdisjoint(span)}


def functions(text, changed):
    names = selected(definitions(text), changed)
    require(names, "no changed single-line IR function headers")
    return names


def builds(report, target, directory):
    cache = report.setdefault("compilers", {})
    if target not in cache:
        cache[target] = {}
        try:
            for side in ("main", "patchedTree"):
                revision = report[side]
                binary = compilers.compiler(revision, target, directory)
                cache[target][side] = dict(revision=revision, path=str(binary), sha256=gisel.sha(binary))
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            cache[target]["error"] = str(exc)
    if "error" in cache[target]:
        raise ValueError(cache[target]["error"])
    return cache[target]


def compare_function(definition, old, new, directory, target):
    # For a plain AAPCS64 narrow integer result the upper bits of W0
    # are unspecified. Keep the full register for extended return types.
    narrow = re.match(r"define (i8|i16) @", definition)
    triple = target["triple"]
    scope = None
    defined = set()
    if (old and new and old != new
            and re.fullmatch(r"amdgcn|amdgpu(?:[0-9]+(?:\.[0-9]+)?)?", triple.partition("-")[0])
            and any("@llvm.amdgcn.readfirstlane" in line for line in old + new)):
        try:
            require(old[-1] == new[-1], "different readfirstlane returns")
            old, left = lane_arguments(old)
            new, right = lane_arguments(new)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc))
        defined = left | right
        scope = "per-lane i32 arguments to terminal llvm.amdgcn.readfirstlane calls"
    if (narrow and re.fullmatch(r"aarch64-unknown-(?:unknown|none|linux)(?:-\w+)?", triple)
            and old and new and old != new):
        def truncate(lines):
            out = OUTPUT.fullmatch(lines[-2]) if len(lines) >= 2 else None
            if (not out or out[1] != "$w0" or out[3] != "i32"
                    or lines[-1] != "RET_ReallyLR implicit $w0"):
                return None
            reg = fresh_prefix(lines, "%result")
            return [*lines[:-2], f"{reg}:_({narrow[1]}) = G_TRUNC {out[2]}(i32)",
                    f"$w0 = COPY {reg}({narrow[1]})", lines[-1]]

        left, right = truncate(old), truncate(new)
        if left and right:
            old, new = left, right
            scope = f"plain AAPCS64 {narrow[1]} return, low bits of $w0"
    row = gisel.compare(old, new, directory, None, False, target["layout"],
                        triple=triple, forward=True)
    if defined and row["status"] == "NO_GMIR_CHANGE":
        return dict(status="UNSUPPORTED", reason="freeze needs a guarded slice")
    if scope and "boundary" in row:
        if defined:
            inputs = row["boundary"]["inputs"]
            if not defined.issubset(inputs):
                return dict(status="UNSUPPORTED", reason="missing freeze input")
            decl, body = row["obligation"].split("\n", 1)
            guards = [f"pre %in{i} defined" for i, name in enumerate(inputs) if name in defined]
            row["obligation"] = "\n".join([decl, *guards, body])
            scope += " with defined " + ", ".join(sorted(defined))
        row["boundary"]["scope"] = scope
        if row["status"] == "PENDING":
            row["status"] = "SLICE_PENDING"
    return row


def compare(run, path, flags, cut, names, binaries, report):
    sides = {}
    def compile_dump(side, stage, label):
        dest = path.with_name(f'{report["pr"]}-{len(report["runs"])}-{label}.mir')
        run[label], sides[label] = gisel.compile_side(
            binaries[side]["path"], flags, path, stage, dest, isolated=True)

    for side in binaries:
        compile_dump(side, cut, side)
    a, b = run["main"], run["patchedTree"]
    require("error" not in b and b["triple"] and b["layout"], "missing patched llc output or target")
    if "error" not in a:
        require(a["triple"] == b["triple"] and a["layout"] == b["layout"],
                "inconsistent compiler targets")
    run["functions"] = {}
    for name, definition in names.items():
        old, new = (sides[k].get(name) for k in ("main", "patchedTree"))
        row = compare_function(definition, old, new, path.parent, b)
        run["functions"][name] = row
        if not new:
            continue
        # A new legalization can leave main without a post-pass dump.
        # Compare the patched compiler with its own input independently.
        if (cut == "after-legalizer" and not old
                and not any(f.startswith("-stop-") for f in flags)):
            if "preLegalizer" not in sides:
                compile_dump("patchedTree", "legalizer", "preLegalizer")
            before = sides["preLegalizer"].get(name)
            if (before and run["preLegalizer"].get("triple") == b["triple"]
                    and run["preLegalizer"].get("layout") == b["layout"]):
                check = compare_function(definition, before, new, path.parent, b)
                row["reference"] = dict(check, source="patched llc before vs after legalizer")
        if (run["target"] == "RISCV" and cut in ("ir-translator", "legalizer")
                and re.search(r" = select <vscale ", definition)):
            try:
                rewrite, boundary = riscv_select(definition, new)
                row.update(reference=dict(status="SLICE_PENDING", obligation=rewrite,
                                          source="IR vs patched llc", boundary=boundary))
            except ValueError as exc:
                row.update(reference=dict(status="UNSUPPORTED", reason=str(exc), source="IR vs patched llc"))
        if (run["target"] == "AArch64" and cut == "legalizer" and b["layout"].startswith("e")
                and any("@llvm.aarch64.neon.st" in line for line in (old or []) + new)
                and not any(f.startswith("-stop-") for f in flags)):
            for side, body in (("main", old), ("patchedTree", new)):
                label = side + "Translator"
                if label not in sides:
                    compile_dump(side, "ir-translator", label)
                try:
                    rewrite, boundary = interleave(sides[label].get(name), body)
                    check = dict(status="SLICE_PENDING", obligation=rewrite, boundary=boundary)
                except ValueError as exc:
                    check = dict(status="UNSUPPORTED", reason=str(exc))
                row[side + "Store"] = dict(check, source=f"{side} IRTranslator vs pre-legalizer")


def analyze(report, file, path, text, changed, *, fresh=()):
    commands = list(gisel.runs(text))
    require(commands, "no explicit GlobalISel RUN")
    index = definitions(text)
    edited = selected(index, changed)
    whole = selected(index, None) if fresh else {}
    require(edited or whole, "no changed single-line IR function headers")
    for command in commands:
        names = whole if command in fresh else edited
        if not names:
            continue
        run = dict(file=file, input=path.name, command=command, source="main vs patched llc")
        try:
            flags = gisel.options(command)
            triple = gisel.ir_triple(flags, text)
            arch = triple.split("-")[0]
            target = {"aarch64": "AArch64", "arm64": "AArch64", "riscv32": "RISCV",
                      "riscv64": "RISCV", "x86_64": "X86", "arm": "ARM"}.get(arch)
            if arch.startswith(("amdgpu", "amdgcn")):
                target = "AMDGPU"
            require(target, "unsupported compiler target " + triple)
            binaries = builds(report, target, path.parent)
            for cut in gisel.cuts(flags, text, report["passHints"]):
                row = dict(run, cut=cut, target=target)
                try:
                    compare(row, path, flags, cut, names, binaries, report)
                except ValueError as exc:
                    row.update(status="UNSUPPORTED", reason=str(exc))
                report["runs"].append(row)
        except (ValueError, OSError, subprocess.SubprocessError) as exc:
            report["runs"].append(dict(run, status="UNSUPPORTED", reason=str(exc)))
