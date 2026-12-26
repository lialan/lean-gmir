"""Evidence beyond MIR expectations. Diagnostic rows never count as proofs."""
import hashlib
import re
import subprocess

import compilers
import gisel
import live_ir
from mir import REGISTER
from worker import require


def link_reports(reports):
    """Expose shared test inputs without conflating distinct compiler pairs."""
    heads = {r["head"]: r["pr"] for r in reports if "head" in r}
    seen, obligations = {}, set()
    prevented, invalid, refuted = [], [], []
    for r in reports:
        if r.get("base") in heads:
            r["basePR"] = heads[r["base"]]
        for run in r["runs"]:
            if "input" in run:
                key = (run["file"], run["input"])
                first = seen.setdefault(key, r["pr"])
                if first != r["pr"]:
                    run["sharedInputWith"] = first
            for name, fn in run.get("functions", {}).items():
                comparison = fn.get("compilerComparison", {})
                for row in [fn, *(comparison[k] for k in ("inputToOld", "inputToNew", "oldToNew")
                                   if k in comparison), *(fn[k] for k in ("reference", "mainStore", "patchedTreeStore")
                                                        if k in fn)]:
                    if sha := row.get("forward", {}).get("rewriteSHA256"):
                        obligations.add(sha)
                old, new = comparison.get("inputToOld", {}), comparison.get("inputToNew", {})
                key = (r["pr"], run["file"], name)
                if comparison.get("oldDiagnostic") and not comparison.get("newDiagnostic"):
                    invalid.append(key)
                if old.get("forward", {}).get("status") == "REFUTED":
                    refuted.append(key)
                if (new.get("status") == "NO_GMIR_CHANGE" and
                        (comparison.get("oldDiagnostic") or old.get("forward", {}).get("status") == "REFUTED")):
                    comparison["classification"] = "PREVENTED_REWRITE"
                    prevented.append(key)
    return dict(uniqueInputs=len(seen), uniqueForwardRewrites=len(obligations),
                preventedRewrites=sorted(set(prevented)), oldInvalidFields=sorted(set(invalid)),
                oldRefutations=sorted(set(refuted)))


def non_value(item, text):
    """Recognize edits confined to debug records or LegalizerInfo diagnostics."""
    changed = [s[1:].strip() for s in item.get("patch", "").split("\n") if s.startswith(("+", "-"))]
    if not changed or item["status"] != "modified":
        return None
    if (all(s.startswith("# DEBUG") for s in changed)
            and "-debug-only=legalizer-info" in text and "-verbose-gisel-verify-legalizer-info" in text):
        return "LegalizerInfo diagnostics only"
    if (any(s.startswith("DBG_VALUE ") for s in changed) and
            all(re.match(r"(?:;\s*CHECK(?:-NEXT)?:\s+)?DBG_VALUE |!\d+ = !DILocalVariable\(", s)
                for s in changed)):
        return "debug metadata only"
    return None


# Keep source offsets stable while ignoring braces and macros in C++ literals.
CPP_TRIVIA = re.compile(
    r'//[^\n]*|/\*.*?(?:\*/|\Z)|R"([^\s()\\]{0,16})\(.*?\)\1"|'
    r'"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', re.S)
GTEST = re.compile(r"^[ \t]*TEST(?:_F)?\s*\(\s*(\w+)\s*,\s*(\w+)\s*\)\s*\{", re.M | re.ASCII)


def changed_cases(lines, edits):
    """Associate changed lines with their enclosing fixture on either side."""
    from bisect import bisect_right
    source = "\n".join(line for _, line in lines)
    starts = [0, *(m.end() for m in re.finditer("\n", source))]
    clean = CPP_TRIVIA.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), source)
    for match in GTEST.finditer(clean):
        depth = 1
        for brace in re.compile("[{}]").finditer(clean, match.end()):
            depth += 1 if brace[0] == "{" else -1
            if depth == 0:
                break
        first = bisect_right(starts, match.start()) - 1
        end = len(lines) if depth else bisect_right(starts, brace.start())
        yield match.groups(), any(pos in edits for pos, _ in lines[first:end])


def unit_tests(item, report, directory, *, selection=None):
    """Run concrete changed GlobalISel gtests in the patched tree."""
    if selection is None:
        names = GTEST.findall("\n".join(line[1:] for line in item.get("patch", "").split("\n")
                                       if line.startswith("+")))
    else:
        added, lines, old = selection
        deleted = {case for case, edited in changed_cases(old, {None}) if edited}
        names = [case for case, edited in changed_cases(list(enumerate(lines, 1)), added)
                 if edited or case in deleted]
    if not names:
        return False
    for suite, test in dict.fromkeys(names):
        case = suite + "." + test
        row = dict(file=item["filename"], test=case, source="LLVM unit test",
                   status="SKIPPED", reason="concrete regression check only")
        report["runs"].append(row)
        try:
            revision = report["patchedTree"]
            if "_tools" in report:
                tool = live_ir.trusted_tool(report, revision, "GlobalISelTests")
                cmd = [tool["path"]]
            else:
                backend = "AMDGPU" if suite.startswith("AMDGPU") else "AArch64"
                binary = compilers.compiler(revision, backend, directory, tests=True)
                tool = dict(revision=revision, sha256=gisel.sha(binary))
                cmd = [*compilers.sandbox(), "--ro-bind", str(binary), "/test", "--chdir", "/tmp", "--", "/test"]
            row["tool"] = tool
            proc = subprocess.run([*cmd, "--gtest_color=no", "--gtest_filter=" + case],
                                  capture_output=True, timeout=90, cwd=directory)
            tag = hashlib.sha256(item["filename"].encode()).hexdigest()[:16]
            log = directory/f'{report["pr"]}-{tag}-{case}.log'
            log.write_bytes(proc.stdout + proc.stderr)
            row["log"] = log.name
            require(proc.returncode == 0, "GlobalISelTests failed")
            events = [m.groups() for line in proc.stdout.splitlines()
                      if (m := re.fullmatch(rb"\[ +(RUN|OK|FAILED|SKIPPED) +\] (\S+)(?: .*)?", line))]
            require(events == [(b"RUN", case.encode()), (b"OK", case.encode())],
                    "test missing, skipped or unexpected gtest transcript")
            row["regression"] = "PASSED"
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            row.update(status="TOOL_ERROR", stage="GlobalISelTests", reason=str(exc))
    return True


def invalid_field(body):
    constants = {}
    for line in body:
        if m := re.fullmatch(rf"({REGISTER}):_\((i\d+)\) = G_CONSTANT \2 (-?\d+)", line):
            constants[m[1]] = int(m[3])
        if m := re.fullmatch(rf"{REGISTER}:_\(i(\d+)\) = (G_[US]BFX) {REGISTER}(?:\(i\d+\))?, "
                             rf"({REGISTER})(?:\(i\d+\))?, ({REGISTER})(?:\(i\d+\))?", line):
            pos, width = constants.get(m[3]), constants.get(m[4])
            if width == 0:
                return m[2] + " has zero width"
            if None not in (pos, width) and (min(pos, width) < 0 or pos + width > int(m[1])):
                return m[2] + " range exceeds source width"


def compiler_flags(args, tool):
    """Use the build's explicit rule ID only for release binaries without rule names."""
    result = []
    for arg in args:
        key, _, value = arg.partition("=")
        if key.lstrip("-") in gisel.COMBINERS and value in tool.get("rules", {}):
            number = tool["rules"][value]
            require(type(number) is int and 0 <= number < 2**31, "invalid compiler rule ID")
            arg = key + "=" + str(number)
        result.append(arg)
    return result


def compare_outputs(report, run, path, text, bodies, compare):
    """Replay a single supported pass on the same fixture in both builds."""
    command = run["command"]
    triple = run["triple"]
    arch = triple.partition("-")[0]
    flags = gisel.options(command, mir=True, expectation=True, embedded_arch=arch)
    stage = next(x for x in flags if x.startswith(("-run-pass=", "-passes=")))
    if any(flag.lstrip("-").partition("=")[0] in gisel.MIR_CONTROLS for flag in flags):
        return
    # Only execute the exact allowlisted pipelines. Expectation parsing is broader.
    tokens = gisel.llc_tokens(command)
    key, value = stage.split("=", 1)
    if not any("-" + t.lstrip("-") == stage or
               ("-" + t.lstrip("-") == key and tokens[i+1:i+2] == [value])
               for i, t in enumerate(tokens)):
        return
    if arch not in ("aarch64", "arm64") or stage.split("=")[1] not in {
            "aarch64-postlegalizer-combiner", "aarch64-prelegalizer-combiner"}:
        return
    if any(a.split("=")[0].lstrip("-") in gisel.COMBINERS and
           a.partition("=")[2] not in gisel.RUN_RULES.get(stage.partition("=")[2], ()) for a in flags):
        return
    requirements = re.findall(r"^[ \t]*#[ \t]*REQUIRES:(.*)",
                              gisel.yaml_breaks(text.removeprefix("\ufeff")), re.M)
    assertions = any(part.strip() == "asserts" for line in requirements for part in line.split(","))
    pair = live_ir.builds(report, "AArch64", path.parent, assertions=assertions)
    embedded = gisel.target_fields(text, indicators=True)["layout"]
    outputs, errors = {}, []
    for side, tool in pair.items():
        dest = path.with_name(f'{report["pr"]}-{len(report["runs"])}-{side}.mir')
        args = compiler_flags(flags, tool)
        try:
            info, outputs[side] = gisel.compile_side(tool["path"], args, path, stage, dest,
                                                      isolated=not tool.get("trustedLocal"))
        except (ValueError, subprocess.SubprocessError) as exc:
            info, outputs[side] = dict(error=str(exc)), {}
        run[side] = info
        if "error" in info:
            errors.append(side + ": " + info["error"])
            continue
        require(info["triple"].partition("-")[0] in ("arm64", "aarch64"), "unexpected MIR target")
        require(gisel.byte_order(info["layout"]) is True, "expected little-endian AArch64")
        gisel.check_p0_layout(info["layout"])
        require(not embedded or embedded == info["layout"], "inconsistent fixture and compiler layouts")
    if errors:
        run.update(status="TOOL_ERROR", stage="MIR comparison", reason="; ".join(errors))
    else:
        require(run["main"]["layout"] == run["patchedTree"]["layout"] and
                run["main"]["triple"] == run["patchedTree"]["triple"], "inconsistent MIR targets")

    def checked(left, right):
        try:
            return compare(left, right)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc))

    for name, before in bodies.items():
        old, new = (outputs[k].get(name) for k in ("main", "patchedTree"))
        comparison = {}
        run["functions"][name]["compilerComparison"] = comparison
        for side, key in (("main", "inputToOld"), ("patchedTree", "inputToNew")):
            if "error" in run[side]:
                continue  # Count the compiler failure once at RUN scope.
            body = outputs[side].get(name)
            if body:
                comparison[key] = checked(before, body)
            else:
                why = "unsupported MIR stage" if name in outputs[side] else "missing MIR output"
                comparison[key] = dict(status="UNSUPPORTED", reason=f"{side}: {why} for {name}")
        if old and new:
            comparison.update(changed=old != new, oldToNew=checked(old, new))
        for key, body in (("oldDiagnostic", old), ("newDiagnostic", new)):
            if body and (reason := invalid_field(body)):
                comparison[key] = reason


def diagnostic_test(report, run, path):
    """Replay allowlisted non-value fixtures if trusted FileCheck tools are supplied."""
    import shlex

    revision = report["patchedTree"]
    manifest = report.get("_tools")
    targets = manifest.get(revision) if isinstance(manifest, dict) else None
    if not isinstance(targets, dict) or "FileCheck" not in targets:
        return
    try:
        cmd = run["command"]
        tokens = gisel.llc_tokens(cmd)
        checks = shlex.split(cmd.partition("|")[2])
        require(len(checks) == 3 and checks[:2] == ["FileCheck", "%s"]
                and re.fullmatch(r"--?check-prefix(?:es)?=[a-zA-Z0-9_-]+(?:,[a-zA-Z0-9_-]+)*", checks[2]),
                "unsupported diagnostic FileCheck")
        if run["reason"] == "debug metadata only":
            target = "AArch64"
            stage = "aarch64-O0-prelegalizer-combiner"
            require(len(tokens) == 7 and tokens[:3] == ["llc", "-global-isel=1", "-O0"]
                    and tokens[3] in ("-run-pass=" + stage, "-passes=" + gisel.LIBCALL.format(stage))
                    and tokens[4:] == ["%s", "-o", "-"], "unsupported debug pass")
        else:
            triples = {"-mtriple=aarch64--": ("AArch64-assert", "-mcpu=cortex-a75"),
                       "-mtriple=riscv32--": ("RISCV-assert", "-mattr=+m,+zbb,+zfh,+v"),
                       "-mtriple=riscv64--": ("RISCV-assert", "-mattr=+m,+zbb,+zfh,+v")}
            require(len(tokens) >= 8 and tokens[1] in triples, "unsupported diagnostic target")
            target, cpu = triples[tokens[1]]
            require(tokens[:4] == ["llc", tokens[1], "-run-pass=legalizer", "%s"]
                    and tokens[4:-4] in ([], ["-debug-only=legalizer-info", "-verbose-gisel-verify-legalizer-info"])
                    and tokens[-4:] == [cpu, "-o", "-", "2>&1"], "unsupported legalizer flags")
            if target not in targets:
                run["regression"] = "NO_ASSERT_BUILD"
                return
        binary = live_ir.trusted_tool(report, revision, target)
        checker = live_ir.trusted_tool(report, revision, "FileCheck")
        run.update(compiler=binary, fileCheck=checker)
        args = [str(path) if s == "%s" else s for s in tokens[1:] if s != "2>&1"]
        output = subprocess.run([binary["path"], *args], stdout=subprocess.PIPE, timeout=90,
                                stderr=subprocess.STDOUT if "2>&1" in tokens else subprocess.PIPE, cwd=path.parent)
        require(output.returncode == 0, "diagnostic llc failed")
        result = subprocess.run([checker["path"], str(path), checks[2]], input=output.stdout,
                                capture_output=True, cwd=path.parent, timeout=90)
        require(result.returncode == 0, "FileCheck failed: " + result.stderr.decode(errors="replace")[:600])
        run["regression"] = "PASSED"
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        run.update(status="TOOL_ERROR", stage="diagnostic regression", reason=str(exc))
