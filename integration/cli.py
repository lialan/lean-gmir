"""Command line for the standalone GMIR checker."""
import os
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from dependencies import ensure_region_core
from worker import evaluate_for
from mir import Invalid, Unsupported, evaluate_inputs, read_rewrite, parse
from proof import Rejected, prove_batch, replay_many


def run():
    parser = argparse.ArgumentParser(prog="gmir")
    commands = parser.add_subparsers(dest="command", required=True)
    for cmd in ("check", "eval", "prove", "replay", "export-lean"):
        p = commands.add_parser(cmd)
        p.add_argument("file", type=Path, nargs="?" if cmd == "replay" else None)
        if cmd == "eval":
            p.add_argument("--inputs", type=Path, required=True)
        if cmd == "replay":
            p.add_argument("--rewrite", type=Path, help="require the exact original MIR file")
            p.add_argument("--evidence", type=Path, help="replay region evidence from a directory")
            p.add_argument("--strict", action="store_true", help="rebuild every binding of the evidence")
        if cmd == "prove":
            p.add_argument("--certificate", type=Path)
    p = commands.add_parser("analyze", help="read ValueTracking reports and MIR dumps")
    p.add_argument("dumps", type=Path, nargs="+")
    p.add_argument("--llc", type=Path, help="run both ValueTracking printers on YAML MIR")
    p.add_argument("--integer-only", action="store_true", help="skip the llc FP class printer")
    p.add_argument("--mtriple", help="target triple for llc")
    p.add_argument("--function", help="select one machine function")
    p.add_argument("--pass", dest="pass_name", help="select a machine pass by its printed ID")
    p.add_argument("--rewrite", type=Path, help="print a rewrite with matching live-in facts")
    p = commands.add_parser("verify", help="verify GMIR rewrites or extract changes from LLVM PRs")
    inputs = p.add_mutually_exclusive_group(required=True)
    inputs.add_argument("files", nargs="*", type=Path, help="standalone GMIR rewrite files")
    inputs.add_argument("--pr", nargs="+", metavar="NUMBER", help="check the full LLVM patch and verify changed CodeGen .mir and .ll tests")
    p.add_argument("--pr-tools", type=Path, help="trusted local compiler manifest for --pr (runs listed tools outside bubblewrap)")
    p.add_argument("--base-llc", type=Path, help="compare actual output using a base build")
    p.add_argument("--head-llc", type=Path, help="compare actual output using a patched build")
    p.add_argument("--output", type=Path, help="new directory for report.json and evidence")
    p = commands.add_parser("validate", help="check LLVM IR against an IRTranslator dump")
    p.add_argument("ir", type=Path)
    p.add_argument("dump", type=Path)
    p.add_argument("--output", type=Path, help="new evidence directory")
    p = commands.add_parser("diff", help="compare two LLVM YAML MIR dumps")
    p.add_argument("before", type=Path)
    p.add_argument("after", type=Path)
    p.add_argument("--output", type=Path, help="new evidence directory")
    p.add_argument("--diff-only", action="store_true")
    p.add_argument("--forward", action="store_true", help="check only before-to-after refinement")
    p.add_argument("--no-cache", action="store_true", help="do not use the proof cache in GMIR_CACHE")
    p = commands.add_parser("pass", help="check forward refinement across a GlobalISel pass")
    p.add_argument("sources", nargs="+", help="LLVM PR number or local .mir or .ll files")
    p.add_argument("--pass", dest="pass_name", help="for .ll inputs, capture one named GlobalISel machine pass")
    p.add_argument("--llc", type=Path, required=True)
    p.add_argument("--run", help="llc command to use in place of the RUN lines")
    p.add_argument("--output", type=Path, help="new evidence directory")
    p.add_argument("--diff-only", action="store_true")
    p.add_argument("--no-cache", action="store_true", help="do not use the proof cache in GMIR_CACHE")
    p = commands.add_parser("offline", help="check saved snapshots of one or more pass instances")
    p.add_argument("directory", type=Path, help="directory with capture.json or a captures list")
    p.add_argument("--output", type=Path, help="new evidence directory")
    p.add_argument("--no-cache", action="store_true", help="do not use the proof cache in GMIR_CACHE")
    p = commands.add_parser("review", help="compare GlobalISel tests with two llc builds")
    p.add_argument("sources", nargs="+", help="LLVM PR number or local .ll/.mir files")
    p.add_argument("--base-llc", type=Path, required=True)
    p.add_argument("--head-llc", type=Path, required=True)
    p.add_argument("--output", type=Path, help="new evidence directory")
    p.add_argument("--diff-only", action="store_true")
    ensure_region_core()
    from region_core.profiles import REQUESTS
    for name in ("diff", "pass", "offline"):
        commands.choices[name].add_argument("--semantic-profile", choices=REQUESTS, default="auto",
                                           help="require a reviewed profile on both snapshots (default: auto)")
        mode = commands.choices[name].add_mutually_exclusive_group()
        mode.add_argument("--kernel-only", action="store_true",
                          help="function theorems are checked by the kernel alone (default)")
        mode.add_argument("--compiled", action="store_true",
                          help="development mode: screen with compiled code; no row becomes PROVED")
        commands.choices[name].add_argument(
            "--total", action="store_true",
            help="prove total_on_admissible_inputs: the old function returns on each defined input")
    for name in ("prove", "verify"):
        commands.choices[name].add_argument("--equiv", action="store_true", help="check both directions")
        commands.choices[name].add_argument("--explain", action="store_true", help="include search diagnostics")
    for name in ("verify", "pass", "diff", "offline", "review", "validate", "prove"):
        commands.choices[name].add_argument("--strict-ci", action="store_true",
                                           help="exit zero only for a fully proved scope")
    args = parser.parse_args()
    result = dispatch(args, parser)
    if getattr(args, "strict_ci", False):
        from verdict import EXIT
        print(json.dumps(result))
        sys.exit(EXIT[result["summary"]["verdict"]])
    return result


def dispatch(args, parser):
    if getattr(args, "compiled", False):
        os.environ["GMIR_TRANSPORT"] = "compiled-checker"
    if getattr(args, "total", False):
        os.environ["GMIR_CONCLUSION"] = "total_on_admissible_inputs"
    if args.command in ("verify", "replay"):
        # These commands never use the library cache of the tests.
        from library_cache import disable
        disable()
    if args.command == "analyze":
        from analysis import analyze
        return analyze(args)
    if args.command == "verify":
        if args.pr_tools and (not args.pr or args.base_llc or args.head_llc):
            parser.error("--pr-tools requires --pr without --base-llc or --head-llc")
        if args.base_llc or args.head_llc:
            if not (args.pr and len(args.pr) == 1 and args.base_llc and args.head_llc):
                parser.error("supply both llc builds with one --pr")
        if args.pr:
            if any(not n.isascii() or not n.isdecimal() or n.startswith("0") for n in args.pr):
                parser.error("expected positive PR numbers")
            if args.base_llc:
                from gisel import review
                args.sources, args.diff_only = args.pr, False
                return review(args)
            from live_pr import run
            return run(args)
        from verify import run_verification
        return run_verification(args)
    if args.command == "validate":
        from gisel import validate
        return validate(args)
    if args.command == "diff":
        from gisel import diff
        return diff(args)
    if args.command in ("review", "pass"):
        from gisel import review
        return review(args)
    if args.command == "offline":
        from offline import run as offline
        return offline(args)
    if args.command == "replay" and args.evidence:
        if args.file or args.rewrite or not args.strict:
            parser.error("--evidence requires --strict and no certificate")
        from region_replay import strict
        return strict(args.evidence)
    if args.file is None:
        parser.error("expected a certificate or --evidence")
    data = args.file.read_bytes()
    if args.command == "replay":
        from verify import require_complete
        try:
            text = parse(data.decode())["body"]["rewrite"]
        except (Invalid, UnicodeError, KeyError, TypeError):
            text = None     # `replay_many` gives the reason.
        if type(text) is str:
            # The certificate of a region is no verdict without the function claim.
            require_complete(text)
        return replay_many([(data, args.rewrite.read_bytes() if args.rewrite else None)])[0]
    if args.command == "prove":
        return prove(args, data)
    text = data.decode()
    names, dag, layout = read_rewrite(text)
    metadata = dict(layout=layout) if layout else {}
    if args.command == "check":
        return dict(status="CHECKED", dag=dag, **metadata)
    if args.command == "eval":
        if "model" in dag or "freeze" in dag:
            raise Unsupported("evaluation requires quantified choices or lanes")
        bindings = parse(args.inputs.read_bytes().decode())
        result = evaluate_for("user-eval", bindings, lambda: evaluate_inputs(names, dag, layout, bindings))
        # The values do not depend on the limit of a proof.
        shown = {k: v for k, v in (layout or {}).items() if k != "moreResults"}
        return dict(status="EVALUATED", **result, **(dict(layout=shown) if shown else {}))
    if args.command == "export-lean":
        from verify import require_complete
        require_complete(text)
        return prove_batch([(text, names, dag, layout)])[0][0]
    parser.error("unsupported command")


def prove(args, data):
    from verify import run_verification
    with tempfile.TemporaryDirectory() as tmp:
        args.files, args.output = [args.file], Path(tmp) / "out"
        report = run_verification(args)
        row, = report["results"]
        if row.get("certificate"):
            raw = (args.output / row["certificate"]).read_bytes()
            result = row if args.equiv else replay_many([(raw, data)])[0]
            if result is not row and "libraryCheck" in row:
                # The replay in `run_verification` used a stored library check. The replay above ran a real one.
                result["firstReplay"] = dict(libraryCheck=row["libraryCheck"])
            if args.explain:
                result["explain"] = row.get("explain", [])
            if args.certificate:
                with args.certificate.open("xb") as out:
                    out.write(raw)
                result["certificate"] = str(args.certificate)
            else:
                result["certificate"] = json.loads(raw)
        else:
            result = row
        return dict(result, summary=report["summary"])


if __name__ == "__main__":
    try:
        result = run()
        print(result if isinstance(result, str) else json.dumps(result))
        if isinstance(result, dict) and result.get("status") in ("INVALID_INPUT", "UNSUPPORTED", "PATCH_CONFLICT", "TOOL_ERROR"):
            from verdict import EXIT
            sys.exit(EXIT[result["status"]])
    except (Invalid, UnicodeError) as e:
        print(json.dumps(dict(status="INVALID_INPUT", reason=str(e))))
        sys.exit(2)
    except Unsupported as e:
        print(json.dumps(dict(status="UNSUPPORTED", reason=str(e))))
        sys.exit(3)
    except Rejected as e:
        print(json.dumps(dict(diagnostic="REPLAY_REJECTED", reason=str(e))), file=sys.stderr)
        sys.exit(1)
    except (OSError, subprocess.SubprocessError, ValueError, RuntimeError) as e:
        print(json.dumps(dict(diagnostic="TOOL_ERROR", reason=str(e))), file=sys.stderr)
        sys.exit(1)
