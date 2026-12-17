"""Command line for the standalone GMIR checker."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from mir import Invalid, Unsupported, evaluate_inputs, read_rewrite, parse
from proof import Rejected, assumptions, certify, kernel, replay, search, statement, splat_witness
from worker import canonical, digest


def run():
    parser = argparse.ArgumentParser(prog="gmir")
    commands = parser.add_subparsers(dest="command", required=True)
    for cmd in ("check", "eval", "prove", "replay", "export-lean"):
        p = commands.add_parser(cmd)
        p.add_argument("file", type=Path)
        if cmd == "eval":
            p.add_argument("--inputs", type=Path, required=True)
        if cmd == "replay":
            p.add_argument("--rewrite", type=Path, help="require the exact original MIR file")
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
    inputs.add_argument("--pr", nargs="+", metavar="NUMBER", help="extract changed LLVM tests from GitHub")
    inputs.add_argument("--snapshot", nargs="+", metavar="NUMBER", help="replay bundled offline models")
    p.add_argument("--base-llc", type=Path, help="compare actual output using a base build")
    p.add_argument("--head-llc", type=Path, help="compare actual output using a patched build")
    p.add_argument("--llc", type=Path, help="rerun the demanded-bits snapshot")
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
    p = commands.add_parser("pass", help="check MIR before and after a RUN pass pipeline")
    p.add_argument("sources", nargs="+", help="LLVM PR number or local .mir files")
    p.add_argument("--llc", type=Path, required=True)
    p.add_argument("--output", type=Path, help="new evidence directory")
    p.add_argument("--diff-only", action="store_true")
    p = commands.add_parser("review", help="compare GlobalISel tests with two llc builds")
    p.add_argument("sources", nargs="+", help="LLVM PR number or local .ll/.mir files")
    p.add_argument("--base-llc", type=Path, required=True)
    p.add_argument("--head-llc", type=Path, required=True)
    p.add_argument("--output", type=Path, help="new evidence directory")
    p.add_argument("--diff-only", action="store_true")
    args = parser.parse_args()
    if args.command == "analyze":
        from analysis import analyze
        return analyze(args)
    if args.command == "verify":
        if args.llc and "233470" not in (args.snapshot or []):
            parser.error("--llc requires --snapshot 233470")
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
    data = args.file.read_bytes()
    if args.command == "replay":
        return replay(data, args.rewrite.read_bytes() if args.rewrite else None)
    text = data.decode()
    names, dag, layout = read_rewrite(text)
    metadata = dict(layout=layout) if layout else {}
    if args.command == "check":
        return dict(status="CHECKED", dag=dag, **metadata)
    if args.command == "eval":
        if "model" in dag or "freeze" in dag:
            raise Unsupported("evaluation requires quantified choices or lanes")
        result = evaluate_inputs(names, dag, layout, parse(args.inputs.read_bytes().decode()))
        return dict(status="EVALUATED", **result, **metadata)
    premises = assumptions(names, dag)
    proof = search(names, dag)
    if proof is not None:
        if layout and "scalable" in layout and "witness" in proof:
            proof = splat_witness(layout, proof)
        source, body = certify(text, names, dag, proof, layout)
        speculative = "bitwise" in proof or "facts" in proof
        # The tactic is speculative. Only emit a certificate after Lean
        # closes every goal, including the poison conditions.
        try:
            body["axioms"] = kernel(source, replaying=speculative)
        except (Rejected, subprocess.TimeoutExpired):
            if not speculative:
                raise
            proof = None
    if proof is None:
        if args.command == "export-lean":
            return statement(dag, layout)
        return dict(status="UNKNOWN", **premises)
    if args.command == "export-lean":
        return source
    package = dict(body=body, sha256=digest(body))
    if args.certificate:
        with args.certificate.open("xb") as out:
            out.write(canonical(package) + b"\n")
    return dict(status=body["status"], proof=proof, **premises,
                certificate=str(args.certificate) if args.certificate else package)


if __name__ == "__main__":
    try:
        result = run()
        print(result if isinstance(result, str) else json.dumps(result))
        if isinstance(result, dict) and result.get("status") in ("INVALID_INPUT", "UNSUPPORTED"):
            sys.exit(2 if result["status"] == "INVALID_INPUT" else 3)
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
