"""Command line for the standalone GMIR checker."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from mir import Invalid, Unsupported, evaluate, lower, parse, sample


def run():
    parser = argparse.ArgumentParser(prog="gmir")
    commands = parser.add_subparsers(dest="command", required=True)
    for cmd in ("check", "eval"):
        p = commands.add_parser(cmd)
        p.add_argument("file", type=Path)
        if cmd == "eval":
            p.add_argument("--inputs", type=Path, required=True)
    args = parser.parse_args()
    names, dag = lower(args.file.read_bytes().decode())
    if args.command == "check":
        return dict(status="CHECKED", dag=dag)
    row = sample(names, dag, parse(args.inputs.read_bytes().decode()))
    result, = evaluate(dag, [row])
    return dict(status="EVALUATED", **result)


if __name__ == "__main__":
    try:
        print(json.dumps(run()))
    except (Invalid, UnicodeError) as e:
        print(json.dumps(dict(status="INVALID_INPUT", reason=str(e))))
        sys.exit(2)
    except Unsupported as e:
        print(json.dumps(dict(status="UNSUPPORTED", reason=str(e))))
        sys.exit(3)
    except (OSError, subprocess.SubprocessError, ValueError) as e:
        print(json.dumps(dict(diagnostic="TOOL_ERROR", reason=str(e))), file=sys.stderr)
        sys.exit(1)
