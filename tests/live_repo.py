"""Exercise the real Git and CLI paths with a local upstream and simulated GitHub metadata.

`gmir verify --pr` builds one compiler from the main revision and one from the patched tree. The upstream of a test is no LLVM, so
the cache has a program for each of these revisions: it prints the revision and runs the real mir-llc. mir-infra/tests/pull-request.sh
does the same. Only the launcher of the sandbox is replaced.
"""
import json
import os
from pathlib import Path
import subprocess

LLC = Path(__file__).resolve().parents[1] / ".build/mir/mir-llc"
LAUNCHER = """#!/bin/sh
set -eu
while test "$1" != "--"; do compiler=${binary:-}; binary=$1; shift; done
shift 2
exec "$compiler" "$@"
"""


def program(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o755)


def environment(root):
    """The upstream takes the place of the LLVM repository on GitHub, and `gh` and `bwrap` are the programs of the test."""
    return dict(os.environ, PATH=str(root)+os.pathsep+os.environ["PATH"], TMPDIR=str(root),
                GMIR_CACHE=str(root), GIT_CONFIG_COUNT="1",
                GIT_CONFIG_KEY_0=f"url.{(root/'upstream').as_uri()}.insteadOf",
                GIT_CONFIG_VALUE_0="https://github.com/llvm/llvm-project.git")


def verify(binary, root, changes, *, initial=None, main=None, conflict=False, target="AArch64", options=()):
    """The report of `gmir verify --pr` after a strict replay, with the directory of the evidence as "output". Each member of `changes` is one PR."""
    repo = root/"upstream"
    repo.mkdir()

    def git(*args, **kw):
        return subprocess.check_output(["git", "-C", repo, "-c", "user.name=Tester",
                                        "-c", "user.email=test@example.com", *args], text=True, **kw)

    def patched(head):
        """The tree of the main revision with the change of the PR. The index of the repository does not change."""
        env = dict(os.environ, GIT_INDEX_FILE=str(root/"test-index"))
        git("read-tree", tip, env=env)
        git("apply", "--cached", env=env, input=git("diff", "--no-renames", "--binary", base, head))
        return git("write-tree", env=env).strip()

    def commit(files):
        for name, text in files.items():
            path = repo/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        git("add", ".")
        git("commit", "-qm", "fixture")
        return git("rev-parse", "HEAD").strip()

    git("init", "-qb", "main")
    base = commit(initial or {"README": "base"})
    tip = commit(main or {"README": "main"})
    commands = ["#!/bin/sh", 'case "$*" in', f"*commits/main*) echo '{json.dumps(dict(sha=tip))}' ;;"]
    numbers, trees = [], [tip]
    for index, files in enumerate(changes, 1):
        git("checkout", "-q", "--detach", base)
        head = commit(files)
        number = str(index)
        numbers.append(number)
        git("branch", "pr-" + number, head)
        # The main revision can have the change of the PR already. Then its tree has a compiler.
        if not conflict and git("diff", "--name-only", tip, head):
            trees.append(patched(head))
        pr = dict(head=dict(sha=head), base=dict(sha=tip), changed_files=len(files))
        items = [dict(filename=f, status="modified" if f in (initial or {}) else "added") for f in files]
        comparison = dict(merge_base_commit=dict(sha=base))
        commands += [f"*pulls/{number}) echo '{json.dumps(pr)}' ;;",
                     # `gh api --paginate --slurp` gives an array of pages.
                     f"*pulls/{number}/files*) echo '{json.dumps([items])}' ;;",
                     f"*compare/{tip}...{head}*) echo '{json.dumps(comparison)}' ;;"]
    program(root/"gh", "\n".join([*commands, "*) exit 1 ;;", "esac", ""]))
    program(root/"bwrap", LAUNCHER)
    for tree in trees:
        program(root/"native-tools"/tree/target/"llc", f"""#!/bin/sh
if test "$1" = --version; then echo "LLVM version 0.0.0-gmir-{tree}"; exit 0; fi
exec "{LLC}" "$@"
""")
    env = environment(root)
    out = root/"out"
    process = subprocess.run([binary, "verify", "--pr", *numbers, *options, "--output", out], env=env, capture_output=True, text=True)
    if conflict:
        if process.returncode != 2 or process.stdout:
            raise AssertionError((process.returncode, process.stdout, process.stderr))
        return process.stderr
    # Without --strict-ci the exit code is 4 for a refutation (docs/supported.md, Exit codes).
    if process.returncode not in (0, 4):
        raise AssertionError((process.returncode, process.stdout, process.stderr))
    result = json.loads(process.stdout)
    if (process.returncode == 4) != bool(result["summary"]["refuted"]):
        raise AssertionError((process.returncode, result["summary"]))
    # Strict replay applies the patch again, runs both compilers again and checks each claim again.
    process = subprocess.run([binary, "replay", "--strict", "--evidence", out], env=env, capture_output=True, text=True)
    if process.returncode:
        raise AssertionError((process.returncode, process.stdout, process.stderr))
    accepted = json.loads(process.stdout)
    if (accepted["status"], accepted["summary"]) != ("ACCEPTED", result["summary"]):
        raise AssertionError((accepted, result["summary"]))
    return dict(result, output=str(out))
