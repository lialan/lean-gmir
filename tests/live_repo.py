"""Exercise the real Git and CLI paths with a local upstream and simulated GitHub metadata."""
import json
import os
import secrets
import subprocess


def verify(binary, root, changes, *, initial=None, main=None, conflict=False):
    repo = root/"upstream"
    repo.mkdir()

    def git(*args):
        return subprocess.check_output(["git", "-C", repo, "-c", "user.name=Tester",
                                        "-c", "user.email=test@example.com", *args], text=True).strip()

    def commit(files):
        for name, text in files.items():
            path = repo/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        git("add", ".")
        git("commit", "-qm", "fixture")
        return git("rev-parse", "HEAD")

    git("init", "-qb", "main")
    base = commit(initial or {"README": "base"})
    tip = commit(main or {"README": "main"})
    commands = ["#!/bin/sh", 'case "$*" in']
    numbers = []
    for files in changes:
        git("checkout", "-q", "--detach", base)
        head = commit(files)
        number = str(secrets.randbelow(10**9)+1)
        numbers.append(number)
        git("branch", "pr-" + number, head)
        pr = dict(head=dict(sha=head), base=dict(sha=tip), changed_files=len(files))
        items = [dict(filename=f, status="modified" if f in (initial or {}) else "added") for f in files]
        comparison = dict(merge_base_commit=dict(sha=base))
        commands += [f"*pulls/{number}) echo '{json.dumps(pr)}' ;;",
                     f"*pulls/{number}/files*) echo '{json.dumps(items)}' ;;",
                     f"*compare/{tip}...{head}*) echo '{json.dumps(comparison)}' ;;"]
    gh = root/"gh"
    gh.write_text("\n".join([*commands, "*) exit 1 ;;", "esac", ""]))
    gh.chmod(0o755)
    env = dict(os.environ, PATH=str(root)+os.pathsep+os.environ["PATH"], TMPDIR=str(root),
               XDG_CACHE_HOME=str(root), GIT_CONFIG_COUNT="1",
               GIT_CONFIG_KEY_0=f"url.{repo.as_uri()}.insteadOf",
               GIT_CONFIG_VALUE_0="https://github.com/llvm/llvm-project.git")
    process = subprocess.run([binary, "verify", "--pr", *numbers], env=env, stdout=subprocess.PIPE)
    if process.returncode != int(conflict):
        raise AssertionError((process.returncode, process.stdout))
    result = json.loads(process.stdout)
    if result["main"] != tip:
        raise AssertionError("wrong main revision")
    return result
