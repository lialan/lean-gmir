# Unified proof check

Run from the root of a checkout of the current GMIR main.

```sh
bash tests/unified/scripts/check.sh --clean
```

The script uses Lean 4.37.0, Git, Python 3.11+, a native linker and a Linux
systemd user session with cgroup v2 memory accounting. It needs read access
to the five GitHub repositories. The default is four Lean threads.
Use `--warm` for repeated checks in a persistent local build directory.

Each clean run writes its exact Lake files, logs, command arguments,
exit codes, wall time and memory measurements under `.build/clean-*`.
Warm runs reuse `.build/warm`. The production GMIR package stays independent.
Only this test package imports the other four libraries.

The tracked lock records the [acceptance baseline](acceptance-report.md).
A Git commit cannot embed its own SHA. The script copies the Lake files
and replaces the historical GMIR revision with the full SHA of the
enclosing checkout in those copies. It checks the resulting pins against
all five remote main heads. If another provider moves, review and update
the test package's pins before accepting the new combination.

[UnifiedSmoke.lean](UnifiedSmoke.lean) checks all five libraries in one
module. The script also audits each theorem's transitive axioms, runs
`leanchecker` and links and executes [NativeSmoke.lean](NativeSmoke.lean).
The compiler-dependent control is classified separately. This check does
not rerun provider regression or hardware campaigns.
