# Test groups of a stage check script

[run_groups.py](../../tests/run_groups.py) runs the test groups of a stage check
script in parallel. It can skip a group that already passed in the identical
state. It uses only the Python standard library. The tests are in
[test_run_groups.py](../../tests/test_run_groups.py).

The main use is to repeat a gate on the same tree after an overload timeout or an
interruption. After a change of any file, all groups run again.

**Stage D, Integration, Release and each formal acceptance use the full mode.**
Omit `--reuse`, or add `--full`. A reused group is not acceptance evidence.

## Use

The job list has one group in each line: a name, then one Lean file or unittest
names. The Lean modules for `leanchecker` follow the name `leanchecker` or
`leanchecker-...`.

```text
test_graph-0 test_graph.Keys test_graph.Loops
lean-RegionShifts tests/RegionShifts.lean
leanchecker GMIR.Program GMIR.Refute
```

| Option | Effect |
| --- | --- |
| `--logs DIR` | One log for each group that runs. |
| `--jobs N` | How many groups run at the same time. The default is 12. |
| `--serial=REGEX` | Groups with such a name run after the others, one at a time. |
| `--slots` | Each group holds one slot of `tests/slots.py`. All runners, tests and measurements of the user share `GMIR_TEST_JOBS` slots, 16 by default. The time of a group starts when it has its slot. |
| `--timeout SECONDS` | The time limit of one group. The default is no limit. |
| `--reuse --records DIR` | Skip a group that passed in the identical state. The two options need each other. |
| `--full` | Run all groups and ignore all records. This option is stronger than `--reuse`. With `--records`, a pass still makes a record. |
| `--gate-log FILE` | A log below `.build` that the check script writes during the run. It is not part of the state. |

Do not use `--slots` for a group that starts several commands with `slots.each`. Each of
its commands takes a slot. If the group has a slot already, its commands run one after
the other.

The log and record directories must be below `.build` or outside the checkout.
They must have no file that the runner did not write. The job list cannot be in the
log directory. The exit code is 0 if all groups passed, 1 if a group failed, 2 for
a wrong command and 130 after an interruption.

### Example

```bash
dir=.build/phase26
rm -rf "$dir/C2-logs"
# The tests write this report. Make it now, so that the state does not change during the first run.
lake env lean tests/Trust.lean > .build/trust.log
python3 -B -S - > "$dir/C2.jobs" <<'PY'
print("test_graph test_graph")
print("lean-RegionChoice tests/RegionChoice.lean")
print("leanchecker GMIR.Choice GMIR.ChoiceMove")
PY
# The gate gives no option and runs all groups. For a repeat on the same tree:
#   bash check-C2.sh --reuse --records .build/phase26/C2-records
python3 -B -S tests/run_groups.py "$dir/C2.jobs" --logs "$dir/C2-logs" --gate-log "$dir/C2.gate.log" \
  --jobs "${C2_JOBS:-12}" --timeout 3600 --serial=-production$ "$@"
```

The first run also needs `--reuse --records DIR`, because a run without a record
directory makes no records. Add `--full` if the first run must ignore old records.
Run `lake build` before the runner. The runner does not build.

### Output

```text
reused test_graph-0 key 5d0f... passed 2026-12-21T10:02:11+0000 (31 s) Ran 7 tests log .../records/test_graph-0.91c2....log
ok   test_fuzz (2 s) Ran 1 test [recorded]
ok   test_cfg-0 (134 s) Ran 4 tests [not recorded: always runs]
ok   leanchecker (33 s) [not recorded: always runs]
FAIL test_shifts (9 s, exit 1) log .../test_shifts.log
groups: 42, run: 41, reused: 1, failed: 1, 95 s
```

Each reused group has its own line with the key, and with the start time, the
duration and the log of the original pass. The name of that log has the SHA-256 of
its content, so a later pass does not replace it. The last line has the counts.

## The state

All groups share one state. The runner does not guess which files a group reads.
The state has these parts:

- The path, the mode and the SHA-256 of each file in the checkout: tracked,
  untracked and ignored. This includes the complete `.build` and `.lake`
  directories, documents and bytecode.
- The modification time of each `.py` file. Python compares it with the bytecode in
  `__pycache__`, so it selects the code that runs.
- The path and the mode of each directory, and the real path of each symbolic
  link. The runner follows a link to a directory.
- All files of the Lean toolchain and of the Python library.
- The real path and the SHA-256 of Python and of each program in `TOOLS`.
- The environment. The groups do not get the variables in `DROPPED`. Most of them
  change in each process or service. `PYTHONPYCACHEPREFIX` is also in `DROPPED`:
  it names a bytecode directory outside the state, and Python reads old bytecode
  from it even with `-B`. Without it, the groups read only the `__pycache__`
  directories in the checkout. `test_bytecode_outside_the_checkout_is_not_read`
  checks this rule.

Only these files are not in the state: `.git`, the log of each group in the list,
the files with the name of a record in the record directory, and the files that
`--gate-log` names.

The key of a group is the SHA-256 of its name, the exact command with the test
names, the time limit and the state. The command of a unittest group is
`python3 -B -S -u -m unittest -v NAMES`. With `-u`, the output of a test cannot
come after the last line of unittest.

The runner reads the state before the first group and after each group that can
make a record. It reads a file again only if the inode, size, mtime or ctime is
different. Each write changes the ctime. If the runner cannot read an entry, it
reuses and records nothing.

## Groups that always run

`REUSABLE` in the runner is the list of the test modules that can be reused. All
other groups always run. This includes all Lean files and `leanchecker`.

The list comes from the job list of stage C1. Do not add a module that has a test
of strict replay, tampering, or a library or axiom audit, that reads a file
outside the state, or that starts a program. A started program can read files
outside the state. For example, `leanchecker` reads each directory in `LEAN_PATH`,
and an inherited `LEAN_PATH` can name a directory of another build. Two tests check
the list:

- `test_the_list_has_no_test_of_replay_tampering_or_the_audit` fails for a module
  that names these subjects.
- `test_the_listed_modules_read_no_file_outside_the_state` runs the real modules.
  It fails if one of them fails, opens a file outside the state or starts a
  program. `test_the_watch_sees_a_started_program` shows that this check sees a
  program that a helper module starts.

| Module | Time in the C1 gate | Review |
| --- | --- | --- |
| `test_graph` | 9 s | Graphs in memory and saved graphs in the checkout. No program. |
| `test_fuzz` | 1 s | Random programs with fixed seeds. `REGION_FUZZ` is in the environment. No program. |

`test_cfg` is not in the list. Its normal check starts `leanchecker GMIR
RegionCore`, which reads all directories in `LEAN_PATH`. A change of a `.olean`
file in a directory outside the checkout does not change the state, so a reused
result could be stale.

The other C1 groups are not in the list for these reasons:

| Groups | Reason |
| --- | --- |
| `test_region_replay`, `test_region_compose`, `test_refinement`, `test_region_incremental`, `test_regions`, `test_region_realign`, `test_region_discovery`, `test_region_chunks`, `test_region_core_exe`, `test_region_loop_mutants`, `test_region_repairs`, `test_region_baseline`, `test_region_report`, `test_region_hardening`, `test_pipeline`, `test_cli` and the `-production` groups | Strict replay |
| `test_region_lean_binding`, `test_forgery`, `test_autoalign`, `test_region_mutants`, `test_phases` | Forged or changed evidence, relations or checkers (`test_phases` changes coverage evidence and event references) |
| `test_region_choice`, `test_control`, `test_divisions`, `test_shifts`, `test_flags`, all Lean files, `leanchecker`, `test_region_isolated_core`, `test_hardening` | Library, axiom or shared-code audit |
| `test_cfg` | It starts `leanchecker`, which reads directories outside the state through `LEAN_PATH` |
| `test_relfind` | Replay, and a file in the home directory |
| `test_region_alignment` | It reads `llvm-as`, `llvm-dis` and `VCSRevision.h` from `~/.cache/lean-gmir/ir-tools` or a build directory (`integration/target.py`) |
| `test_region_handover`, `test_conformance`, `test_schema` | They take less than 1 s. A review has no benefit. |

## When a pass makes no record

- The group failed, reached the time limit or was interrupted. A failure also
  removes the record of the group in the same state.
- The log does not end with `OK`, or no test ran.
- A test skipped itself and its name is not in `EXPECTED_SKIPS`. This list is empty
  now, because no test of the modules in `REUSABLE` skips itself.
- The state after the group is different from the state before the first group. The
  output names the first differences.

The runner writes a record to a temporary file and then renames it. A record with a
wrong checksum or without its log is damaged, and the group runs.

## Limits

- The runner reads the state before the first group and decides then which groups
  it reuses. Do not edit the checkout during a run.
- If a group writes a file in the checkout, the groups that end after it get no
  record. The file is in the state of the next run.
- The value of a cache variable such as `GMIR_CACHE` is in the state, but the files
  in a cache outside the checkout are not.
- The key contains the location of the checkout. Two clones do not share records.
- A signal that the runner cannot handle (`SIGKILL`) does not stop the groups that
  run at that time.
- The system libraries, such as `libc`, are not in the state. Delete the record
  directory after an update of the system.
- The runner does not delete old records and logs. Delete the record directory at any time.

## Measurement

The list had 39 groups of stage C1: all groups that took 60 s or less in the C1
gate, `test_cfg-0` and `test_region_repairs-1`. 12 groups ran at the same time,
with a limit of 300 s for each group. In the first run, a script stopped the
process of `test_region_repairs-1` with `SIGSTOP`, so this group reached the limit.
The second run was on the same tree. Date: 2026-12-21, on a machine with 32 cores.
Other jobs used the machine. The one-minute load average was 67 after the first
run and 51 after the second.

| Run | Result | Groups that ran | Reused | Sum of the group times | Elapsed time |
| --- | --- | --- | --- | --- | --- |
| First, one forced timeout | 1 failed | 39 | 0 | 664 s | 305 s |
| Repeat on the same tree | all passed | 37 | 2 | 385 s | 127 s |

The 300 s limit causes most of the difference in the elapsed time. The reuse saved
`test_fuzz-0` and `test_graph-0`, which took 15 s in the first run. `test_cfg-0` is
not reusable and was the slowest group of the repeat (120 s). Do not write a file
in the checkout between the two runs: an earlier try wrote the output of the
measurement to a file in `.build`, so the state changed and the repeat reused no
group.

**The gain for the complete C1 list is small.** The sum of its group times in the C1
gate is 15788 s for 80 groups. The reusable groups have 10 s of this. The
slow groups do strict replay and always run. To get a larger gain, move the slow
tests that do no replay into their own modules, review these modules, and add them
to `REUSABLE`.
