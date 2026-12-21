# Test groups of a stage check script

[run_groups.py](../../tests/run_groups.py) runs the test groups of a stage check
script in parallel. It can skip a group that already passed with identical
inputs. It uses only the Python standard library and Linux. The tests are in
[test_run_groups.py](../../tests/test_run_groups.py).

The runner is a tool for work on a stage. It gives no acceptance evidence for a
reused group.

## Use

The job list has one group in each line: a name, then one Lean file, Lean modules
for `leanchecker`, or unittest names.

```text
test_shifts-0 test_shifts.Semantics.test_a test_shifts.Semantics.test_b
lean-RegionShifts tests/RegionShifts.lean
leanchecker GMIR.Program GMIR.Refute
```

| Option | Effect |
| --- | --- |
| `--logs DIR` | One log for each group that runs. |
| `--jobs N` | How many groups run at the same time. The default is 12. |
| `--serial=REGEX` | Groups with such a name run after the others, one at a time. |
| `--timeout SECONDS` | The time limit of one group. The default is no limit. |
| `--reuse --records DIR` | Skip a group that passed with identical inputs. The two options need each other. |
| `--full` | Run all groups and ignore all records. This option is stronger than `--reuse`. |

The runner refuses a log or record directory that Git does not ignore. The exit
code is 0 if all groups passed, 1 if a group failed and 130 after an interrupt.

**Stage D, Integration, Release and each formal acceptance use the full mode.**
Omit `--reuse`, or add `--full`.

### Example

```bash
logs=.build/phase26/C2-logs
mkdir -p "$logs"
rm -f "$logs"/*.log
python3 -B -S - > "$logs/jobs" <<'PY'
import sys
import unittest
sys.path[:0] = ["tests", "region-core/tests"]
import run_groups


def names(suite):
    for x in suite:
        yield from names(x) if isinstance(x, unittest.TestSuite) else [x.id()]


# The fast groups come first. See "Layout of the list".
print("lean-RegionChoice tests/RegionChoice.lean")
print("leanchecker GMIR.Choice GMIR.ChoiceMove")
for module, count in dict(test_region_choice=4, test_region_compose=8).items():
    found = sorted(names(unittest.defaultTestLoader.loadTestsFromName(module)))
    # These tests always run. In their own group, they do not prevent the reuse of the others.
    always = [x for x in found if run_groups.ALWAYS.search(x)]
    rest = [x for x in found if x not in always]
    for k, part in enumerate([always, *(rest[k::count] for k in range(count))]):
        if part:
            print(f"{module}-{k}", *part)
PY
# "bash check-C2.sh --reuse --records .build/phase26/records" reuses. The gate gives no option and runs all groups.
python3 -B -S tests/run_groups.py "$logs/jobs" --logs "$logs" --jobs "${C2_JOBS:-12}" --serial=-production$ "$@"
```

Run `lake build` before the runner. The runner does not build.

### Layout of the list

The layout changes how many groups can be reused. It does not change correctness.

- Put the tests that always run in their own groups, as in the example. One such
  test in a group makes the complete group run.
- Put the fast groups first. A group opens its test file when it starts, and a
  failed test opens it again. This file becomes an input of each group that runs
  at that time. If the slow groups run then, a fix in the test file makes them run
  again.

With `--reuse`, the runner moves the groups in `INDEX` after the other parallel
groups. They read the Git index, and this prevents the records of all groups that
run at the same time.

### Output

```text
ok   test_flags (17 s) Ran 4 tests [recorded, changed: tests/test_flags.py]
ok   leanchecker (33 s) [not recorded: library audit]
reused test_graph-0 key 5d0f... passed 2026-12-21T10:02:11+0000 (31 s) Ran 7 tests log .../records/test_graph-0.77c0....log
FAIL test_shifts (9 s, exit 1) log .../test_shifts.log
groups: 42, run: 12, reused: 30, failed: 1, 95 s
```

Each reused group has its own line with the key, and with the start time, the
duration and the log of the original pass. The log is a copy in the record
directory. A group that runs shows why it had no usable record.

## When a group is reused

A group is reused only if the record of a complete pass has the same key. The key
is a SHA-256 of these inputs:

- The name and the exact command, with all test names.
- All environment variables that the group gets. The runner removes the variables
  of the shell, systemd and agent session (`DROPPED`), so a group cannot read
  them.
- The content of each file in the checkout, tracked, untracked or ignored. This
  includes `.lake/build` with the `.olean` files and the executables, and
  `.build` without the phase directories.
- The current commit.
- The toolchain, the Python library, the programs in `TOOLS`, each entry of each
  directory in `PATH`, the pinned LLVM tools, the package database of the system,
  and the files below each path in a `GMIR_`, `LLVM_`, `LEAN_` or cache variable.
  For a directory the key has the size, inode, mtime and ctime of each file, not
  its content. Each write changes the ctime.

These are all the exceptions. They are constants at the top of the runner, and
the tests compare them with the repository.

| Exception | Files | Why it is safe |
| --- | --- | --- |
| `WATCHED` | `README.md`, `docs/`, `test_*.py` and `tests/Region*.lean` | Their names are inputs of each group. Linux inotify reports each open of such a file, by any program. An opened file is an input of each group that ran at that time. |
| `SCRATCH` | `.build/phase*/` | A group is not recorded if a program opened a file there during the group. A source that contains such a path prevents all records. |
| Logs and records | The two directories of the runner | The runner writes them. |
| Bytecode | `__pycache__` | Only if Python made the file from the present source, or ignores it. |
| Git | `.git` | The commit is an input. A group is not recorded if a program read the index. |
| Lean files | All files except the Lean file, `.lake`, the Lake files and `lean-toolchain` | `lean` reads only the file and compiled modules. If the file, or a library module that is not in `LIBRARY`, has a command that can read files, the complete checkout counts. |

inotify does not report the process. If two groups run at the same time and one
opens a document, the document is an input of both. This can cause an
unnecessary run, but not a wrong reuse.

## When a group always runs

- The group is about strict replay, tampering or the library audit. The runner
  searches the test names for the words in `ALWAYS`. `leanchecker` is always such
  a group.
- The test module is not in `KNOWN`. A new module that is not a `test_region*`
  module runs each time until its inputs are examined and `KNOWN` has its name.
- A source outside `REVIEWED` names a path outside the checkout, for example with
  `Path.home`. Add the path to `Inputs.outside` first, and then the file to
  `REVIEWED`.

## When a pass makes no record

- The group failed, reached the time limit or was interrupted. A failure also
  removes the older records of the group, in each mode that has a record
  directory.
- The log does not end with `OK`, or the number of tests is wrong.
- A test skipped itself, and `SKIPS` does not have it.
- An input is different after the run, or its ctime is different. An edit that
  was reverted during the run also counts.
- One of the doubts above applies.

The runner writes a record to a temporary file and then renames it. A record with
a wrong checksum, a wrong name or a missing log is damaged, and the group runs.
The runner keeps the four newest records of each group.

Do not edit the checkout, run `git status` or read the scratch directory during a
run that must make records. These actions are safe, but the groups that run at
that time get no record.

## Limits

- A group that depends on the time, the load or the network can have a different
  result with identical inputs. The key cannot show this.
- A file that appears and disappears during a run is not visible to the runner.
- A plain run without a record directory does not know the records, so its
  failures do not remove them. Use `--full --reuse --records DIR` for a full run
  that removes the records of each group that fails.
- The records are not protected against a person who edits them and calculates the
  checksum again.
- Without inotify, Git or Lean the runner reports the reason and runs all groups.
- `lake env` and unittest get the same commands as in the check scripts before
  this runner. The runner also fails a Lean group if its log contains `sorryAx`.

## Measurement

The list is a part of the C1 stage list, with 12 groups at the same time. One test
in `tests/test_shifts.py` had a planted failure. The fix removed it. Date:
2026-12-21, on a machine with 32 cores that other jobs also used.

| List | Run | Groups that ran | Reused | Time of the groups that ran | Elapsed time |
| --- | --- | --- | --- | --- | --- |
| C1 order | One failing group | 43 | 0 | 2849 s | 341 s |
| C1 order | After the fix | 18 | 25 | 1539 s | 294 s |
| C1 order | No change | 7 | 36 | 499 s | 268 s |
| Recommended layout | One failing group | 46 | 0 | 2951 s | 486 s |
| Recommended layout | After the fix | 13 | 33 | 457 s | 242 s |

The load of the machine changed between the runs: the one-minute average was
110 after the fourth run and 50 after the fifth. Thus the elapsed times are not an exact
comparison. The number of groups and the time of the groups are better measures.

The elapsed time of a repeat has a lower limit. It is the slowest group that
always runs, here one strict replay test in `test_regions`.

A change in `integration/`, `region-core/python/` or a shared test helper makes
all Python groups run again. Only the Lean files are reused then.

One look at all inputs took approximately 0.2 s. The runner looks before and
after each group.
