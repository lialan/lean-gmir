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

The logs and the records must be in `.build/phase*/` or outside the checkout. The
runner refuses each other directory, for example `.lake/build`. The exit code is 0
if all groups passed, 1 if a group failed, 2 for a wrong command and 130 after an
interrupt.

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
always = run_groups.Tests()  # always(name) gives the reason why a test always runs, or None.
print("lean-RegionChoice tests/RegionChoice.lean")
print("leanchecker GMIR.Choice GMIR.ChoiceMove")
for module, count in dict(test_region_choice=4, test_region_compose=8).items():
    found = sorted(names(unittest.defaultTestLoader.loadTestsFromName(module)))
    # In their own group, the tests that always run do not prevent the reuse of the others.
    fixed = [x for x in found if always(x)]
    rest = [x for x in found if x not in fixed]
    for k, part in enumerate([fixed, *(rest[k::count] for k in range(count))]):
        if part:
            print(f"{module}-{k}", *part)
PY
# "bash check-C2.sh --reuse --records .build/phase26/records" reuses. The gate gives no option and runs all groups.
python3 -B -S tests/run_groups.py "$logs/jobs" --logs "$logs" --jobs "${C2_JOBS:-12}" --serial=-production$ "$@"
```

Run `lake build` before the runner. The runner does not build. Make the files for
the output of the check script before the first run, because the names of scratch
files are inputs.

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
ok   test_schema (0 s) Ran 3 tests [not recorded: test_schema is not reviewed for reuse]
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
- The content, the mode and the link target of each file in the checkout, tracked,
  untracked or ignored. This includes `.lake/build` with the `.olean` files and the
  executables, and `.build` without the phase directories.
- The names and modes of all directories, documents, tests and scratch files. A
  group can ask whether a file exists, and no program can see that question later.
- The commit, all references and the settings of the repository.
- The toolchain, the Python library, the programs in `TOOLS`, each entry of each
  directory in `PATH`, the pinned LLVM tools, the package database of the system,
  and the files below each path in a `GMIR_`, `LLVM_`, `LEAN_` or cache variable.
  For a directory the key has the mode, size, inode, mtime and ctime of each file,
  not its content. Each write changes the ctime.

These are all the exceptions. They are constants at the top of the runner, and
the tests compare them with the repository.

| Exception | Files | Why it is safe |
| --- | --- | --- |
| `WATCHED` | The content of `README.md`, `docs/`, `test_*.py`, `tests/Region*.lean` and `tests/run_groups.reviewed` | Linux inotify reports each open of such a file, by any program. An opened file is an input of each group that ran at that time. |
| `SCRATCH` | The content of files in `.build/phase*/` | A group is not recorded if a program opened a file there during the group. |
| Logs and records | The log of each group in the list, and the files with the name of a record | The runner writes them. Each other file in the two directories is a scratch file. |
| Bytecode | `__pycache__` | Only if Python made the file from the present source, or ignores it. |
| Git | `.git` | The commit, the references and the settings are inputs. A group is not recorded if a program read the index. |
| Lean files | All files except the Lean file, `.lake`, the Lake files and `lean-toolchain` | `lean` reads only the file and compiled modules. If the file, or a library module that is not in `LIBRARY`, has a command that can read files, the group always runs. |

inotify does not report the process. If two groups run at the same time and one
opens a document, the document is an input of both. This can cause an
unnecessary run, but not a wrong reuse.

## When a group always runs

- The group is `leanchecker`, or a Lean file about the audit.
- A test module does not have the word `reuse` in
  [run_groups.reviewed](../../tests/run_groups.reviewed). Each new module is such a
  module.
- The test module, or a test source that it imports, changed after the review.
- A test is about strict replay, tampering or the library audit. The runner
  searches for the words in `ALWAYS` in the test name and in all code that the test
  can reach in the test sources: fixtures, base classes, helpers and tables. The
  reason in the log names the file and the line.
- A source in the checkout can look at a path outside the checkout, at the scratch
  directory, or at the size or time of a file (`MARKS`), and it changed after the
  review.
- A Lean file or a library module can read files.

### Review of a source

A program can ask for a file that does not exist, and inotify does not report this.
Thus the runner cannot find all lookups. A reviewer must read the sources before a
Python group can be reused. The file `tests/run_groups.reviewed` has one line for
each reviewed source: the SHA-256, the path and, for a test module, the word
`reuse`. A changed source has another SHA-256, so its groups run until the next
review. This is safe, and the other groups are not affected.

Do these steps for a review:

1. Read the test module and all test sources that it imports.
2. Find each lookup of a file. It must be in the checkout, in a temporary directory
   of the test, or in `Inputs.outside`. Add a missing path to `Inputs.outside`.
3. Find each test about replay, tampering or the audit. If `ALWAYS` does not find
   it, do not give the module the word `reuse`.
4. Write the output of `sha256sum PATH` to the file. Add ` reuse` for a test module
   that can be reused.

Nine modules have the word now: `test_region_choice`, `test_region_baseline`,
`test_regions`, `test_divisions`, `test_flags`, `test_shifts`, `test_control`,
`test_graph` and `test_fuzz`.

## When a pass makes no record

- The group failed, reached the time limit or was interrupted. A failure also
  removes the older records of the group, in each mode that has a record
  directory.
- The log does not end with a plain `OK`, or the number of tests is wrong.
- A test skipped itself. The log does not name the test, so each skip counts as
  unexpected.
- An input is different after the run, or its ctime is different. An edit that
  was reverted during the run also counts.
- One of the doubts above applies.

The runner writes a record to a temporary file and then renames it. A record with
a wrong checksum, a wrong name or a missing log is damaged, and the group runs.
The runner keeps the four newest records of each group. It removes only files with
the name of a record.

Do not edit the checkout, run `git status` or read the scratch directory during a
run that must make records. These actions are safe, but the groups that run at
that time get no record.

## Limits

- A group that depends on the time, the load or the network can have a different
  result with identical inputs. The key cannot show this.
- A file that appears and disappears during a run is not visible to the runner.
- The runner cannot check a review. An error in the review can hide a lookup
  outside the checkout.
- `ALWAYS` finds words. A review must find a test that tampers without such a word.
- A plain run without a record directory does not know the records, so its
  failures do not remove them. Use `--full --reuse --records DIR` for a full run
  that removes the records of each group that fails.
- The records are not protected against a person who edits them and calculates the
  checksum again.
- Without inotify, Git or Lean the runner reports the reason and runs all groups.
- `lake env` and unittest get the same commands as in the check scripts before
  this runner. The runner also fails a Lean group if its log contains `sorryAx`.

## Measurement

The list has 37 groups of the C1 stage list, with 8 groups at the same time. One
test in `tests/test_shifts.py` had a planted failure. The fix removed it. Date:
2026-12-21, on a machine with 32 cores. Other jobs used the machine, and the
one-minute load average was 86 after the first run and 75 after the second.

| Run | Groups that ran | Reused | Time of the groups that ran | Elapsed time |
| --- | --- | --- | --- | --- |
| One failing group | 37 | 0 | 189 s | 102 s |
| After the fix | 20 | 17 | 159 s | 95 s |

The gain is small in this case. The groups that always run take most of the time,
and one of them, a part of `test_region_hardening`, took 66 s and 65 s. Three
groups ran again only because they were active when a program opened
`tests/test_shifts.py`.

The complete measured C1 list has 50 groups. It was not measured with the present
rules. By the rules 23 of these groups can be reused. The slowest groups, for example
`test_region_realign` and `test_region_incremental` with 136 s to 300 s each in an
earlier run, do strict replay and always run. Thus the time of a repeat of the
complete list stays near the time of a full run. A review of a slow module without
such tests, or a division of its tests, is the way to a larger gain.

A change in `integration/`, `region-core/python/` or a shared test helper makes
all Python groups run again. Only the Lean files are reused then.
