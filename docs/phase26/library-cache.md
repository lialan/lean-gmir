# Library cache of the tests

`proof.check_library` runs `leanchecker GMIR RegionCore` before the proof search
and before each replay. The run checks the complete compiled library in the
kernel. A test suite repeats it for the same files. The cache in
[library_cache.py](../../integration/library_cache.py) lets tests reuse one
success of the run. It has two modes. Each mode needs its own variable.

| Mode | `GMIR_TEST_LIBRARY_CACHE` | `GMIR_TEST_LIBRARY_CACHE_REPLAY` | A stored success can replace |
| --- | --- | --- | --- |
| Off | Unset | Any value | Nothing |
| First | Cache directory | Unset | The check before the search |
| Second | Cache directory | `1` | Also the check in the replay of new certificates |

**The gates of stage D, Integration and Release, and the formal acceptance, must
run with both variables unset.** The cache is for ordinary tests only. Each check
script of these gates must contain this line before its first check:

```sh
unset GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
```

`integration/check.sh` and `tests/accept_wordsym.sh` contain it.
`region-core/scripts/handover.py` and `no_hardware_build.py` remove both variables.

## Use

```sh
export GMIR_TEST_LIBRARY_CACHE=/tmp/gmir-library-cache
export GMIR_TEST_LIBRARY_CACHE_REPLAY=1    # only for the second mode
python3 -B -S -m unittest discover -s tests -p test_cli.py
```

The first value is the absolute path of the cache directory. The directory must be
outside the checkout or below its `.build` directory, which Git ignores. Another
value is an error. If the variable is unset or empty, the cache is off and each
check runs. To clear the cache, delete the directory when no test uses it. Use a
directory that only you can write, because an entry has no signature.

The second variable has an effect only if the first one is set. Then its value must
be `1`, empty or unset. Another value is an error.

## Where a reuse is possible

| Caller | First mode | Second mode |
| --- | --- | --- |
| Check before the proof search (`prove_batch`, `kernel`), for example in `gmir diff`, `pass`, `offline`, `prove` and `export-lean` | Yes | Yes |
| Replay of new certificates in a fresh process (`checked_results`) | No | Yes |
| Second replay that `gmir prove` without `--equiv` runs in the process of the command | No | No |
| `gmir replay`, with a certificate or with `--evidence --strict` | No | No |
| `gmir verify`, also its check before the search | No | No |
| `worker.py`, `logic_audit.py` and the direct `leanchecker` commands of the gates | No | No |

`checked_results` and strict replay start the same program, `proof.py`. Only
`checked_results` gives it the option `--reuse-library-check`, and only in the
second mode. The program looks at both variables again. Without the option,
`check_library(replaying=True)` does not call the cache module.

A reuse replaces only the run of `leanchecker`. The replay still decodes each
certificate, compares its hashes and its dependencies, elaborates each proof with
Lean and compares the axioms.

A test about strict replay, tampering, forgery, damaged evidence or the library
audit runs without both variables, from the first command that makes the evidence
that it checks. [library_isolation.py](../../tests/library_isolation.py) defines
which tests are protected. A test is protected if one of these is true:

- Its name matches `PROTECTED`.
- Its source, or a function of its module that it calls (also through other
  functions), matches `CONTENT`: a strict replay (also through `answers` of
  `test_region_replay`), a `replay` or `verify` command, a rejection (`Rejected`,
  `REPLAY_REJECTED`), the library audit or a direct
  `leanchecker` command.
- The `setUpClass` of its class, or the `setUpModule` of its module, matches
  `CONTENT`.
- The table of tampering tests (U07) in
  [acceptance.md](../phase25/acceptance.md) names it, for example
  `test_pipeline` `test_directions_and_adapters` and `test_cli` `test_binding`.

The scan can protect more tests than necessary. That costs time, but it cannot let
a protected test use the cache. The module gives three kinds of isolation:

- `real_library_checks()` as the first statement of `setUpModule` covers a module:
  `test_region_replay`, `test_region_report`, `test_region_hardening`,
  `test_region_mutants`, `test_region_loop_mutants`, `test_refinement`,
  `test_region_chunks`, `test_region_discovery`, `test_run_groups` and
  `test_phase26_fixes`.
- `@real_library_check` on a class covers its `setUpClass` and its tests, for
  example `test_regions.Batch`, `test_region_compose.Composition`,
  `test_flags.Pairs`, `test_bits.Functions`, `test_multi_result.Functions` and
  both evidence classes of `test_choice_production`.
- `@real_library_check` on a test method covers one method of a class without
  `setUpClass`, for example `test_region_repairs` `test_mixed_strict_cli`. A
  `setUp` of the class can only make a temporary folder (`TemporaryDirectory`,
  `addCleanup`, `Path`).

`test_library_cache.Isolation` reads each test module and fails for a protected
test without one of them, for a method isolation where a `setUpClass`, another
`setUp`, a `setUpModule` or a base class of another module can make the evidence
first, and for a copy of the environment when the module is imported. It also
makes sure that each test of the U07 table exists, that the measured group below
is not protected, and that a test module that imports `library_isolation` loads as
`tests.<module>` and with `unittest discover -s tests`. `Fake` shows with a stored
success in the second mode that each kind of isolation gives a real check, also for
the first command of `test_mixed_strict_cli`, `test_directions_and_adapters`,
`test_binding` and `test_export_and_kernel`, and for the environment of
`test_region_chunks.ChunkRun`. A strict replay in another test is a real check in
each mode.

## Key

The key is the SHA-256 of these inputs. `lake env` supplies the module path, the
library path and the tools.

- The complete command with its module list
- The path and content of each `.olean`, `.olean.server`, `.olean.private`, `.ir`
  and `.ir.sig` file on the module path. This includes `GMIR`, `RegionCore`,
  `AMDGCN`, each other compiled module and all modules of the toolchain. A new or
  deleted file changes the key too, because `leanchecker` finds modules by file.
- The path and content of each shared library below the library path
- Each folder below these paths, also an empty one, and the order and real
  location of the paths. Lean takes a package from the first path that has a
  folder or an `.olean` file with its name. An empty folder can thus hide a module.
- The name of each entry in these folders, also of files that are not modules. Lean
  reads the metadata of each entry, and an error there stops `leanchecker`. If the
  metadata of an entry cannot be read, the check runs and nothing is stored.
- The real path of each of these files and folders. `leanchecker` gets the module
  name from it and ignores a file whose real path is outside the search paths. If
  a link has no target, the check runs and nothing is stored.
- The content of `leanchecker`, `lean`, `lake` and the `lake` launcher
- The output of `lean --version`, which has the commit of the release
- The variables of Lean, Lake, elan, the dynamic loader and the allocator.
  `LEAN_NUM_THREADS` is one of them. `LEAN_RECURSION_COUNT` is not, because elan
  only counts nested calls in it. `PATH` is not, because the key has the content
  of the tools that it selects.

The size and time of a file are not in the key. The system libraries outside these
paths, for example the C library, are not in the key. If a search path has an empty
entry, which means the current folder, the check runs and nothing is stored.

The key has absolute paths. Two checkouts do not share an entry.

## Entries

An entry is a file `KEY.json` with the result `success`, the key and the
command. It has no values of variables, because a setting can be a secret. It
counts only if its bytes are equal to the expected bytes. A damaged, unreadable or
missing entry causes a complete check.

- Only a check with exit code 0 makes an entry. A failure or a timeout leaves
  nothing.
- The inputs are read again after the check, with the inode and the change time of
  each file and folder. If something changed during the check, there is no entry.
- Each read of the inputs compares the tools, the search paths, the links and the
  file and folder states from before and after it. If something changed during the
  read, the check runs and nothing is stored.
- The inputs are also read again before an entry is accepted. If something changed
  after the key was computed, the check runs.
- The entry gets its name in one atomic step (`os.replace`).
- If the inputs cannot be read, or the directory cannot be used, the check runs
  and nothing is stored.

Processes with the same key wait for one check. The kernel lock on `KEY.lock` ends
with its process, so a dead process does not block the others. With the lock, a
process looks for the entry again before it starts a check. One check can take
1800 s (`LIBRARY_LIMIT` in `worker.py`). A longer check is a failure and gives no
verdict. A process waits 1860 s at most and then runs its own check. The time limit
of a replay process that can wait is longer by the same 1860 s.

The rules for the key, the entries and the lock are the same in both modes. A check
that a replay of new certificates makes can also store a success.

## Reports

A reuse is not a library check.

| Place | Check | Reuse |
| --- | --- | --- |
| `proof.STATS` | `library_check_count`, `library_check_ms`, `lean_processes` | `library_reuse_count`, `library_reuse_ms` |
| `report.json` | `libraryChecks` | `libraryReuses` |
| `timing.jsonl` | `library_check_count`, `library_check_ms` | `library_reuse_count`, `library_reuse_ms` |

These fields count all reuses of the command. Three more fields show a reuse in
the replay of new certificates:

- `libraryReplayReuses` in `report.json`
- `library_replay_reuse_count` in `timing.jsonl` and in `proof.STATS`
- `"libraryCheck": "reused"` in each answer of that replay. The output of
  `gmir prove --equiv` has it too.

All reuse fields in reports are present only after a reuse. Thus
`"replay": "ACCEPTED"` together with `libraryReplayReuses` means that the replay did
not check the library itself. Strict replay of such evidence does not read these
fields. It makes its own check and reports only real checks in `libraryChecks`.

## Tests and measurement

[test_library_cache.py](../../tests/test_library_cache.py) changes each input with
a small stand-in for the toolchain (`Fake`) and runs the real commands
(`Production`).

[bench_library_cache.py](../../tests/bench_library_cache.py) runs one group of
three tests in three processes in each of the three modes. The cache is empty at the
start. All modes run at the same time under the same load.

The group has three ordinary tests: `test_pipeline` `test_guarded_division_alone`
(two `gmir prove --equiv` runs), and `test_cli_automatic` `test_search_failures`
(proof searches) and `test_noisy_attempt_does_not_truncate_batch` (a search and a
direct replay of new certificates). None of them is protected
(`Isolation.test_the_measured_group_is_ordinary`). One run on 2026-12-21, on 32
cores with a load average of 50 to 53 at the end, mostly from other work:

| | No cache | First variable | Both variables |
| --- | --- | --- | --- |
| Runs of `leanchecker` | 8 | 4 | 1 |
| CPU time | 538.1 s | 320.8 s | 145.2 s |
| Wall time of the group | 119.7 s | 116.9 s | 72.9 s |
| `test_pipeline` `test_guarded_division_alone` | 119.7 s | 116.9 s | 72.9 s |
| `test_cli_automatic` `test_search_failures` | 64.2 s | 56.6 s | 59.7 s |
| `test_cli_automatic` `test_noisy_attempt_does_not_truncate_batch` | 63.3 s | 69.8 s | 48.1 s |

With the first variable, the checks before the search share one stored check. The
other runs are the replays of new certificates. With both variables, the replays
use the stored check too, so one run remains: the check that made the entry (this
split is a reading of the counts, not a separate measurement). The number of checks
and the CPU time show the effect. The slowest test
decides the wall time, and the wall times of one run under load are not precise. A
test with only one library check before its replay gains nothing in the first mode if
it waits for the check of another process. One read of all inputs (13,411 files, about
3 GB) took 3.9 s to 4.1 s with a load average of 73. A reuse and a stored check each
need two reads.

Repeat it with this command:

```sh
python3 -B -S tests/bench_library_cache.py
```
