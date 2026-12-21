# Library cache of the tests

`proof.check_library` runs `leanchecker GMIR RegionCore` before the proof search
and before each replay. The run checks the complete compiled library in the
kernel. A test suite repeats it for the same files. The cache in
[library_cache.py](../../integration/library_cache.py) lets tests reuse one
success of the run before the search.

**The Release gate and the formal acceptance replay must run with
`GMIR_TEST_LIBRARY_CACHE` unset.** The cache is for tests only.
`integration/check.sh` removes the variable.

## Use

```sh
export GMIR_TEST_LIBRARY_CACHE=/tmp/gmir-library-cache
python3 -B -S -m unittest discover -s tests -p test_cli.py
```

The value is the absolute path of the cache directory. The directory must be
outside the checkout or below its `.build` directory, which Git ignores. Another
value is an error. If the variable is unset or empty, the cache is off and each
check runs. To clear the cache, delete the directory when no test uses it. Use a
directory that only you can write, because an entry has no signature.

## Where a reuse is possible

| Caller | Uses the cache |
| --- | --- |
| Check before the proof search (`prove_batch`, `kernel`), for example in `gmir diff`, `pass`, `offline`, `prove` and `export-lean` | Yes |
| Replay of new certificates in a fresh process (`checked_results`) | No |
| `gmir replay`, with a certificate or with `--evidence --strict` | No |
| `gmir verify`, also its check before the search | No |
| `worker.py`, `logic_audit.py` and the direct `leanchecker` commands of the gates | No |

`check_library(replaying=True)` does not call the cache module. Each published
certificate thus still needs a real library check in the replay process, also if
the check before the search was a reuse.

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
process looks for the entry again before it starts a check. A process waits
240 s at most and then runs its own check.

## Reports

A reuse is not a library check.

| Place | Check | Reuse |
| --- | --- | --- |
| `proof.STATS` | `library_check_count`, `library_check_ms`, `lean_processes` | `library_reuse_count`, `library_reuse_ms` |
| `report.json` | `libraryChecks` | `libraryReuses` |
| `timing.jsonl` | `library_check_count`, `library_check_ms` | `library_reuse_count`, `library_reuse_ms` |

`libraryReuses` and the two fields in `timing.jsonl` are present only after a
reuse. Strict replay reports only real checks in `libraryChecks`.

## Tests and measurement

[test_library_cache.py](../../tests/test_library_cache.py) changes each input with
a small stand-in for the toolchain (`Fake`) and runs the real commands
(`Production`).

[bench_library_cache.py](../../tests/bench_library_cache.py) runs one group of
three tests in three processes, without and with an empty cache. Both modes run at
the same time under the same load.

One run on 2026-12-21, on 32 cores with a load average of 84 at the end, mostly
from other work:

| | Without the cache | With the cache |
| --- | --- | --- |
| Runs of `leanchecker` | 6 | 3 |
| CPU time | 506.2 s | 352.4 s |
| Wall time of the group | 116.4 s | 121.5 s |
| `test_regions` `test_counts` | 116.4 s | 121.5 s |
| `test_cli_automatic` `test_search_failures` | 61.1 s | 49.7 s |
| `test_cli_automatic` `test_noisy_attempt_does_not_truncate_batch` | 58.1 s | 71.8 s |

The three searches share one check. The two replays keep their own checks, and
they are the other two runs. The cache saved CPU time, but it did not make the group faster.
The slowest test decides the wall time, and the wall times of one run under load are
not precise. A test with only one library check before its replay gains nothing if
it waits for the check of another process. One read of all inputs (13,411 files,
about 3 GB) took 3.9 s to 4.1 s with a load average of 73. A reuse and a
stored check each need two reads.

Repeat it with this command:

```sh
python3 -B -S tests/bench_library_cache.py
```
