# region-core

This package compares two versions of one function and splits the change into
regions. It has no knowledge of LLVM or of a machine. An adapter turns each
function into a `FlowGraph/v1` document. `integration/region_graph.py` is the
adapter for GMIR.

| Directory | Contents |
| --- | --- |
| `python/region_core` | The Python package. Put `region-core/python` on `sys.path` to import it. |
| `schema` | A versioned schema for each document. |
| `conformance` | Abstract graph pairs B01 to B08 and SA01 to SA06 with their expected properties. |
| `lean` | Equality of complete programs. Phase 1 certificates do not use it. |
| `scripts/transport.py` | The measurement below. |

`alignment`, `discovery` and `planner` do not import each other. The caller passes
the first two to the planner. `binding`, `graph`,
`statement` and `effects` belong to the checker. The other modules only
search. `integration/dependencies.py` has the exact lists. A change to a
checker file invalidates each certificate. A change to a search file does not.

Run the tests from the repository root.

```sh
python3 -S -m unittest discover -s region-core/tests -p 'test_*.py'
```

## How Lean receives a complete program

Phase 2 must show Lean both complete programs. `scripts/transport.py` compares
two ways. One writes both programs as literals and checks them in the kernel
in chunks of 1,000 instructions. The other runs a compiled comparison, which
also makes the Lean compiler trusted.

| Instructions | Kernel chunks: CPU, peak memory | Compiled: CPU, peak memory |
| --- | --- | --- |
| 29 | 0.23 s, 321 MB | 0.00 s, 13 MB |
| 209 | 0.48 s, 355 MB | 0.00 s, 13 MB |
| 10,009 | 21.35 s, 1,095 MB | 0.01 s, 13 MB |
| 100,009 | 201.70 s, 7,657 MB | 0.12 s, 34 MB |

The host was x86_64 with a load average of 5 to 7. `LEAN_NUM_THREADS` was 4.
Phase 1 records `trust.transport` as `kernel-chunks` because this choice adds
nothing to the trusted code. No Phase 1 result depends on the choice. The
owner must confirm it before Phase 2.
