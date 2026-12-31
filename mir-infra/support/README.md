# Opcode support table

`matrix.py` measures what the public `gmir` executable supports for each generic opcode of
[integration/opcodes.txt](../../integration/opcodes.txt). It writes `docs/opcode-matrix.json` with each result and
`docs/opcode-matrix.md` with one row for each opcode.

## Run it

You need Python 3.13, the compiled Lean library (`lake build`) and the C++ driver (`sh mir-infra/build.sh`).

```sh
python3 -B mir-infra/support/matrix.py run --json docs/opcode-matrix.json --markdown docs/opcode-matrix.md
```

A complete run starts many `gmir` processes. `--jobs` sets how many run at the same time (at most 4 by default), and each can
need 4 GB of memory. For a part of the table, give a regular expression:

```sh
python3 -B mir-infra/support/matrix.py run --only '^G_(ADD|PHI)$' --json part.json --markdown part.md
```

`run --shard N/TOTAL --json PART.json` measures one part of the probes, and `join` makes the complete table from all parts. The
split is a fixed round robin over the probes. A mutant runs in the shard of its probe. Both commands stop if the shards do not
have each probe exactly one time. The table of `join` is equal to the table of one complete run.

The exit code of `run` without `--shard`, and of `join`, is 1 if the table has anomalies. The other commands start no `gmir` process:

| Command | Purpose |
| --- | --- |
| `matrix.py list --shard N/TOTAL` | list the probes of one shard |
| `matrix.py join PART.json ... --json FILE.json --markdown FILE.md` | make the table from the files of all shards |
| `matrix.py render FILE.json --markdown FILE.md` | write the Markdown table again |
| `matrix.py compare OLD.json NEW.json` | exit with 1 and list the differences, if the results are different |
| `matrix.py anomalies FILE.json` | list the anomalies |

For each push to main, the CI jobs `support-part` measure the parts. The job `support` joins them to
the table and keeps it as the artifact `opcode-matrix`. If `docs/opcode-matrix.json` is in the repository, the job fails when the new table is different. After an intended change of the
product, copy the two files of the artifact to `docs/`.

## What it measures

`probes.py` has the probes. A probe is one fixed instruction at one fixed type. No value is sampled.

- **Rewrite path**: `gmir verify` gets a rewrite with the instruction on both sides. If the driver has no verdict for the
  rewrite, it compares two functions with the same meaning. A verdict from this second path counts here also.
- **Function path**: `gmir diff --forward` gets two MIR functions with the instruction. `gmir diff` makes no proof for equal
  functions, so the two functions also have the operations of an independent calculation in a different order. A few probes,
  for example a store and control flow, have their own valid change. A strict `gmir replay` follows.

Each probe gives an identity that must be `PROVED`. If the driver proves it, the mutant runs also: the second side then gives a
wrong result and must be `REFUTED`. A probe with the name of a file in `examples/` has no mutant. It is a complete rewrite of
which the driver knows the pattern.

LLVM gives some opcodes no bit-exact meaning, for example `G_FSIN` and `G_FENCE`. A proof with such an opcode has the field
`preservation` with the names of these opcodes. The value of the opcode is not known, so its mutant must be `UNKNOWN`. If a
mutant is `REFUTED`, the counterexample depends on a value that is not known, and the result is an anomaly.

An atomic access has a model with one thread only: a load, an operation and a store. A verdict that depends on this model has
the field `sequential`. For the floating-point forms of `G_ATOMICRMW_*`, the written value is not known, so these results also
have the field `preservation`, and the mutant must be `UNKNOWN`.

## Read the states

| State | Meaning |
| --- | --- |
| `supported` | For one type or more, the identity was proved and replay accepted it. If the probe has a mutant, it was refuted and replay accepted that also. |
| `sequential model` | The same as `supported`, but only for one thread. The opcode is an atomic access. The verdict says nothing about other threads. |
| `proof only` | The identity was proved, but the driver found no counterexample for the mutant. |
| `sequential proof only` | The same as `proof only`, but only for one thread. The opcode is an atomic access. |
| `licensed` | The change needs a fast-math flag of the first side. The answer is `LICENSED`, it names the flag, and replay accepted the proof. |
| `preservation only` | The identity was proved for each possible value of the opcode, and replay accepted it. The proof shows that the change keeps the operation, its operands and its use. It says nothing about the value. |
| `pattern only` | The driver rejects the opcode in an ordinary rewrite and accepts it in one closed library pattern. |
| `unresolved` | The driver accepts the opcode, but it gave no proof (`UNKNOWN` or `TIMEOUT` in `results`). |
| `unsupported` | The driver rejects the opcode. The table gives the reason of the driver. |

The state of an opcode is the best state of its types. The table lists the types of each state and the reason for each type
without support. A state is a statement about these probes. It is no statement about each type, flag, target or context.

In the JSON file, `results` has the probe results (`observed`, `expected`, `replay`, `scope`, `reason` and `engine`), `opcodes` has
the states, and `summary` has the number of opcodes in each state for each category. `provenance` has the LLVM pin and the
commit, and `compare` ignores it. `anomalies` has each result that contradicts its obligation: a mutant that was proved, an
identity that was refuted, a counterexample that depends on a value that is not known, evidence that replay did not accept, or a process without a verdict. An anomaly needs an
examination. It is not a state of an opcode.

The output has no time, host or path, so the same product gives the same table. The exception is `TIMEOUT`: one Lean call has a
limit of 60 seconds, and a much slower machine can reach it.
