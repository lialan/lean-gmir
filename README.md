# lean-gmlir

Lean 4 proofs and executable checks for native GlobalISel generic machine IR
(GMIR). The library imports as `GMIR`. The executable is `gmir`. Neither needs
an MLIR translation or an LLVM installation.

**Research only.** The checked catalog uses `pure-stable-scalar-v1`. A proof
relates all ordered outputs under one input environment. Defined source values
must be preserved. A poison source permits refinement. The scalar profile
rejects instruction flags. Separate fixtures exercise choice, flag and lane
behavior under additional assumptions. The production allowlist in
[policy.json](integration/policy.json) is empty.

## Run the library

Use Linux, Git, Bash, Python 3.13 and elan with the toolchain in
[lean-toolchain](lean-toolchain). Run commands from the repository root.

```sh
bash integration/generic.sh
PYTHONPATH=integration python3 -S - <<'PY'
from worker import call
cap = call("capabilities", [])
print(cap["profile"], len(cap["checked"]))
PY
```

The script builds with Lake, checks the proof registry and exercises the
worker. It writes `.build/generic.json`. The opcode inventory covers the 283
declarations at the LLVM pin. The scalar DAG currently has executable probes
for 79 of them. A probe checks concrete inputs. Registry entries record
specific proved statements.

[Decode.lean](GMIR/Decode.lean) validates the DAG. [Main.lean](Main.lean)
handles length-prefixed JSON. [worker.py](integration/worker.py) checks
framing and checker identities. [test_worker.py](tests/test_worker.py) has
examples including corrupted certificates. Registry replay uses
`leanchecker GMIR` and a separately interpreted registry. Other supported
statements are reconstructed in fresh Lean processes by
[Batch.lean](integration/Batch.lean). The axiom allowlist contains
`propext`, `Classical.choice` and `Quot.sound`. The Lean kernel, toolchain,
decoder, translation from the consumer and the correspondence with LLVM
remain part of the trust or review boundary.

## Reproduce the consumer checks

The numbered patches in [integration](integration) apply to
[gisel-egraph-synth at a7472983d](https://github.com/lialan/gisel-egraph-synth/tree/a7472983dd51748e8c1a8669f1335991f7c5cd4b).
Setup needs read access over SSH or a local Git repository containing that
commit. It creates a detached checkout in `.consumer` and checks its patched
tree. Keep local edits out of that checkout.

```sh
bash integration/setup.sh
# Alternatively, pass the local repository path as the first argument.
bash integration/setup.sh --check
bash integration/check.sh --core
```

The research runner uses Python's standard library with site packages
disabled and rejects a visible Z3 executable. Keep the optional oracle
environment off PATH. The core run rebuilds the inventory and exercises
both recheck and emission paths without compiling LLVM.

| Pinned population | Checked scalar mappings |
| --- | --- |
| 128 ordinary rules | 557 selected clauses, 38 unselected clauses, 555 DNFs |
| Ordinary target groups | 31 base IDs, 149 DNFs, 4 additional commuted XOR checks |
| Joint catalog | 21 rules, 42 mappings |
| Joint candidates | 177 records, 318 mappings including 49 registry hits and 269 reconstructed proofs |

These populations overlap. The target groups contain 34 variants and 99
matcher records. The inventory marks 24 selected clause maps and 24 DNF
maps with infeasible guards. They contribute no evidence of a possible firing.

[FactImplication.lean](integration/FactImplication.lean) checks implication
over consistent known bits, definedness and FP analysis facts.
The Lean search splits positive formulas into consistent extensions. The
adapter supports all 595 clause maps, including integer precision, FP class
masks and integrality. It also handles the consumer's eight integer range
predicates on binary16, binary32 and binary64 bounds.
The legacy implication check incorrectly used properties
of actual values for these FP facts. A finite integer need not have a reported
finite class mask. Patch 10 separates the two queries. Of 595 guards, 24 are
infeasible. Removing one atom at a time produces 567 queries. In 24 the
remaining facts still imply the guard. The other 543 yield counterexamples
checked against the consumer predicates. The rewrite itself might still be
valid. The optional oracle checks each verdict.

Patch 11 checks both consumer guard filters over the entire proved width
domain. For example, a zero sign bit implies an unsigned value below eight
at width four. At width eight it permits 127. The filters retain a guard
when a replacement lacks a schedule or an implication is inconclusive.
Run `python3 -S integration/dominance.py` to replay the 86 distinct
comparisons across the nine multi-clause rules. Patch 12 also rederives
all 27 rule substitutions from 225 distinct fact queries. It requires one
operand alignment to cover all widths and clauses of the replaced rule.
A substitute that requires a single use cannot displace a rule that allows
shared uses. This comparison uses generic costs and leaves target eligibility
and profitability to separate checks.

[vectors.py](integration/vectors.py) uses the pinned consumer's lane
expansion for integer build, concat, constant extract, insert and shuffle
expressions with stable inputs. Each proof checks one tuple of up to eight
outputs and sixteen scalar inputs. Dynamic indices and undefined shuffle
entries are rejected. Run the focused tests with
`python3 -S -m unittest discover -s tests -p test_vectors.py` after setup.

## Reproduce the compiler experiments

Install CMake, Ninja, clang, lld and LLVM build prerequisites. Either export
`LLVM_BUILD_DIR` for an existing build with its Git source tree at
[37a1706d0](https://github.com/llvm/llvm-project/tree/37a1706d0eac1774701a0a44d9fb4fa542f56fde)
or build the pinned submodule first.

```sh
git -C .consumer submodule update --init --depth 1 third_party/llvm-project
export LLVM_BUILD_DIR="$PWD/.consumer/build/llvm"
bash .consumer/scripts/build-llvm.sh
bash integration/build.sh
bash integration/check.sh
```

For a Linux file and process trace, run `bash integration/audit.sh` in place
of the final command with `strace` installed. The full run includes the core
checks, extraction and search, regeneration, plugin builds, 14 MIR instances,
negative controls, fold and intrinsic samples, offline e-graph proofs and
paired code generation. Use a separate checkout for concurrent runs.
The following commands recheck saved evidence in the same build.

```sh
python3 -S integration/fact_implication.py --check
python3 -S integration/results.py --check
python3 -S integration/clients.py --check
python3 -S integration/ledger.py --check
```

| Local artifact under `.build/` | Contents |
| --- | --- |
| `inventory.json`, `candidate-proofs.json`, `trust.log` | Width maps, proof tiers, witnesses and axiom reports |
| `guards.json` | Clause and width identities, implication queries and counterexamples |
| `discovery.json`, `parallel.json`, `history.sqlite3` | Recovered pilot rules, counterexamples, serial and parallel replay |
| `pilot.json`, `mir/instances.json`, `mir/add3.json` | Generated build, captures and a checked e-graph materialization |
| `codegen/measurements.json` | Per-case compiler arms, elapsed times and output identities |
| `results.json`, `clients.json`, `ledger.json` | Evidence index, solver import paths and opcode references |

The separate historical archive has 1,187 records and 2,366 maps. Only 30
maps still have their original query file. The optional commands below
reconstruct scalar proofs independently of file availability. The observed
counts are 74 registry matches, 1,948 reconstructed maps, 297 unproved and
47 unsupported. The archive has no deployment authority.

```sh
python3 -S integration/archive_replay.py
python3 -S integration/archive_replay.py --check
```

## Optional comparisons

Run `bash integration/veir.sh` to build the pinned VeIR integer bridge in
isolation. The core library uses Lean BitVec. For the legacy differential
tests use a separate environment after building the plugin.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r integration/requirements.txt
(
  source .venv/bin/activate
  bash integration/oracle.sh
  GIRS_TEST_REGION_BUILD=1 bash integration/consumer-tests.sh
)
```

The repaired legacy paths still use Z3. The static inventory identifies nine
direct non-test importers. The Lean pilot checks a restricted search, selected
MIR applications and a subset of the offline e-graph. General choices, flags,
FP and vector queries, dynamic applications and the full mining campaigns
remain unqualified. The AArch64 historical comparison uses external inputs
listed in [mibench.json](integration/mibench.json). Run
`python3 -S integration/mibench.py /path/to/corpus` with the three family
splits present. Performance limits are provisional. A successful research
run does not authorize a production switch.
