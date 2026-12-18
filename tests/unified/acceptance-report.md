# Native acceptance baseline, 2026-12-18

**PASS** at the following five revisions with Lean 4.37.0
(`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`). These results describe
the recorded run before the harness moved into GMIR. The newer smoke
check reports its own exact revisions in `verified.log`.

| Package | Accepted commit | Dependencies |
|---|---|---|
| lean-gmir | `fdb8be6bfe7648bb596035e0a0340ae35fc68323` | None |
| lean-rj-llvm-tv | `b91e999754e451f099248ce30b701cbf20b59cf1` | ISA and Nano |
| lean-rj-isa | `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5` | Arith |
| lean-rj-arith | `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` | None |
| lean-nano-llvm | `a1d0fe2d7319ab3f019147e8b1c8725bb1539902` | None |

| Check | Result | Scope |
|---|---|---|
| Resolution and build | PASS | Five unique external packages, one inherited Arith, 2,243 clean build jobs and 1,116 project and library olean headers checked |
| Proofs and native execution | PASS | All roots imported, kernel replay and native linking and execution succeeded |
| Trust | PASS | Eight proofs using standard axioms, one compiler-dependent control, all five repository trust checks |
| GMIR | PASS | 35 WordSym inputs, 22 PROVED, 11 REFUTED, 2 UNKNOWN, 33 accepted replays and six separate LLVM controls |
| Arith | PASS | 4,064 registered entries replayed with provenance, 55 with decided gaps, zero failures |
| ISA | PASS | 44 CI units and 3,033 CDNA4 plus 1,864 CDNA5 FFI checks |
| [Nano native CI](https://github.com/lialan/lean-nano-llvm/actions/runs/50229006041) | PASS | 108 LLVM IR tests, 12 script replays and 246 llubi tests |
| [TV Full CI](https://github.com/lialan/lean-rj-llvm-tv/actions/runs/50277452867) | PASS | 169 expected regression results, 272 controls, 45 timing tests, 210 AMDGPU tests, 108 expected matrix results including 36 strict proof replays |
| Certificates | PASS | GMIR RC1 guard and TV 4.36.0 sync and async certificates replayed in matching environments, rejected in 4.37.0 with exits 1, 3 and 3, then independently revalidated and replayed fresh |

## Trust and scope

The eight proofs use only `propext`, `Classical.choice` and `Quot.sound`.
They cover WordSym equality, poison refinement and its failed converse,
guarded refinement, saturating addition, full-EXEC Wave64 routing, Nano
add-zero refinement and TV's complete checked-sync fill claim.
The fill claim retains its modeled ABI, Wave32, buffer, concurrency and
synchronous memory assumptions. The separate `bitop` control relies on
native evaluation and receives no kernel-only proof credit.

## Measurements and limitations

The [baseline](performance-baseline.json) records cold and warm builds,
kernel replay, generation, certificate replay, sizes, latency and memory.
Per-command RSS uses Linux wait4. Process-tree memory uses a fresh cgroup
for each command. Historical cumulative child RSS from TV is excluded.
A 20-iteration paired follow-up did not reproduce the initial add3 tail
latency increase. Raw machine logs and certificates remain local.

| Remaining coverage | Status | Impact |
|---|---|---|
| Five native Rocjitsu semantics cases | FAIL | Pre-existing. Differential checks matched the native implementation. |
| Three multicast and two dispatch cases | BLOCKED | Missing hardware behavior in the model |
| Open solver obligations | BLOCKED | UNKNOWN results remain inconclusive |
| New physical GPU oracle collection | NOT RUN | Only registered vectors and emulator campaigns were checked |
| [Nano Web](https://github.com/lialan/lean-nano-llvm/actions/runs/50229005894) | FAIL | Known upstream patch failure outside native acceptance |
