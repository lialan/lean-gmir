# Phase 2.11 A · Audit and baseline

## Baseline identity

All product line numbers below refer to trunk `94e40790e6559ec59116a99195c927a2c3d48e32` (tree `2a2a2db7f91dca16feb5329c31a79c8cbe962124`).
The planning reference `e75b06c68ef09ecc7bbc88ac3f641b5fe5d5294d` has tree `27bc8c8b5bdd58f186101c18a007147045b81af3`.
Comparing recursive tree entries in the two local clones and then the differing blobs gives exactly two differences from reference to trunk.

* `GMIR.lean:9–10` imports Machine.Selected before Bridge.Edge. The import set is unchanged. The file digest changes, so evidence identity can differ.
* `docs/zero-fuzzing.md:670–688` retains the more detailed Phase 2.10 F table and the E table. The reference also has a duplicate F block after line 688. The Python paths, schemas, test sources and opcode file agree.

The [generic inventory](../../integration/opcodes.txt) is still **283** distinct opcodes (lines 1–283, SHA-256 `950f9a992255d2550934b01ce8034ae45ba31ec6de62ce0f68dde29efa1d6643`).
`integration/generic.py:8–24` checks it against GenericOpcodes.td and TargetOpcodes.def.
`tests/test_forms.py:117–123` checks equality with the union of the generic forms in `docs/phase26/coverage.json`.
This denominator measures inventory, including refusals.
No target opcode joins it.

## Counts and failures

**CI pending** for `94e40790e6559ec59116a99195c927a2c3d48e32`.
No complete CI result for that commit or a qualifying later commit was available for this audit.
No run number or measured suite totals can be assigned yet.

| Baseline series | PROVED | REFUTED | UNKNOWN | UNSUPPORTED | INVALID_INPUT |
|---|---|---|---|---|---|
| Complete applicable matrix | CI pending | CI pending | CI pending | CI pending | CI pending |
| Historical AMDGPU pairs (81) | CI pending | CI pending | CI pending | CI pending | CI pending |
| AMDGPU Legalizer (17 workloads, 701 function rows) | CI pending | CI pending | CI pending | CI pending | CI pending |
| One forward diff of the two captured functions below | 0 | 0 | 0 | 2 | 0 |

The last line is one observed CLI response with zero attempted proofs.
It supplies no suite, replay or timing result.
Wall time, peak memory and cache hit rate for the CI comparisons are pending.
`tests/test_profile_acceptance.py:48–78,327–349` and `docs/phase210/acceptance.md:77–92` identify the existing workloads.
The historical input is `tests/gmir/fixtures/corpus5.tar.xz` (SHA-256 `83a1744d20120b9aa6d622bb8260c3d12c8bb06b3119c58b62b7725142e12486`).
The product in `docs/phase210/baseline.json:2` belongs to the earlier phase.

### Failures tracked separately

* Suite failures, skipped jobs and strict replay failures for this base are **CI pending**. A missing result supplies no zero count. Earlier red runs before `00e56e1` predate the known repairs.
* The review of `00e56e1` reported a lost true REFUTED when a wide `G_ANYEXT` is inactive in the witness (`integration/region_program.py:1121`, `render_refutation`). Track the repair on main separately. A missing refutation there is a regression, never a correctness expectation. This audit makes no repair or reproduction claim for it.
* Both real SMIN3 changes encounter a coverage gap. They supply neither a function theorem nor a counterexample.

## Real AMDGPU input and output

[Fixture directory](../../tests/gmir/fixtures/phase211-smin3).
The build header `include/llvm/Support/VCSRevision.h:1` identifies LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
The capturing llc binary has SHA-256 `988688efbab861d2fed090698b3e62400f46588fd431d6565ec256272959839a`.
The binary digest identifies this build only. CI builds the same source revision.

| File | SHA-256 | Relevant lines |
|---|---|---|
| [input.ll](../../tests/gmir/fixtures/phase211-smin3/input.ll) | `ed2dc7de35c49b07b5d1472e6515c4e04f1efb5acb7809387c519cddf0b5afe2` | 6–20, signed minima with three i32 arguments and i32 return |
| [before.mir](../../tests/gmir/fixtures/phase211-smin3/before.mir) | `7395dd45769be09f9dda2df522c189f00a756fd72efb23d3bb91b75917925fb2` | 173–174 and 313–314, two G_SMIN instructions each |
| [after.mir](../../tests/gmir/fixtures/phase211-smin3/after.mir) | `a4ac2817548ead7d603bc9f3d92514864ad8312b928a746c0ed03cb07d6301b1` | 163–176 and 305–314, one G_AMDGPU_SMIN3 each, SI_RETURN observes $vgpr0 |

The printer uses i16 and i32 for the required s16 and s32 values.
Both entry blocks declare $vgpr0, $vgpr1 and $vgpr2 and copy full words.
The narrow function truncates all three words and sign extends the result.
The narrow target has generic arithmetic around the target instruction.
The wide target has only the three input copies, SMIN3, output copy and return.
The snapshots retain the embedded IR, triple, layout, CPU, ordered features and machine properties.

In the saved forward diff, both v2 contracts give the three physical inputs defined i32 values.
The old and new TargetProfile digests coincide even though only the new graph contains SMIN3.
Both profiles report gfx1250, Wave32 and the pinned model revision.
The supplied-file capture binds both snapshot hashes but has `captureCompiler=null` and `pairCheck.status=not-run`.
The compiler identity above comes from the build that produced the fixtures.
Both evidence manifests have null `functionHash` and `refutationHash`.
They record the same `checkerDeps` (`da83916e48b944710c1bfe6000c46b103cff0dbaa3341a0c4d545772c1e5b277`) and `searchDeps` (`7bbec45f6847cc8154ebbdca2868d7ec73b2103c86c7948fd497a11dae6a4b66`).

Reproduce from the root with an absolute pinned `LLC`, pinned `GMIR_IR_TOOLS` and the built `gmir` on PATH.
Use a fresh directory to avoid changing the snapshots.

```sh
set -eu
tmp=$(mktemp -d)
cp tests/gmir/fixtures/phase211-smin3/input.ll "$tmp/"
(
  cd "$tmp"
  for side in before after
  do
    "$LLC" -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 \
      -global-isel=1 "-stop-$side=amdgpu-regbank-combiner" input.ll -o "$side.mir"
  done
)
gmir diff "$tmp/before.mir" "$tmp/after.mir" --forward --output "$tmp/result"
```

The [CI regression](../../tests/test_smin3.py) regenerates and compares both complete files, runs MachineVerifier on each, checks the real product report and guards the frozen list and generic denominator.
In each function it follows the reported gap to the target instruction and compares its ordered reads with the leaves of the original nested minima.
`tests/matrix.py:160–162,177–218` discovers `test_smin3` as group 2 by filename.
`tests/production_requests.py:106` also includes its diff in request collection.
`tests/verdicts.py:146–154` finds the pair under fixtures independently of the 81 historical pairs.
`.github/workflows/ci.yml:48,105,124–129` supplies the pin, source audit and matrix.
The CI regression is pending.
When the interpretation becomes available, replace the limit assertion with the frozen F01 verdicts and strict replay, retaining this baseline record.

### Pinned LLVM basis

Paths in this paragraph are relative to LLVM at the pin.
`llvm/include/llvm/Target/GenericOpcodes.td:18–19` sets isPreISelOpcode on GenericInstruction.
Under `llvm/lib/Target/AMDGPU/`, `SIInstructions.td:4732–4734,4886–4890` derives AMDGPUGenericInstruction from it and gives SMIN3 one result and three same-type inputs with no side effects.
`AMDGPUPassRegistry.def:137` names the pass.
`AMDGPURegBankCombiner.cpp:518–549,557–559,586–587` matches a one-use nested operation in either order, checks VGPR banks and 32 bits or 16 bits with hasMin3Max3_16, maps signed minimum to SMIN3 and copies the flags.
These matcher guards describe generation. They do not license ignoring flags or effects in arbitrary MIR.
The category 2 and 3 boundaries include `SIInstructions.td:4787,4880,4898,4916,4934,5164` and the ballot intrinsic in `llvm/include/llvm/IR/IntrinsicsAMDGPU.td:2642`.

## Present behavior of the seven paths

Only the captured diff above was run for this audit.
The other entries follow the implementation and existing assertions at the base.

| Path | Current behavior and regression evidence |
|---|---|
| Generic-only GMIR | auto and gmir-v1 choose GMIR with shared defined physical live-ins, bits or poison, instruction choices and ordered observations. The pass, diff and offline chain expect Function PROVED. Swapped subtraction expects Function REFUTED. See `tests/test_semantic_profiles.py:63–92,139–158`. |
| Mixed generic and AMDGPU GMIR | Observed for min16 and min32, both endpoints are SSA, legalized, bank-selected, unselected and have failedISel false. Both resolve gmir-v1, same machine, statements target-independent. Both report UNSUPPORTED, reason unmodeled-target-opcode, basis regions, scope ValueSlice. The new graph retains the operation and unknown effect at bb.0/6 and bb.0/3 respectively. |
| Unsupported target opcodes | An undeclared pure G_AMDGPU_ operation gets an unknown effect. A memory form goes through effect classification first. A changed live unmodeled operation blocks a function claim. An unchanged projection can give NO_GMIR_CHANGE. See `tests/test_region_alignment.py:96–98` (SMED3) and `integration/regions.py:875–901`. |
| GMIR to machine | gmir-to-machine-v1 accepts the reviewed gfx1250 Wave32 add boundary with shared physical words and explicit frame. Lowering and commutation expect PROVED, a wrong source operand or SCC clobber expects REFUTED. Flagged cases have narrower support. See `tests/test_selected.py:78–100,112–169`. |
| Machine to machine | machine-v1 compares selected SSA with the same physical return locations and frame. Renaming and commuting add expect PROVED, wrong output computation expects REFUTED. Unsupported mappings and opcode forms fail closed. See `tests/test_selected.py:127–132,171–209,233–257`. |
| Strict replay | Checks pinned schemas, index, original snapshots, bindings, certificates and reconstructed function theorem or violation. Selected blocks have a dedicated adapter. A standalone statement remains ValueSlice. v1 comparison evidence and resealed mismatches are rejected. See `tests/test_semantic_profiles.py:91–137` and `tests/test_selected.py:50–76,211–232`. |
| Cold and warm proof caches | A cold proof lookup misses. An identical warm request replays stored certificates. Changing legalization changes the contract and causes misses even for the same subtraction. Selected function proofs bypass the local statement cache. See `tests/test_semantic_profiles.py:188–223` and `integration/regions.py:169–178,435–445`. |

## Four assumptions and their consumers

Here `core/` abbreviates `region-core/python/region_core/`, `schema/` abbreviates `region-core/schema/`, and unprefixed Python adapter paths are in `integration/`.
The first assumption is enforced literally.
The next two would be wrong shortcuts for existing checks.
The fourth describes the hazard of reusing the current generic path after an expansion.
There is no current function-level SMIN3 proof to invalidate.

### 1. GMIR implies target-independent semantics

| Location | Use and consequence |
|---|---|
| `core/contract.py:14–33,47–63,195–210` | target compares machine fields and provenance, then unconditionally sets statements to target-independent. build stamps v2. Different machines and contradictory settings block the instance. An open profile with merely missing features can still permit a generic theorem. That is insufficient to authorize a target instruction. |
| `core/profiles.py:29–62,65–73,85–90` | resolve defines both GMIR semantics from representation and memory alone. check reconstructs the closed combination and requires target-specific exactly when the target is selected. summary exposes this decision to generation and replay. |
| `schema/ComparisonContract.v1.json:112`, `schema/ComparisonContract.v2.json:103–146,298–345`, `core/schema.py:100–113`, `core/check.py:19,116–124` | v1 has only the independent label. v2 has a single pair-wide enum, endpoint representation and base semantics, no endpoint extension set. Closed validation and replay require this schema. |
| `target.py:37–53,78–92,122–151,186–247,257–270`, `region_graph.py:55–63,862–910`, `schema/TargetProfile.v1.json:5–63` | Pinned IR tools recover the machine header, layout, flags and attributes. Profiles record ordered features, wave, gaps, opcode table digest and model pin. The GMIR adapter supplies generic capabilities, pure effects and a non-applicable model. An installed table digest cannot identify which semantics a function requires. |
| `tests/test_refinement.py:445–472,474–530` | Different CPUs, feature order or module flags block both function verdicts. A local certificate can still refute a generic rule. These tests distinguish machine compatibility from the scope of the theorem. |
| `region_replay.py:83–117,152–159`, `regions.py:179–207,328–340,363–395,446–449,675–686,875–883` | Projection applies family hooks. Pair selection adds the memory suffix only. Preparation, choices, context, composition, realignment and reporting rely on these profiles and gaps. No per-operation target requirement survives separately. |
| `families/_selected.py:138–184` | Only the selected adapter overrides statements to target-specific, even for a cross-stage pair. It independently stamps and checks v2. |
| `tests/test_memory_kernel.py:103–110`, `tests/test_memory_model.py:104–119,147`, `tests/test_semantic_profiles.py:63–76,95,158`, `tests/test_selected.py:70`, `region-core/tests/test_schema.py:30` | Existing expectations include an open generic profile and explicit v2 schema callers. Preserve the generic case when introducing v3. |
| `core/contract.py:65–72`, `regions.py:875–879,1304–1321` | Equal projected bodies still consult hidden machine changes for unknown effects. Report coverage separately recognizes selected function claims without regions. An expanded GMIR comparison must retain its obligations even when its projected bodies coincide. |

### 2. A target-specific opcode implies selected MIR

| Location | Use and consequence |
|---|---|
| `gisel.py:180–202,436–486,496–543`, `regions.py:158–184,435–445` | No prefix-based switch exists here. Stage properties and an explicit request route to a validating adapter. A selected comparison is forward only. SMIN3 with selected=false reaches the ordinary graph. |
| `region_graph.py:88–139,328–345,426–539,682–700`, `families/__init__.py:91–128` | The real exclusion is in operation import. Memory and operand problems take priority, then lines 498–499 preserve an undeclared G_AMDGPU_ as unmodeled-target-opcode. Declaring it alone would bypass that guard. Modeled and exact check declarations and immediates without testing target applicability. |
| `analysis.py:15,942–977`, `region_graph.py:588–591,729–740` | With omitted successors the generic list helps infer fallthrough. An unrecognized final target opcode can leave the CFG partial. This conservative boundary needs separate review for a pre-ISel terminator or fallthrough. Keep the generic list fixed. |
| `families/_selected.py:16–19,43–88,90–135,158–165`, `schema/BoundaryBlock.v1.json:4–18` | The actual selected path validates complete add forms, register classes, target, flags, frame and selected destination. It cannot supply the interpretation of pre-ISel MIN3. |
| `tests/test_region_alignment.py:87–98`, `tests/test_region_fastmath.py:324–330,375` | Preserve the target gap for SMED3 and the separate FP refusal list. Neither test licenses treating every target instruction as selected. |

### 3. Register bank assignment implies instruction selection

| Location | Use and consequence |
|---|---|
| `region_graph.py:743–760`, `core/profiles.py:8–26,35–56`, `gisel.py:180–202,504–524` | YAML and dump properties distinguish stages. Valid bank assignment requires legalization. A selected endpoint additionally requires selected=true. SSA and failedISel are checked. The banked stage code is 2 and selected is 3. Preserve this distinction. |
| `analysis.py:352–366`, `region_graph.py:41,197,205–218,279,531–535`, `region_asserts.py:85–108` | The parser retains class or bank. GMIR uses widths and generally ignores bank identity for values. Extension assertions check bank compatibility. A target guard needing a bank must check the original annotation before it is lost. |
| `families/carries.py:29–44`, `tests/test_region_alignment.py:87–95` | A wide carry in a bank has unspecified upper bits and gets a type gap. Removing bank annotations alone from the generic fixture preserves its statement keys and seed classes. Neither rule establishes selection or target applicability. |
| `gisel.py:205–229,275–311`, `live_pr.py:45–58,130–147,184–209`, `models.py:587–603,632–644,957–959`, `selection.py:264–272` | Older extraction defaults to unbanked input and has a separate banked filter for an instruction-select run. Underscore-only COPY patterns restrict local extraction. The banked flag there describes a pass input or slice, never authority for the selected function path. |
| `cli.py:72–75`, `gisel.py:490–493,587–618,638–639,665–695`, `offline.py:14,97` | diff, pass and offline share the requested profile and batch path. Enforce the same property checks on supplied and captured MIR. See `tests/test_gisel.py:135,229`, `tests/test_semantic_profiles.py:160–186` and `tests/test_selected.py:78–100`. |

### 4. A generic theorem implies a target-independent application

A generic proposition can be shared.
Its application needs a checked link from the original operation, plus the extension identifier, version and model digest.
The following consumers currently have no such link.

| Location | Identity and current boundary |
|---|---|
| `region_capture.py:98–149,173–182,245–275,291`, `schema/Capture.v1.json:9–16`, `core/contract.py:75–124`, `gisel.py:535–543` | Capture binds raw hashes, compiler information when available, pass checks and patch trust. Supplied diff has null captureCompiler and a model pin. Those two identities are distinct. Enforce compiler requirements before any expansion. |
| `region_capture.py:84–95,141–142`, `region_replay.py:185–194` | Capture and strict replay compare the snapshot with the dump frame via same_function and program. They call build_graph without a target profile and compare content_digest without instruction origins, falling back to block starts and instruction text on a reading error. This path must keep the original target opcode, flags, operand identities and effects distinct from any generic expansion. |
| `gisel.py:611–619,637–639`, `offline.py:93`, `regions.py:181–186`, `region_replay.py:83–95,114–116,206–215`, `region_graph.py:910`, `families/_selected.py:90–100,144–155` | Pass and offline can supply a compiler record. GMIR generation and replay both pass its revision into family hooks but leave the compiler argument of build_profile at None. A GMIR profile digest alone therefore cannot attest the capture compiler. Selected preparation passes the compiler record through to the profile. |
| `region_replay.py:43–49,62–103,114–139`, `region_graph.py:763–809`, `schema/FlowGraph.v1.json:78–91,127` | Raw coverage hashes lines and types. Lower and project can change opKeys while retaining origins. derived checks original owners and adjacency. Revision checks see projected DAG nodes or contextual text. Two stable minima alone cannot prove that the original operation was applicable. |
| `family.py:203–207`, `region_graph.py:913–921`, `region_float.py:1260–1264,1297–1308`, `region_float_memory.py:61–81` | The raw graph reader runs lower without the production project hooks and has no capture revision. The FP readers add their own choice sites. An operation reaching these readers cannot assume that production projection already checked its target conditions. |
| `core/graph/model.py:22–30`, `regions.py:188–200,875–878`, `region_replay.py:284–286,334–352` | content_digest drops rawDigest, profileRef and instruction origins. Equality can short-circuit to NO_GMIR_CHANGE. The function key substitutes normalized graph hashes in the contract. Preserve target identity across normalization even when both lowered bodies match exactly. |
| `core/keys/__init__.py:29–31,112–139`, `core/alignment/__init__.py:19`, `core/alignment/plan.py:223`, `core/closure/__init__.py:161–166,197–225,294`, `core/discovery/__init__.py:14–44` | Structural keys see projected opcode, flags and types. Seeds, alignment and region pairs carry graph and contract hashes. Relations bind alignment and region IDs. Reusing a cut cannot restore semantics absent from these inputs. |
| `core/statement/__init__.py:40–61,85–115,133–165`, `proof.py:1304–1313`, `regions.py:236–245,261–281` | Canonical expressions and local keys bind DAG, direction, conclusion, kind and checker. Standalone keys include layout. A normalized theorem key has no separate target application. |
| `live_pr.py:314–339`, `regions.py:1059–1061`, `region_replay.py:382–405` | Local PR obligations use Batch.local and report the rewrite key and scope. Standalone replay verifies the raw rewrite hash and reconstructs the local key. Neither supplies an enclosing function contract. |
| `core/instances.py:6–24`, `core/evidence.py:8–17,38–60`, `core/binding/__init__.py:43–129,181–217`, `core/proofplan.py:40–61,135–179` | Region and instance records bind profile, contract, raw coverage, ports, frame, graph IDs, statement and binding. The proof plan joins templates and instances. Preserve original operation justification here as well as in the function claim. |
| `regions.py:1023–1035,1040–1051,1109–1147,1182–1238`, `verify.py:22–61`, `gisel.py:546–555` | In-memory answers group by profile_key then text. The key takes endpoints and machine summaries but omits full profile hashes, entry predicates and targetCompatibility. Text deduplication also occurs within a verification batch and for reporting. Reporting counts must never authorize reuse. |
| `core/profiles.py:76–82`, `core/store/__init__.py:16–42,78–86`, `regions.py:196,1121–1145,1203–1236` | Disk keys include sorted requesting domains and the initial statement or later rewrite with checker identity. The domain omits graphs and fragment. A hit compares DAG and premises, then replays the certificate. An extension erased before contract creation would stay invisible. |
| `tests/test_region_hardening.py:304–337`, `tests/test_semantic_profiles.py:188–223`, `docs/phase210/profiles.md:47–59,72–77` | The same pure local goal survives CPU or wave mismatch while the instance is blocked. The contract digest and local cache domain change with semantic fields. Preserve this separation when binding an extension. |
| `regions.py:532`, `region_chunks.py:228–259,287–296`, `tests/test_region_incremental.py:131–160` | Chunks bind checker, semantic domain, module name, source and transitive imports. The top is rebuilt. Local and chunk caches both need full application dependencies. |
| `region_compose.py:147–159,823–894`, `region_program.py:178–226,343–377,550–566,602–635,1303–1309`, `region_memory.py:458–475,1672–1685` | Composition and the Lean renderer consume projected programs, entry and local results. A theorem for that representation still needs the target interpretation. Preserve the sequential memory premises. |
| `region_semantics.py:16–60`, `symbolic.py:28–37`, `symbolic_ops.py:169–190`, `symbolic_program.py:282`, `regions.py:802–852`, `region_program.py:1121–1192,1273–1298` | Executable and symbolic paths see projected expressions. Only a legal entry and Lean-checked violation can refute. Reconstruct the target binding for the witness too. |
| `dependencies.py:13–32,47–62`, `proof.py:33–41,1412–1424`, `library_check.py:28–55` | Checker digests cover Lean, families, adapter, core and schemas. Search sources have a separate digest. A library content check and global checker identity cannot supply per-function semantic requirements. |
| `schema/AlignmentPlan.v1.json:48`, `RegionPair.v2.json:28,119`, `RelationSet.v1.json:4`, `InstanceRecords.v1.json:13,41,62`, `ProofPlan.v1.json:5`, `FunctionProof.v1.json:14`, `FunctionRefutation.v1.json:13`, `EvidenceManifest.v1.json:4–42`, `RunIndex.v1.json:26` (all under schema/) | Contract, alignment, instance, certificate and semantic keys carry the resulting identities. Both success and failure evidence need review when the schema changes. |
| `regions.py:915–953,984–1015,1241–1295`, `core/evidence.py:21–24,38–60`, `core/check.py:41–68,89–150,226–284` | Reports and manifests bind files, profiles, graphs and the function proof or refutation. The checker rebuilds both sides and the contract, checks alignment and binding and rejects target, memory and capture gaps for both verdicts. |
| `region_replay.py:179–271,306–359,382–405,418–489`, `families/_selected.py:299–336` | Strict replay rebuilds from snapshots, checks the index and rechecks evidence independently of proof search. Keep extension resolution on this trusted path. Rehashed evidence must never choose its own semantics. |

## Existing reusable parts and limits

Several generic operations already depend on the target during import, even with the pair-wide `target-independent` label.
The resulting graph can contain ordinary generic nodes.
These checks explain why a projected opcode list alone cannot recover the original assumptions.

| Location | Existing target condition |
|---|---|
| `families/truths.py:20–21,51–86`, `region_graph.py:831–845`, `families/vectors.py:11–14`, `families/loads.py:10–13` | The triple controls wide scalar boolean lowering, vector boolean contents and index width. Scalar and vector rules have different target sets. |
| `families/floats.py:58–64`, `region_float.py:256–267,1308`, `region_float_memory.py:61–68` | The AMDGPU path can project an i32 G_FCMP result for half or single precision to a one-bit test and zero extension. Reconstruction needs the architecture and FP environment. |
| `region_graph.py:848–859`, `region_pointer.py:134–151,336–352`, `region_memory.py:403–421` | The triple and layout constrain pointers, integral address spaces, null values and aliasing. Object correspondence and entry status constrain LDS symbols. These checks do not imply privacy or remove the sequential interference premise. |

* **Families.** `docs/families.md:8–28,57–96`, `family.py:53–103,192–232,239–288` and `families/__init__.py:21–88,97–136` define sorted local collection, duplicate ownership checks, type and flag rules, lowering, projection, replay hooks and tests. `families/vectors.py:11–22`, `families/pointers.py:8–18` and `families/loads.py:10–18` already use adapter hooks. No second registry is needed.
* **Worker capabilities.** `Main.lean:1–5` installs AMDGCN and `MainCore.lean:1–4` uses the generic worker. Both use `pure-stable-scalar-v1` and the same LLVM pin (`GMIR/Worker.lean:10–23,146–156`, `worker.py:22–29,189–212`). The worker lists available gfx1100 intrinsics separately from checked rules. `proof.py:28–46` binds the worker header in the checker digest and reads the checked rules. Neither the header nor the available intrinsic list determines which extensions an endpoint requires. See `tests/test_region_core_exe.py:28–69`.
* **MIN3/MAX3.** `slices.py:14,320–347` gates the local target spelling by architecture. The standalone reader uses the `MINMAX3` map in `mir.py:816,1018–1025` and dispatches to `fixed.py:198–202`. That code checks shapes and flags and emits two binary nodes per lane. It takes no target profile. The separate family mechanism in `mir.py:837–841,1060,1085–1100,1116` emits a tree from `Operation.expand`. SMIN3 has no such declaration at the base. See `examples/min3-known.mir:3`, `examples/max3-sign.mir:5` and `tests/test_cli.py:1025,1057,1354`. `families/arithmetic.py:53–70`, `GMIR/Region.lean:49` and `GMIR/Decode.lean:47` supply strict signed minimum. `GMIR/Transfer.lean:31–52` proves a fact transfer. `GMIR/VectorLanes.lean:286–308` covers signed order and strict regrouping. None binds the original target instruction to its function.
* **Choice sharing.** `region_graph.py:404–466,787–809` records undef slots and checks contiguous derived operations. `region_choice.py:27–38,160–174,201–223,244–286,473–487` keys reads of an `IMPLICIT_DEF` register by owner and register. `families/choices.py:36–37` gives `G_IMPLICIT_DEF` a choice at the definition and the importer refuses ambiguous uses. Preserve the original owner across expansion, read each operand once and retain separate choices across instructions.
* **AMDGPU intrinsics.** `mir.py:260–261,571–585,697–701,1058–1060`, `AMDGCN.lean:7–19,50–87` and `proof.py:931–944,968–970` implement a separate local gfx1100 IEEE-preserve adapter with typed signatures including 24-bit multiplication, bit fields and FP classification. `models.py:448–491,859–888,984–991` includes control, stack, DS and uniform read-first-lane models. Their explicit premises cannot be inherited by arbitrary GMIR.
* **State and register premises.** `GMIR/WaveExit.lean:211–221` requires uniformity and an active lane for readFirstUniform. `models.py:923–950` and `GMIR/InlineAsm.lean:5–18` check low-half register glue around an opaque state transition. Both depend on more than the operand widths.
* **Packed and bfloat rewrites.** `models.py:494–508` and `GMIR/AMDGPUState.lean:5–16` treat the two FP8 or BF8 conversion bytes as arbitrary shared bits and prove a mask identity for the preserved half. `models.py:355–387`, `GMIR/BFloatLower.lean:5–13,182,217–225` and `GMIR/BFloat64.lean:180` separate integer rounding from the quiet NaN payload premise of the arithmetic rewrite. See `tests/test_cli.py:1368–1369,1561,1728–1742`.
* **Mode and approximation limits.** `float_env.py:24–66,84–111` distinguishes shader defaults, explicit environment operations, approximate AMDGPU intrinsics and the flush steps of widened conversions. `float_wide.py:49–53,141–161` includes the widened bf16 FMA reading. These rules do not supply a target MIN3 floating-point interpretation.
* **Local target projections.** `live_ir.py:45–56,72–87` and `live_slices.py:9–38` restrict terminal readfirstlane comparisons to per-lane arguments and guard removed freezes with defined inputs. `slices.py:341–347` projects CVT_F32_UBYTE to byte extraction and unsigned conversion under an AMDGPU triple. `symbolic_ops.py:179–186` encodes signed and unsigned low and high i24 products and binary extrema. `tests/test_cli.py:721–742` checks the intrinsic profile and signedness. None of these paths authorizes a wave operation in the function verifier.
* **Floating point.** `models.py:1009–1013` and `GMIR/AMDGPUState.lean:59` cover a specific inner nnan clamp to FMED3 with bounds 0x40000000 and 0x40800000. `mir.py:1003–1004` refuses unmatched forms. `families/floats.py:51–77`, `float_env.py:138–213` and `region_float.py:126–140,217–239,405–447` derive format and mode conditions. `float_boundary.py:26–60` classifies unsupported FP targets. Keep mode-dependent and execution-state-dependent instructions refused with their missing model.
* **Selected MIR.** `families/_selected.py:206–296`, `symbolic_selected.py:5–10` and `GMIR/Machine/Selected.lean:142–164,178–218,240–259` bind add and frame claims directly. `docs/phase210/profiles.md:30–60`, `entry-contract.md:13–25`, `edges.md:3–23` and `machine.md:10–42` describe entry, composition and selected scope. These are compatibility constraints.
* **Read-only references.** The repository and both inspected checkouts use Lean 4.37.0. lean-rj-arith at `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` has `RjArith/Api/IntegerArith.lean:525–526,780–781`, `RjArith/Int/Int16Ternary.lean:136–143` (element_min3_max3) and `RjArith/Int/MinMax.lean:78–83,132–139` (lane_chains). These are defined-bit results. Poison and instruction choices remain GMIR obligations. lean-rj-isa at `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5` includes selected encoding checks in `RjIsa/Decode/Gen/Cdna5Checks.lean:623,665`. `tests/machine/IsaBridge.lean:1–18` illustrates isolation of a machine bridge. No package dependency, ISA claim or bridge change is needed for this audit.
