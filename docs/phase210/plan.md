# Phase 2.10 acceptance plan

English index of every data row and checkbox in the assignment of 2026-12-24.
The original SHA-256 is `62ad3a1ab9be45a7cc6c61b1eeb2c92a46b77e6842b5886a6ae75c38c6c206d2`. Numbers refer to its lines.
The [design](profiles.md) defines the interpretation of each requirement. The [ledger](ledger.json) binds each ID to its owner and evidence.

| ID | Required outcome |
| --- | --- |
| 210-L15 | Versioned comparison, reconstruction and rejection of forged profiles |
| 210-L16 | One entry domain for proof, refutation, composition and replay |
| 210-L17 | Prove three real stores and refute wrong packs |
| 210-L18 | Transfer justified premises across regions, PHIs and loops |
| 210-L19 | One real instruction with mapping, EXEC and side effects |
| 210-L20 | Regression, certificate isolation, timings and formal discovery |
| 210-L43 | Representation and stage |
| 210-L44 | Machine, layout, ABI and provenance |
| 210-L45 | Execution semantics on each side |
| 210-L46 | Input relation, states, direction and observations |
| 210-L47 | Independent proof fragment |
| 210-L55 | GMIR to GMIR with shared inputs and directed refinement |
| 210-L56 | GMIR to Machine via ABI and register mapping |
| 210-L57 | Machine to Machine with observable state and effects |
| 210-L65 | Representation-specific registers and aliases |
| 210-L66 | Ordinary physical live-ins fixed until definition |
| 210-L67 | Distinguish poison and undef from ISA bits |
| 210-L68 | Instruction-specific integers and shifts |
| 210-L69 | Prove mapping of memory bytes, spaces and permissions |
| 210-L70 | Flags, FP mode, rounding and denormals |
| 210-L71 | Model supported implicit uses and definitions of EXEC, VCC and SCC |
| 210-L79 | Keep the behavior relation |
| 210-L80 | Keep Program.RefinesOn and source termination for total |
| 210-L81 | Keep quantified shared choices |
| 210-L82 | Register predicate inside the memory claim |
| 210-L83 | Entry predicate inside the FP environment and refutation |
| 210-L84 | Retain GMIR checks and add a separate target importer |
| 210-L85 | Preserve target and snapshot provenance |
| 210-L86 | Origin-based inputs and admissibility |
| 210-L87 | Same-level compatibility and registered cross-level mapping |
| 210-L88 | Reconstruct from raw snapshots |
| 210-L146 | One resolver and separate targetCompatibility |
| 210-L147 | Refuse unsupported, conflicting or missing stages including explicit requests |
| 210-L148 | Bind profile, premises, ABI, register mapping, observations and models to contract and caches |
| 210-L149 | Refuse v1 evidence without upgrading |
| 210-L159 | Shared arbitrary fixed physical bits |
| 210-L160 | Defined physical COPY without assuming dereferenceability |
| 210-L161 | Virtual COPY propagates the origin |
| 210-L162 | Choice for implicit definitions and undef uses |
| 210-L163 | Freeze per execution with shared result |
| 210-L164 | Prove region, PHI and loop facts or retain possible poison |
| 210-L165 | Consistent storage for aliases or refusal |
| 210-L171 | Derive two-sided entry conditions independently of total |
| 210-L172 | Apply the domain in all program interpreters |
| 210-L173 | Conjoin register and memory premises |
| 210-L174 | Check witnesses under the same domain |
| 210-L175 | Use the domain in symbolic search and candidate validation |
| 210-L176 | Retain internal poison from flags |
| 210-L190 | i8 at offsets 0 through 3 reads 42, poison, 17, 99 |
| 210-L191 | i16 at 0 reads poison |
| 210-L192 | i16 at 2 reads 0x6311 |
| 210-L193 | i32 at 0 reads poison |
| 210-L194 | Four i8 lanes read 42, poison, 17, 99 |
| 210-L209 | General packing theorem for all inputs |
| 210-L210 | Memory composition with address, size, endian, permission, alignment, bounds and frame proofs |
| 210-L211 | Real gfx1250 captures with original alignment |
| 210-L212 | Explain old witnesses and update expectations together with three certificates |
| 210-L216 | test_store_global_v4s8_align1 PROVED and replayed |
| 210-L217 | test_store_global_v4s8_align2 PROVED and replayed |
| 210-L218 | test_store_global_v4s8_align4 PROVED and replayed |
| 210-L219 | Shift 8 to 9, exchanged elements and wrong mask each REFUTED |
| 210-L220 | Internal partial nsw poison with strict scalar pack REFUTED |
| 210-L221 | Per-element freeze before packing PROVED |
| 210-L222 | Late freeze losing a defined byte REFUTED |
| 210-L240 | Propose register, exit, memory and mask correspondences |
| 210-L241 | Prove guarded edges, PHIs and loop obligations |
| 210-L242 | Reuse only with equal premises or a transfer proof |
| 210-L243 | Single block, diamond, loop, PHI, partial EXEC and missing edge proof |
| 210-L268 | Map inputs and logical outputs independently of temporary names |
| 210-L269 | Prove active and inactive add behavior and other observable effects |
| 210-L270 | Refute wrong operands, inactive writes and clobbers or refuse missing semantics |
| 210-L271 | Prove temporary renaming and refute observable output error on machine code |
| 210-L277 | Reject altered profile, version, origin or domain |
| 210-L278 | Reject altered ISA, wave size, ABI, exit or observation |
| 210-L279 | Reject resealed substitution across representations |
| 210-L280 | UNKNOWN without a Lean proof or valid witness |
| 210-L281 | Continue after timeout or rejected candidate |
| 210-L282 | UNSUPPORTED with the missing semantics or effect |
| 210-L283 | REFUTED with a replayed admissible function witness |
| 210-L321 | Three real gfx1250 stores proved at function scope with strict replay |
| 210-L322 | Account for every prior verdict and proposition change |
| 210-L323 | Positive, negative, tamper, cache and formal discovery checks |
| 210-L324 | Memory and strict replay entry coverage |
| 210-L325 | Compare timings under identical conditions |
| 210-L326 | Document supported profiles, CLI, acceptance and limits |
