# Machine-code proofs of the prover's Fiat-Shamir transcript

`formal/Proofs/lean_prover_asm` proves that the x86-64 and AArch64 assembly that the pinned `rustc` emits for the prover's Fiat-Shamir state (`FiatShamirState` of `crates/fiat_shamir_prover/src/state.rs`, at a scalar's three limbs) computes the transitions of the verifier's duplex sponge (`LeanVM.Protocol.Compile.Sponge`, `formal/Spec/Verifier/Transcript.lean`) on the state's bytes in memory, and writes nothing else outside its stack frame. Four entry points are proved on each architecture: `transcript_new`, `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce`. The proofs are over the instruction semantics of [Kraken](https://github.com/codygunton/kraken) and the `Host` infrastructure of `formal/Bridge` and `formal/Proofs/elf`, and they call the contracts of `keccak_f`, `memcpy` and `memset` that `formal/Proofs/lean_sig_asm` proves.

[`TCB.md`](TCB.md) says what the theorems prove, what is checked, what is trusted, and what stands between the proved instructions and a prover that runs.

In this tree the source is gone: `crates/fiat_shamir_prover/src/state.rs` is #1205's split of the prover's state, and this tree's crate, `crates/prover/fiat_shamir_prover`, has no such file. The committed `formal/Bridge/rustc/asm/transcript-*.s`, whose hashes `SHA256SUMS-transcript` pins and `ingest/faithful.sh` checks, and the committed known answers `scripts/transcript_kat.txt` are what the proofs and the checks read. `build-transcript.sh`, `scripts/transcript-kat.sh` and the `pin` part of `run/test-gates-mutation-transcript.sh` cannot run, and neither `formal/check-all.sh lean_prover_asm` nor CI runs them (`formal/check-all.sh` says why). Below, a mention of `state.rs` or of those scripts describes the build as #1205 made it.

The transcript is the first block of the package. Each block has a directory `Transcript/` in every library. The package also holds proofs on the pinned build of the whole prover: "The pinned prover's run" and "The pinned prover's commitment", below. Every other section is about the transcript's four entry points.

## The entry points

`formal/Bridge/rustc/transcript.rs` exports the four functions over caller memory, each a call of the crate's code on a state of 240 bytes:

| Entry point | Crate | Sponge the state stands for after the call |
| --- | --- | --- |
| `transcript_new(fs, iv, public_input)` | `FiatShamirState::new` | `seeded iv publicInput` |
| `transcript_observe(fs, x)` | `observe` | `observed sponge x` |
| `transcript_sample(fs, out)` | `sample` | `(sampled sponge).2`, with the challenge `(sampled sponge).1` at `out` |
| `transcript_absorb_nonce(fs, nonce)` | `absorb_nonce`, the step that ends a grind | `nonceBound sponge nonce` |

`duplex` and `absorb` are not exported: rustc inlines them into the four. A fifth export, `transcript_keccak_f`, has no statement ([`TCB.md`](TCB.md), "The build").

## Statements

The statement files are in `formal/Bridge/ProverAsm/Statement/Transcript/`. They import no proof (`formal/tools/statement-scan.py` checks it), and they and their local import closure are `formal/Bridge/` and `formal/Spec/`, whose owners `.github/CODEOWNERS` names.

| File | Defines |
| --- | --- |
| `Spec.lean` | `seeded`, `observed`, `sampled` and `nonceBound`: the verifier's `seedInput`, `absorb`, `squeeze` and `absorbNonce` at `keccakF1600` |
| `Layout.lean` | `StateBytes bytes sponge`, the 240 bytes of a state of a sponge, with `stateSize` 240, `scalarSize` 24, `digestSize` 32, `lanesOffset` 32 and `lanesSize` 200 |
| `X64.lean`, `Arm.lean` | for each entry point its hypotheses (`NewHyps`, `ObserveHyps`, `SampleHyps`, `AbsorbNonceHyps`, over `CallHyps`, `ReadOnlyBuf`, `WritableBuf` and `StateAt`), its regions (`newRegions`, `observeRegions`, `sampleRegions`, `absorbNonceRegions`), its stack budget, its run (`NewRuns` and the three others, each to `Returns`), and its two statements (`NewCorrect`, `NewConfined` and the six others); the record `Theorems` of the eight; `roundConstsBytes`, the read-only data in rustc's assembly that the loader places (`tableAt`); on AArch64 `RetOutside` and the code each call runs (`newCodes` and the three others) |

Their local import closure includes `Spec.Verifier.Transcript` of `formal/Spec` and, in `formal/Bridge` (modules `Bridge.*`), `Bridge.Elf.{X64,Arm}.{Basic,Data}`, `Bridge.Elf.ReadRegions`, `Bridge.Elf.X64.Spec.Got`, `Bridge.Elf.Arm.{Host,Spec.Mem}`, `Bridge.NativeRustc{X64,Arm}.Rodata.Names` (the `.rodata` label `roundConstantsLabel`), the shared programs `Bridge.NativeRustc{X64,Arm}.Code.Common.{Program,Memcpy,KeccakF}` and, on x86-64, `Memset`, and the ingested entry points `Bridge.NativeRustcProver{X64,Arm}.Transcript.Code.{New,Observe,Sample,AbsorbNonce}`.

A `Correct` statement says: in any Kraken `Host` that places the entry point's program and those of its callees (`keccak_f`, for `transcript_new` also `memcpy`, and on x86-64 `memset`), from any entry state that meets the hypotheses, every execution returns to the caller with the state at the first argument a state of the sponge named above, every byte outside the state, the output and the stack frame as at entry, and the callee-saved registers kept. A `Confined` statement is the same run from the entry state with every byte outside the declared regions unmapped.

`StateBytes` describes the next permutation's input, not the sponge's state: the tag of `ground` at byte 0 (`1` when a grind's challenge waits, else `0`), its three limbs at 8 (any 24 bytes when none waits), the 25 lanes of `duplexInput sponge` at 32, and the count of waiting scalars at 232, at most `rateScalars`.

## Theorems

| Theorem | Module | States |
| --- | --- | --- |
| `ProverAsm.Transcript.X64.theorems_hold`, `ProverAsm.Transcript.Arm.theorems_hold` | `ProverAsm/Transcript/{X64,Arm}.lean` | `ProverAsm.Statement.Transcript.{X64,Arm}.Theorems` |
| `new_correct`, `new_confined`, `observe_correct`, `observe_confined`, `sample_correct`, `sample_confined`, `absorb_nonce_correct`, `absorb_nonce_confined` | `NativeRustcProver{X64,Arm}/Transcript/Proof/{New,Observe,Sample,AbsorbNonce}.lean` | the eight fields of `Theorems`, each from its entry point's contract (`new_spec`, `observe_spec`, `sample_spec`, `absorb_nonce_spec`) |
| `ProverAsm.Witness.{X64,Arm}.new_hypotheses_hold_together`, `observe_hypotheses_hold_together`, `sample_hypotheses_hold_together`, `absorb_nonce_hypotheses_hold_together` | `ProverAsm/Witness/{X64,Arm}.lean` (library `ProverAsmWitness`) | on one `Host`, the programs of each entry point are placed and an entry state meets its hypotheses |
| `ProverAsm.Witness.{X64,Arm}.theorems_apply` | `ProverAsm/Witness/{X64,Arm}.lean` | every field of `theorems_hold` applies to those entry states |
| `ProverAsm.Witness.stateBytes_exists` | `ProverAsm/Witness/Layout.lean` | every sponge with at most `rateScalars` scalars waiting has bytes that are a state of it |

`#guard_msgs` on `#print axioms` pins `theorems_hold`, the four `hypotheses_hold_together` and `theorems_apply` of each architecture to `propext`, `Classical.choice` and `Quot.sound`, and `stateBytes_exists` to `propext`.

## How the proofs go

- `NativeProver/Transcript/Model.lean` writes the steps of `state.rs` on the three values the state keeps (the lanes, the count, the challenge a grind drew), and `Holds` says which sponge they stand for. `holds_seeded`, `holds_observed`, `holds_sampled` and `holds_nonceBound` prove that each step keeps it, on the sponge the statement names. `Layout.lean` relates `Holds` to `StateBytes` (`stateBytes_of_holds`, `holds_of_stateBytes`), and `Bytes.lean` reads each step as a write on the 240 bytes.
- `formal/Bridge/NativeRustcProver{X64,Arm}/Transcript/Code/` holds the four programs, ingested from `formal/Bridge/rustc/asm/transcript-{x86_64,aarch64}.s` during elaboration.
- `NativeRustcProver{X64,Arm}/Transcript/Proof/` holds three modules for each entry point, here for `transcript_observe`: `ObserveExec.lean`, its blocks run by the symbolic executor of `formal/Proofs/elf`; `ObserveInv.lean`, its contract (`ObservePre`, `ObservePost`) and what its states keep between blocks; `Observe.lean`, the contract proved (`observe_spec`) from those of its callees, and the two end lemmas. On x86-64 `transcript_new` has `NewState.lean` too, the state it builds in its frame. `Frame.lean` gives each `Confined` from the contract and each `Correct` from its `Confined` (`returns_of_post`, `returns_of_frame`), `Rodata.lean` gives `keccak_f`'s round constants from the statement's (`rcAt_of_callHyps`), and `Common.lean` holds the facts about bytes and loads that two entry points share.

## What a caller establishes

Every hypothesis reads the arguments from the registers at entry. `Mapped` says that the bytes are data memory, `NoWrap` that they do not wrap around the address space, and `Apart` that two ranges are disjoint. `ReadOnlyBuf` is a buffer that holds given bytes, does not wrap and is apart from the stack; `WritableBuf` is a mapped buffer that does not wrap and is apart from the stack and from the round constants. `StateAt` says that the 240 bytes at an address are a state of a sponge.

| Hypotheses | x86-64 (`formal/Bridge/ProverAsm/Statement/Transcript/X64.lean`) | AArch64 (`formal/Bridge/ProverAsm/Statement/Transcript/Arm.lean`) |
| --- | --- | --- |
| `CallHyps` | `StackOk` for the entry point's budget; the return address in the 8 bytes at RSP; the 192 bytes of the round constants at their label, `ReadOnlyBuf` | `StackOk` for the budget; the round constants as on x86-64; `RetOutside`: the return address in X30 is at no directive of the functions the call runs |
| `NewHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` of 240 bytes; the digests at RSI and RDX, `ReadOnlyBuf` of 32 bytes each; `GotAt` for the GOT slots of `memset` and `memcpy`, apart from the stack and `fs` | as on x86-64 in X0, X1 and X2, without `GotAt` |
| `ObserveHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` and `StateAt` a sponge whose `ground` is `none`; the scalar at RSI, a `ReadOnlyBuf` of 24 bytes, `Apart` from `fs` | as on x86-64 in X0 and X1 |
| `SampleHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` and `StateAt` a sponge; `out` (RSI) a `WritableBuf` of 24 bytes, `Apart` from `fs` | as on x86-64 in X0 and X1 |
| `AbsorbNonceHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` and `StateAt` a sponge whose `ground` is `none`; the nonce in RSI | as on x86-64 in X0 and X1 |

The stack budgets, in bytes below the entry stack pointer, with `keccak_f`'s (x86-64: its 288 bytes and its return address; AArch64: 192 bytes):

| Budget | x86-64 | AArch64 |
| --- | --- | --- |
| `newStackSize` | 624 | 528 |
| `observeStackSize` | 336 | 240 |
| `sampleStackSize` | 320 | 224 |
| `absorbNonceStackSize` | 320 | 224 |

- `transcript_observe` and `transcript_absorb_nonce` require that no grind's challenge waits (`noGround`). The code traps otherwise (`absorb`'s `assert!`), and the statements say nothing of a trap.
- `StateBytes` bounds the waiting scalars by `rateScalars`, four. Every state the four entry points leave meets the bound, and with it the code never reaches its call of `slice_index_fail`. The statements say nothing of a state with a larger count ([`TCB.md`](TCB.md), "The statement").
- The digests of `transcript_new` may overlap each other and the state: the code reads both before it writes the state. The second argument of `transcript_observe` and of `transcript_sample` is apart from the state.
- The AArch64 run ends when the program counter reaches the return address in X30, so an end statement that should mean that the function ran also assumes `RetOutside`, as those of the signature verifiers do.

## Trusted parts

| Part | Where | Role |
| --- | --- | --- |
| Statement files and their closure | above | say what is proved; read, not proved |
| Specification | `formal/Spec/Verifier/Transcript.lean` | the verifier's `Sponge`, `seedInput`, `absorb`, `squeeze`, `absorbNonce`; `keccakF1600` |
| Layout | `formal/Bridge/ProverAsm/Statement/Transcript/Layout.lean` | `StateBytes`: which 240 bytes are a state of a sponge |
| Assembly ingestion | `formal/Bridge/RustcIngest/` (Lean meta code) | turns `formal/Bridge/rustc/asm/*.s` into the Kraken programs during elaboration |
| Kraken's parsers and printers | `Kraken/{X64,AArch64}/Parser*` in the pinned Kraken | the parsers turn assembly text into `Program` values; `ingest/faithful.sh` uses the printers |
| Kraken's semantics | `Kraken/{X64,AArch64}/Semantics.lean` in the pinned Kraken | `step1`, the meaning of each instruction |
| The shared functions' proofs | `formal/Proofs/lean_sig_asm` (`keccakF_spec`, `Mem.Memcpy.memcpy_spec`, `Mem.Memset.memset_spec`) | proved there, on the programs the statements place; `ingest/shared.sh` checks that this assembly's copies are the same instructions, by comparing text |
| Lean kernel, compiler, runtime | the toolchain | check the theorems; run `check-transcript-kat` and the printers |

## What is proved: one configuration

A theorem here is about the instructions of one exact build. Five things fix it, and changing any of them can change the emitted instructions:

| Input | Value | Where it is fixed |
| --- | --- | --- |
| Source | `crates/fiat_shamir_prover/src/state.rs` and `crates/keccak256/src` at the checked-out commit | repository |
| Entry crate | `formal/Bridge/rustc/transcript.rs`, with `state.rs` as a module at `FiatShamirState<[u64; 3]>`, and `formal/Bridge/rustc/mem.rs`, in one LTO module with `keccak256` | `formal/Bridge/rustc/` |
| Compiler | the pinned `rustc` channel | `formal/Bridge/rustc/rust-toolchain.toml` |
| Flags | those of `formal/Bridge/rustc/build.sh` (plain `rustc`, edition 2024, `opt-level=3`, `codegen-units=1`, `lto=fat`, `panic=abort`, `-C llvm-args=-align-all-functions=4` on x86-64, no debug assertions or overflow checks, target CPU `x86-64` or `generic`, SSE/SSE2 and NEON disabled, crates without `std`), and on the entry crate `-Z inline-mir=no` under `RUSTC_BOOTSTRAP=1` | `formal/Bridge/rustc/build-transcript.sh` |
| Targets | `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`, each proved separately | `formal/Bridge/rustc/build-transcript.sh` |

The prover's own build is none of these: it compiles `state.rs` at `verifier::E` with the workspace's flags ([`TCB.md`](TCB.md), "The build").

## Reproducible assembly and hash pinning

`formal/Bridge/rustc/SHA256SUMS-transcript` pins the SHA-256 hashes of the two assembly files that the proofs read, `formal/Bridge/rustc/asm/transcript-{x86_64,aarch64}.s`.

```sh
formal/Bridge/rustc/build-transcript.sh          # writes asm/transcript-*.s, and fails unless the hashes match SHA256SUMS-transcript
formal/Bridge/rustc/build-transcript.sh --check  # rebuilds in two fresh trees at different depths, checks SHA256SUMS-transcript and asm/transcript-*.s
formal/Bridge/rustc/build-transcript.sh --pin    # writes asm/transcript-*.s and SHA256SUMS-transcript, after an intentional change
formal/Proofs/lean_prover_asm/ingest/aligns.sh   # writes asm/transcript-*.aligns, the alignment directives the ingestion reads (--check: fails when one is stale)
formal/Proofs/lean_prover_asm/ingest/shared.sh   # keccak_f, memcpy, memset and the round constants are those of the signature verifiers' assembly
formal/Proofs/lean_prover_asm/ingest/faithful.sh # each ingested entry point, printed and assembled, is rustc's
```

Only `--pin` writes `SHA256SUMS-transcript`, so any change to a pinned file fails `build-transcript.sh --check` until the assembly, `SHA256SUMS-transcript` and the proofs change together. The AArch64 file also holds the panic location of `absorb`'s `assert!` (the path of `state.rs` from `formal/Bridge/rustc`, the line and the column), so a Rust edit above that line changes it and moves no proved instruction. `formal/Bridge/rustc/build.sh` pins the signature verifiers' assembly in the same `asm/`, and each script leaves the other's files alone.

After an intentional change, follow `.agents/skills/formal-prover-asm-repair/SKILL.md`.

## How to run the gates

From the repository root:

```sh
formal/check-all.sh lean_prover_asm
```

It runs the scanners, the builds of `formal/Bridge` and of the package with the witnesses and the executables, `formal/tools/fast-check.sh` (no executable reaches the statement's slow Keccak), `ingest/aligns.sh --check`, `ingest/shared.sh`, `ingest/faithful.sh`, `run/test-gates-mutation-transcript.sh` without its `pin` part, `run/prover-check.sh` (the known answers and the axioms of the end theorems and the witnesses), `run/empirical-check.sh` (the pinned assembly run on the known answers, skipping the runs the machine cannot make), the axiom footprint of every module, and `formal/tools/kernel-replay.sh` on `formal/Bridge` and the package. It needs `rustup`, `cargo`, `clang` with the two musl targets and `llvm-readelf`; the empirical check also an LLVM linker (`ld.lld`, or the toolchain's `rust-lld`) and, for its emulated runs, `python3` with `unicorn`.

From `formal/Proofs/lean_prover_asm`:

```sh
python3 -I scripts/image-gen.py          # writes Contract/Prove/ImageObjectsAll.lean, which the build reads; first formal/Bridge/rustc_prover/pin.sh
scripts/place-gen.py                     # writes ProverAsm/Witness/Place/, which the build reads; first scripts/image-gen.py
lake build                               # every library, the witnesses among them, with warnings as errors
run/prover-check.sh                      # the known answers, then the axioms of the end theorems and the witnesses
run/axioms.sh                            # the axiom footprint of every checked declaration (--kernel: of the kernel-mode build)
run/test-gates-mutation-transcript.sh compare shared aligns place kat statement  # each gate fails on a real change (the part `pin` needs the source that is not in this tree)
run/empirical-check.sh                   # the pinned assembly, linked with run/replay-kat.c, reproduces the known answers (--strict: no run skipped)
```

`.github/workflows/prover-asm-proofs.yml` runs the same checks in one job, `lean-prover-asm-formalization` of `lean.yml`, with `run/empirical-check.sh --strict` (x86-64 on the runner's processor, both architectures under Unicorn), and the kernel replay on scheduled and manual runs only.

The package requires `formal/Proofs/lean_sig_asm`, `formal/Proofs/elf`, `formal/Proofs/fast`, `formal/Bridge` and `formal/Spec` by path, and Kraken and Mathlib at the commits `formal/Proofs/lean_sig_asm` pins.

## The pinned prover's run

These theorems follow one call of `leanvm_prover_prove` ("Prove") in the pinned x86-64 build of the whole prover (`formal/Bridge/rustc_prover`, one CPU tier, `x86v3clmul`), from its entry. Most of them say that every execution from the entry reaches one of the ends that they name. The first two rows say the most; the others are parts of them, or go on from them. **What they do not say** is the next section. A number, such as 2658, is a directive number of the ingested `prove_execution`. The modules are under `ProverX64V3Clmul/Execute/ExecOnce/`, unless the table gives another path.

| Theorem | Module | What it says of the run |
| --- | --- | --- |
| `prove_any_call` | `formal/Proofs/prover_end/ProverEnd/AnyCall.lean` | A legal call with any valid input, at any rate below `2^32`, comes to an end that `CallEnd` lists: a return with an error of the input, 2658 with all steps before it, a stop, or one of two open ends. The statuses are 16 (a rate that is not taken), 17 (a cell that was never written is read), 18 (the stack of the run's layout is too large), 32 to 41 (a fault), and 4 (from `start`; no refused request is tied to it). Each such return is one that the statement allows (`CallEnd.outcome`). The two open ends, `frame` and `lost`, are for faults only. |
| `prove_any_call_closed` | `formal/Proofs/prover_end/ProverEnd/AnyCall.lean` | The same call with neither open end (`CallEndClosed`): for a fault too the listed path ends in a return or at a named stop. A main frame of `2^28` cells or more is among the faults. A stop inside `segments::run` of a run that fails is then `SegStopLanes`, a stop of a contract that says more of an error, so neither theorem gives the other. |
| `prove_run` | `ProveRun.lean` | For an input on which the statement's executor halts, each execution comes to a state for which there is a path from the entry to it with one of four ends (`RunOut`): refused before `cpu::prove`, status 18, 2658 with all steps in order, or the first listed stop. After a return the caller's next call is legal, if the caller does its part. `prove_run_setups` also names the ends of the pool's two setups. |
| `prove_run_fit`, `prove_run_limit` | `ProveRunLimit.lean` | `prove_run`, with more said of a stop in `segments::run`. With the premise `eventsFit x.adv = true` (no instruction's hints look at more than `2^30 - 8` cells) it is a failed allocation: no capacity overflow and no `resume_unwind`. `prove_run_limit` has no such premise: the stop is a failed allocation, or `eventsFit x.adv` is false. `prove_run_fit` does not replace `prove_run`: it does not exclude an earlier state at an overflow's entry. |
| `prove_published_of_execute_limit` | `formal/Proofs/prover_end/ProverEnd/PublishedLimit.lean` | `prove_published`, where a stop inside `segments::run` is a failed allocation, or `eventsFit x.adv` is false |
| `prove_run_allocOnly`, `prove_run_allocOnly_setups` | `ProveRunLimit.lean` | With the premise of `prove_run_fit`: each state that `RunStop` lists on the path up to 2658 is at the entry of a failed allocation (`AllocAbort`), or it is inside a call of the setup of `TOPOLOGY` or `POOL`. The list has no label of an overflow or a panic outside these setups. `AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise. `start`'s contract is a premise that excludes a refused request for random bytes; coverage of a real process is not established. `_setups` names the ends of the two setups. This list is narrower than the one of `prove_run`. An earlier state of the path at another stop entry is not excluded, so neither theorem replaces `prove_run`. |
| `prove_run_known`, `prove_run_room` | `ProveRunKnown.lean`, `ProveRunRoom.lean` | `prove_run`, with the cause of a stop inside the setup of `POOL`: a failed allocation; a refused thread or an assertion of std on a thread's attributes, where a possible run from the entry to the stop makes a call that returns an error (it is not said that this run made it); std's thread ids used up, with its counter at `2^64 - 1`; or an end of a new thread's own start, which is a parameter. They take the premises of `poolInitIn_known`, among them `FewThreads` (fewer than 384307168202282326 threads on each possible run from the entry) and the contract of a new thread's start. `prove_run_room` also takes `IdsLeft`, on each possible run too, and has no end for used up ids; `prove_run_room_alloc` is this within the limit on the hints, where a stop in `layout_of` is at the entry of a failed allocation. No theorem gives these premises for a process. |
| `poolInit_along`, `poolInit_along_room` | `PoolTrace.lean` | For each modeled execution under these premises, and each place in it where the setup of `POOL` is entered with its precondition: the execution comes to a place where the setup has returned, or to one of the ends above. For a refusal the execution itself has, in this order and from the setup's entry on, the library's call, its return with an error, and the place where std reports it. The places begin at the setup's own call: nothing here ties that call to Prove's entry. |
| `RunOut.joins` | `RunJoins.lean` | Where `prove_run` comes to the end of the build, each dispatch of the model's run has its launch and then its join on the path, and at the join output `i` holds the model's segment `i`. For another end it says only that a state of the path is at Prove's return address or at a listed stop. |
| `prove_run_each`, `prove_run_own`, `prove_run_along`, `prove_layout_on` | `ProveRunEach.lean`, `ProveRunOwn.lean`, `ProveRunAlong.lean`, `LayoutOnRun.lean` | One given modeled execution from Prove's entry (`Trace`), under the premises of `prove_run` (for `prove_run_along`: of `prove_run_known`): it has a place up to which `RunOut` holds of its own states. An end inside a setup is then the entry of a call of the setup that this execution makes, and from there it comes to its end; in `prove_run_along` a refusal of the C library in `POOL`'s setup has the call, its return with an error and the stop at later places of this execution, in this order. `prove_layout_on` says the same of a failed allocation in `layout_of`. **One case is open** (`other` in `OwnEnd`): the execution is at such an end, but the call that is known has returned; how it came there is not said. |
| `RunOut.readyOn`, `CallEndClosed.readyOn` | `CommitReadyOn.lean`, `CallReadyOn.lean` | Where `prove_run` or `prove_any_call_closed` comes to 2658: `prove_execution`'s entry, 118, 1856 and 2656 are before it on the path, in this order, with the facts that the commitment gets. |
| `prove_published`, `prove_published_first` | `ProvePackets.lean`, `ProveFirst.lean` | At `prove_execution`'s entry, which a run from Prove's entry reaches, the state has the execution that `execute_once` published, which is the serial one (`PublishedEnd`). `_first`: for the first call of a process, from the loaded image and the process's start |
| `prove_passes`, `prove_links` | `ProvePasses.lean`, `LinksAtRun.lean` | The path to the end, one that the machine can take, has each pass of `segments::run` in order. At each pass the lists of linked cells are bounded by the steps. |
| `prove_to_segjoin_narrow`, `once_tied_narrow` | `SegJoinNarrow.lean`, `OnceNarrow.lean` | For hints that read few cells (`eventsFit`: at most `2^30 - 8` for each instruction), the code of `segments::run` stops only at a failed allocation: from the launch of the first dispatch to its join, and in one call of `execute_once`. Stops inside a setup of the pool stay. `prove_run_fit` has these stops; `prove_any_call`, `prove_any_call_closed` and `prove_run` keep the wide ones. |
| `executor_fits` | `ExecutorFits.lean` | The executor's parts in that run, with the premise of `prove_run_fit`: the first call of `segments::run` or of the interpreter, the first walk, the first dispatch to its join, and the whole call on one path (`ExecutorFits`). The four are separate statements. A stop inside `segments::run` is a failed allocation |
| `finishFrame`, `finish_at_join`, `finish_at_dispatch` | `ProverX64V3Clmul/Execute/SegRun/Top/FinishFrameOf.lean` | From the join of a pass's segments (2131), the run comes to `finish` (3625) with all that it asks, or to a refused allocation. At each dispatch of the run the premises on the state hold. |
| `pool_at_run` | `PoolAtRun.lean` | The thread pool in the run: from the build's start (118), the six fills of the tables with their returns, and the pool ready at 2656. At a first call with two threads or more it says only that some pool is ready there. |
| `pool_at_run_refused`, `prove_links_refused` | `RowsRefused.lean` | `pool_at_run` and `prove_links` with no contract of `start` as a premise. In its place are the contracts of the C library's five functions for random bytes (`HrkLibc`), which allow a refusal, and two facts on the file: it has the statement's read-only tables (`TablesIn`), and its read-only bytes are in memory (`ReadOnlyLoaded`). There is one more end: a refusal. In `StartRefusedOn` a path from the entry has, in this order, `start`'s entry, the entry of `hashmap_random_keys`, a request, its return with the failure, and the stop. The two cases (`EntropyArm`): `fatal`, a `getrandom` of this call failed with an error for which std has no fallback; `device`, `/dev/urandom` failed in this call, after a `getrandom` of this call fell back or because the flag `GETRANDOM_AVAILABLE` was clear. Neither case shows that both requests failed. |
| `pool_at_run_at`, `prove_links_at`, `prove_run_at` | `RowsAt.lean`, `RunAt.lean` | `pool_at_run`, `prove_links` and `prove_run` on each modeled execution under these premises, given before all else (`Trace`: a state of one thread for each number of steps; it steps while the model can step; that an execution exists is not said), with the same premises as `pool_at_run_refused`. The execution has a place `k` at which its state is an end of the landed theorem, or at which `StartRefusedAt` holds: at `a` it is at `start`'s entry, at `h` at the entry of `hashmap_random_keys`, at `i` at a request, at `j` at the return of that request with the failure, and at `k` at the stop, with `a ≤ h ≤ i < j < k`. All five are places of this one execution. The other ends speak of the state at `k` and of a possible run to it: the entry of `prove_execution`, the calls behind the stops of a setup and of `segments::run`, and the lists of `prove_links` and `prove_run`. Which end an execution has is not said |
| `entropy_call`, `randomState_failed` | `ProverAsm/Runtime/X64/Hrk/EntropyCall.lean`, `ProverX64V3Clmul/Shim/StartK/RandomStateCall.lean` | A call of `hashmap_random_keys`, or of `RandomState::new`, returns, or is at a stop to which a run from this call's entry can come through a failed request for random bytes (`getrandom`, `open64` or `read`). A given execution at the stop may have come another way; `pool_at_run_at` speaks of one |
| `prove_any_call_closed_on_block` | `formal/Proofs/prover_end/ProverEnd/AnyCallOnBlock.lean` | `prove_any_call_closed` in a process that loaded a checked file: the places of the thread-locals come from the checks on the file (`proverFirstOk`) and the place of the thread's block, and are not a premise. What the process must still meet is `ProcessHeld`. It takes `RandomStateSpec`. |
| `prove_any_call_allocOnly` | `formal/Proofs/prover_end/ProverEnd/AnyCallNarrow.lean` | `prove_any_call_closed_refused` with fewer stops, for hints that look at few cells (`eventsFit x.adv = true`): a stop is at the entry of a failed allocation or inside a call of a setup, also for an input on which the statement's executor fails. |
| `prove_any_call_refused`, `prove_any_call_closed_refused` | `formal/Proofs/prover_end/ProverEnd/AnyCallRefused.lean` | `prove_any_call` and `prove_any_call_closed` where the system may refuse random bytes: `HrkLibc` and the bytes of `.LCPI1124_0` at the entry (`PathMaskAt`) in the place of `RandomStateSpec`, and one more end, `StartRefusedOn`: a stop to which a possible run comes through a refused request. A given execution at that stop may have come another way |
| `prove_run_of_execute_refused`, `prove_published_of_execute_refused` | `formal/Proofs/prover_end/ProverEnd/Refused.lean` | The same for `prove_run` and `prove_published`, with the same end on a possible run. `prove_run_refused` (`RunRefused.lean`) is the first one with the replay's facts as premises. `CallRefused.lean` and `ExecutorFitsRefused.lean` have the parts one by one. |
| `prove_any_call_refused_on_loaded`, `prove_any_call_closed_refused_on_loaded`, `prove_run_refused_on_loaded`, `prove_published_refused_on_loaded` | `AnyCallRefusedOnLoaded.lean`, `RefusedOnLoaded.lean` in `formal/Proofs/prover_end/ProverEnd/` | The same for a loaded file that passes the checks `proverFileOk` and `pathMaskFileOk`, which gives the constant's bytes. No layout is shown to pass them. The end `StartRefusedOn` is on a possible run here too. `_first`: for the first call of a process |
| `prove_published_of_execute_limit_refused`, `published_of_cold_refused`, `cold_run_refused` | `RefusedLimit.lean`, `ColdRunRefused.lean` in `formal/Proofs/prover_end/ProverEnd/` | `prove_published_of_execute_refused` with a cause for the internal stops of the segments; and the same theorem from `ColdPremises`, `HrkLibc` and `PathMaskAt`, also at the first call on the model host. The last two stay premises there, so no instance of the theorem is shown |
| `prove_any_call_of_parts` | `formal/Proofs/prover_end/ProverEnd/AnyCallOfParts.lean` | `prove_any_call_closed_refused` with `RuntimeParts` (`ProverAsm/Contract/Prove/RuntimeParts.lean`) in the place of `RuntimeContracts`: no contract of `Once::call` or of the two setups is a premise. In their place are the C library's functions for threads and premises on pinned code without a proof: the contract of `perf_cores`; a worker's start, also where its pthread key is refused; that the code reaches a stop entry after a refused thread; and the same when std's thread ids are used up (`IdExhaustedStops`). Also: `RUST_MIN_STACK` is not set, a new thread's stack has room for std's default of 2 MiB, `TOPOLOGY` is not at address 0, and five bounds on the stacks. By reading, the code after a refused thread also needs that std's lock of `stderr` is free, as the code prints before it aborts. No clause names the lock; the runtime's invariant (`rt.Inv`) can say it, if the runtime owns the lock's bytes. `DrainSpec` stays a premise. `parts_hold` (`ProverAsm/Witness/ColdParts.lean`) shows the placed code and `RuntimeParts` together on one model host, where no cold start succeeds |
| `prove_witness_kept`, `prove_caller_kept` | `ProveWitness.lean`, `CallerAt.lean` | At 2656 and at 2658 the memory holds the witness that the model builds, and the caller's own heap blocks are as at the entry but for the output |
| `AtCommit.lateState`, `CommitReady.commitPre` | `Handover.lean` | What the state at 2658 gives to the commitment. `CommitReady.commitPre` gives its precondition, `CommitPre`, but takes `CommitLink`, which is false for our linked test file (see below). `AtCommit.lateState` does not take it. |
| `CommitReady.commitPreRo`, `commitPre_iff`, `commitLinkRo_of_ok` | `HandoverRo.lean`, `LateStartRo.lean`, `ProverAsm/Runtime/X64/LinkedCommit.lean` | The state at 2658 gives `CommitPreRo`, the commitment's precondition where two read-only tables may share bytes. It takes `CommitLinkRo` in the place of `CommitLink`, which follows from a check on the addresses of a layout. No layout of a full file is shown to pass this check. The commitment's contract still starts from `CommitPre`, so no run of the commitment follows. |
| `prove_reads_unwritten`, `prove_late_error`, `prove_after_error` | `UnwrittenProve.lean`, `LateProve.lean`, `AfterError.lean` | The returns with an error one by one: status 17, status 18, and the errors found before `cpu::prove`; each with the caller's next call |
| `prove_to_ood`, `prove_to_ood_first` | `ProverAsm/Contract/Prove/ProveToOod.lean` | The run goes on through the commitment to the end of `ood_sample` (3748). These two assume more: `execute_once`'s contract, what the executor's model gives, and `CommitLink`. |
| `pool_at_run_calls`, `prove_links_calls`, `prove_run_calls`, `pool_at_run_fair`, `prove_links_fair`, `prove_run_fair` | `ProverX64V3Clmul/Execute/ExecOnce/RowsEnds.lean` | The rows with `_at`, with the contracts of the single calls that ask for random bytes (`HrkCalls`) and no `Retries`. One more end, `StartEndlessAt`: after each place the execution makes one more request whose result asks for the same call again. `_fair`: for an execution that is given not to do so |
| `pool_at_run_on`, `prove_links_on`, `prove_run_on` | `ProverX64V3Clmul/Execute/ExecOnce/RowsOn.lean` | The same where a request may also have no return (`HrkCallsOn`). One more end, `StartBlockedAt`: the execution makes a request, after its entry of `start`, and no later place is a return of it |
| `prove_each_execution_on_loaded`, `prove_each_execution_on_loaded_first`, `prove_each_execution_of_call`, `prove_each_execution` | `formal/Proofs/prover_end/ProverEnd/EachExecution.lean` | **Where each execution of a call of Prove comes to.** A process loaded a file that passes the checks `proverFileOk` and `pathMaskFileOk`, and calls Prove with any valid input and a rate below `2 ^ 32`. One modeled execution is given first. It has a place where Prove has returned with an error that the statement allows; or where it is at the commitment's entry (2658) with all that the commitment gets, and its own states up to there have all steps of the run in their order, on an input for which the statement's executor halts; or a listed stop (a failed allocation, a stop inside a setup or in `layout_of`, or an entry where `segments::run` can stop); or a refused request for random bytes, made after its entry of `start` (`StartRefusedAt`); or it asks again for ever (`StartEndlessAt`; it can hold for an execution that has returned from this call and calls again on the same stack); or a request for random bytes has no return (`StartBlockedAt`). Not said: that a call returns a proof, as nothing is said after 2658; that only one case holds; that an execution exists; that the checks pass for a linked file. A stop inside a setup, in `layout_of` or inside `segments::run` names its call by a possible run: a given execution there may have come another way |
| `each_execution_from_program` | `formal/Proofs/prover_end/ProverEnd/EachFromProgram.lean` | The same for a Rust caller that has the program in memory (`ProgramCall`) and calls `cpu::prove`, for any valid input and any rate. The execution has, in this order, `prove_execution`'s entry, 118, 1856, 2656 and a state at 2658 that is ready for the commitment, with no listed stop among its states; or `cpu::prove` has returned the error of the input or of the rate; or there is a listed stop (the same kinds). `Spelled x`, on the input, is a premise. The six fills are not named, and nothing is said of a later call. Where the executor halts, a stop inside `segments::run` that is no failed allocation comes only where an instruction's hints look at more than `2 ^ 30 - 8` cells. `start` and the random bytes are in no premise and in no end. The setups of `TOPOLOGY` and `POOL` are: `cpu::prove` calls them. The named states are states of the execution in their order; that an earlier state is at the same address is not excluded. **This does not cover the aggregation's call**: `ProgramCall` asks that the program has no function ranges and no source lines (`shimRepr`), as `start` makes them, and the aggregation's compiled guest has both. It is shown only for Prove's own call. The placed code is the pinned one: that a Rust caller's binary has it is an assumption |
| `prove_published_trace` | `ProverX64V3Clmul/Execute/ExecOnce/PublishedTrace.lean` | `prove_published` on each execution, with any set of places where the system refused `start` its random bytes |
| `publication_own_each`, `publication_own_ends`, `publication_own_program` | `PublicationOwn.lean`, `PublicationProgram.lean`, `CallPublication.lean` | One given execution of a call, where the statement's executor halts, from Prove's entry or from a Rust caller's call of `cpu::prove`: directive 23 with the published run, 69 and 118 of `prove_execution` with the same run and one number of pages, or the range error at 112; or the first listed stop; from Prove's entry also a return with status 4 before the call of `cpu::prove`, or a request for random bytes with no good end (`HrkCallsOn`). It says how the execution goes from one of these places to the next outside the calls of `execute_with`, `memcpy` and `layout_of`. That they are first arrivals is not said: nothing is said of the addresses inside these three calls. The pages are the serial run's, or one more if its cells fill their last page. `publication_own_each` names the ends of `POOL`'s setup, from premises on the threads that no theorem gives for a process; a stop inside `TOPOLOGY`'s setup can be any stop entry |
| `prove_warm_at_on_loaded`, `prove_warm_at`, `prove_run_warm_at` | `WarmEachOnLoaded.lean` in `formal/Proofs/prover_end/ProverEnd/`; `WarmEach.lean` | **A later call, with `POOL` set up at its entry** (`¬ PoolUninit`), on each modeled execution, for an input on which the statement's executor halts with `eventsFit x.adv = true` and a rate of 1 to 4. The execution has a return before `cpu::prove`'s call, or a return with status 18, or the state at 2658 with all that the commitment gets, or a failed allocation; or a refused request for random bytes, or it asks again for ever, or a request has no return. No end is listed as a stop inside a setup; that the run calls neither setup is not said. `prove_run_warm_at`: with all steps of the run in their order. Not said: that a call that has returned a proof leaves the pool set up; anything on an input where the executor fails. A process with one thread never sets the pool up |
| `prove_warm_on_loaded`, `prove_warm`, `prove_run_warm`, `prove_run_cold` | `WarmOnLoaded.lean` in `formal/Proofs/prover_end/ProverEnd/`; `ProveWarm.lean` | The same for a possible run, where the premise on `start` excludes a refused request for random bytes; coverage of a real process is not established. `prove_run_cold`: for each call, a stop inside a setup only if the pool was not set up at the entry |
| `prove_from_program_of_execute` | `formal/Proofs/prover_end/ProverEnd/FromProgram.lean` | The run from `cpu::prove`'s entry, for any caller that has the program in memory (`ProgramCall`). Only Prove's own call is shown to be such a caller. |
| `prove_any_call_on_loaded`, `prove_run_on_loaded`, `prove_published_on_loaded` | `AnyCallOnLoaded.lean`, `RunOnLoaded.lean`, `PublishedOnLoaded.lean` in `formal/Proofs/prover_end/ProverEnd/` | The same three for a file that passes the check `proverFileOk` and that the loader has loaded (`BytesLoaded`). No layout is shown to pass it. |

No theorem proves these premises of a running program. The rows above take them:

- **the placed code and the linked file**: `ListPlaced`, `MorePlaced` and `Placed` (the functions are in memory), `BuildRunLink`, `LayoutSecs`, `ExecLink` and `ExecOnlyAt`. The rows on a loaded file have checks of a layout and a file in the place of most of them, and no layout is shown to pass these checks;
- **the contracts of the C library** (part of `RuntimeContracts`, with the stacks in `ProveLibrary`), which [`TCB-runtime.md`](TCB-runtime.md) explains, and `GetenvDbgProfSpec` (`DBG_PROF` is not set). Also `DfKept`: every single step of the whole program, the library's steps too, leaves the direction flag as it was. That is more than the calling convention asks: a library with one `std` and `cld` around a copy does not meet it;
- **four contracts of our own pinned code**, which `RuntimeContracts` has too, so that these rows assume them:
  - `TopologyInitSpec`, the setup `OnceLock<Topology>::initialize`: `host_topology` (`ProverAsm/Witness/CallCode.lean`) proves it on one model host, where a fresh setup always stops. No theorem gives it for a real host;
  - `PoolInitSpec`, the setup `OnceLock<&Pool>::initialize`: `runtimeContracts_of_library` (`ProverAsm/Runtime/X64/PoolInit/Library.lean`) proves it from the placed code, the C library, the creation of threads (`SpawnExternal`) and a premise on what the code does after a refusal. A model witness uses it (`ProverAsm/Runtime/LibcWitness/Threads/Cold.lean`); the general end theorems take `PoolInitSpec` as a premise. By reading, after a refused thread it also needs that std's lock of `stderr` is free, as the code prints before it aborts. No clause names the lock; the runtime's invariant (`rt.Inv`) can say it, if the runtime owns the lock's bytes;
  - `DrainSpec`, the dispatch to the pool's threads: assumed. It joins a theorem on the pool's abstract machine to the instructions;
  - `OnceCallSpec`, `Once::call`: proved for the run of one thread (`onceCall_spec`), but still a premise of the rows that take `RuntimeContracts`. `RuntimeParts.contracts` gives `RuntimeContracts` without this contract and without those of the two setups, from the parts that `prove_any_call_of_parts` names;
- **`RandomStateSpec`**, the contract of `RandomState::new`'s random keys, or `start`'s contract (`StartSpecAlloc`, `StartSpecK`), which follows from it and from premises of the groups above (`startSpec_of_library`). **By reading the source, these three ask more than the pinned code gives** (next section);
- for the rows whose names have `_refused`, the row of `prove_any_call_of_parts`, and the rows on `RowsAt.lean` and `RunAt.lean`, `HrkLibc` in the place of the contract above. It has `Retries`: only finitely many results of a request ask for the same request again. It asks more than that: a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it (`ProverAsm/Runtime/X64/Hrk/Contract.lean`);
- **the state at the call**: `LegalCall`, or for a first call `LoadedImage`, `ProcessStart` and `ProveInput`. After a return with an error the theorems give `LegalCall` for the next call, if the caller does its part (`CallerKeeps`, `CallerInput`);
- for the rows whose names have `_calls` or `_fair`, `HrkCalls` in the place of `HrkLibc`: each single call that asks for random bytes returns, also with a failure, and nothing is said of how often a result asks for the same call again. `read` and `open64` may block. For `prove_each_execution_on_loaded` and the rows whose names have `_on` from `RowsOn.lean`, `HrkCallsOn`: it says what holds where a request returns, and not that it returns. `each_execution_from_program` takes no premise on random bytes;
- **the input**: `ValidInput`. Most rows also take that the statement's executor halts: `Exec.execute` gives a result on the input. `prove_any_call`, `prove_any_call_on_loaded`, `prove_after_error`, `prove_reads_unwritten` and `prove_to_ood` do not (the last one takes `ProveModel`). The facts on its replay (`ReplayFacts`, `ReplayParts`) follow from it, and the theorems of `formal/Proofs/prover_end` do not take them (`prove_published_of_execute` in `ProverEnd/Published.lean`);
- for `prove_to_ood` also `ExecuteOnceShared`, `ProveModel` and `ProveLink`. The rows that end at 2658 do not take the first two: they prove `execute_once`'s contract at the one call that the run makes.

### What these theorems do not say

- **Which way an execution took to its end.** Each execution comes to a state that the theorem names, and for that state there is a path, or a run through the calls that a stop names. This is a run that the model of the machine can make from the entry to that state. If the model has two ways to one state, it is not said that the path is the one that the execution took. The facts about the end state itself do not depend on this.
- **The rows that take `RandomStateSpec`, `StartSpecAlloc` or `StartSpecK`: the premise excludes a refused request for random bytes; coverage of a real process is not established.** These contracts ask that the call returns, with no end for a failure of the random keys (`start`'s have only a failed allocation). The pinned code has such an end: if the system refuses the random bytes, it panics. The contracts also speak of every memory that their preconditions allow, and those do not fix the 16 bytes of the constant `.LCPI1124_0`. With other bytes there the code can panic too. Two such cases were reviewed in the source; no theorem has a complete state for either, so it is not proved that a contract is false. `randomStateSpecOr_entropy` (`ProverX64V3Clmul/Shim/StartK/RandomStateOr.lean`) has the panic as an end. The rows whose names have `_refused`, the row of `prove_any_call_of_parts`, and the rows on `RowsAt.lean` and `RunAt.lean`, have such an end and take none of the three. All other rows on the run from Prove's entry take one of them. `finishFrame`, `finish_at_join`, `finish_at_dispatch`, `once_tied_narrow`, the rows on `Handover.lean` and `CommitReadyOn.lean`, `entropy_call`, `randomState_failed` and `prove_from_program_of_execute` do not.
- **No theorem shows a return with a proof.** From Prove's entry nothing is proved after 2658, but for `prove_to_ood` and `prove_to_ood_first`, which reach 3748 under more premises. Nothing is proved after 3748: not the rest of `prove_execution`, not the proof's bytes, not the statuses 0, 3 and 19.
- **After 2658 these theorems say nothing of a linked file like ours.** `CommitLink` asks that the commitment's read-only tables are apart. In our linked test file the linker gave equal tables one address (`.LCPI635_0` and `.LCPI636_0`), so `CommitLink` is false there, and `CommitPre` with it (`commitLink_not`, `commitPre_not`). For such a file `CommitReady.commitPre`, `prove_to_ood` and `prove_to_ood_first` say nothing.
- **No theorem shows that a real process meets the premises.** The witnesses of this package are states and hosts that we made. `cold_premises` (`ProverAsm/Witness/ColdCall.lean`) shows on one model host that the premises of `prove_published_of_execute` hold together, but not `RandomStateSpec`. The theorems hold for a process only if its file, loader, libraries and caller meet the premises.
- **An end can be a stop.** A run can end at a failed allocation, inside a setup of the pool, or at a stop entry inside `segments::run`, and that one can be a capacity overflow (`SegStopIn`, `SegStopLanes`). For an input that faults, each failed allocation's entry is an end, by a capacity overflow too. `prove_run_fit` does not list the entry of an overflow for the end inside `segments::run`, for an input with `eventsFit x.adv = true`. For such an input, `prove_run_allocOnly` lists no stop outside the two setups but the entries of a failed allocation. But no theorem proves this premise for a guest program. No theorem excludes the other ends for an input, or bounds the memory that the run needs. So no theorem says that a call returns. `AllocAbort` says that an allocation failed, not why, and a refusal that a request for random bytes failed, not why. Where a theorem names a refused call, it does not say why the system refused it.
- **The two open ends of `prove_any_call`** are a main frame of `2^28` cells or more (`frame`), and for each fault an end inside `execute_once` with a bad pointer (`lost`). Nothing is proved after them. `prove_any_call_closed` has neither.
- **An input that is not valid** (`ValidInput`) is only in `prove_after_error`, which says what holds if the call returns before `cpu::prove`, and in `prove_rate`, for a rate that is not taken. That such an input is refused is not proved.

### Where to start

Read the run in its order. Each module begins with a text that says what it proves and what it leaves open:

1. `start`: `ProverX64V3Clmul/Shim/StartK/Spec.lean` (`start_spec_of_contracts`), and from Prove's entry through it to `cpu::prove`, `ProverAsm/Contract/Prove/HoldStarted.lean`.
2. The seed, which is the state at the interpreter's call: `SeedOwnProve.lean`.
3. `segments::run`, the interpreter: `SegCutsAtRun.lean` and `SegJoinAtRun.lean`.
4. `execute_once`, the call around it: `OnceTied.lean` (`once_tied`).
5. The publication, which hands the execution to `prove_execution`: `ProvePackets.lean` (`prove_to_published_entry`, `prove_published`).
6. The build of `prove_execution`: `ProverAsm/Contract/Prove/Handoff/Window118.lean` (`prove_execution_retained`).
7. The run as one path: `ProveRun.lean` (`prove_run`), and for any valid input `AnyCall.lean` (`prove_call`).

## The pinned prover's commitment

`formal/Bridge/rustc_prover` pins a build of this tree's prover for one CPU tier (`x86v3clmul`), and `formal/Bridge/ProverAsm/Statement/Prove.lean` states what its two entry points are to do. No theorem proves those statements. For the commitment, these theorems are about the pinned x86-64 instructions, at the directive numbers of the ingested `prove_execution`:

| Theorem | Module | Run |
| --- | --- | --- |
| `transform_once` | `ProverX64V3Clmul/Ntt/Transform/Whole.lean` | the encoding, `AdditiveNttF64::transform`, with its dispatches to the thread pool, and the sink that hashes each finished block of rows |
| `keepSink_placed` | `ProverAsm/Commit/X64/Keep/SinkCallees.lean` | that sink (`MerkleBuilder::absorb`), which the pool's threads run at the same time |
| `commit_ood_code` | `ProverAsm/Commit/X64/Ood/Entry/CommitCode.lean` | `commit_keeping` and `ood_sample`, from 3267 to 3748 |
| `commit_chain` | `ProverAsm/Commit/X64/Ood/Entry/Chain.lean` | the same with the code before it, from 2656 |

A run goes to its end with the trusted postcondition, or to a stop entry (a panic, an abort or a failed allocation). The premises are:

- the code of the commitment and of `prove_execution` is placed (`CodePlaced commitCode`, `Placed`);
- the runtime's contracts (`RuntimeContracts`), which [`TCB-runtime.md`](TCB-runtime.md) explains, and `BcmpSpecDf`: `bcmp` leaves the direction flag clear, which `RuntimeContracts` does not say;
- for `commit_chain`, the contract of the trace's drop glue (`DropTraceSpec`);
- the state at the start: `CommitPre`, the loaded image (`ImageSource`), and what the run reads later. The theorems of the table above take this state as a premise, with the thread pool set up. `CommitPre` is false for a linked file with two of these tables at one address, as in our test file ("What these theorems do not say", above). `prove_to_ood` does not take the state, but takes `CommitLink`, which is false there too.

`Once::call`'s contract, for the run of one thread, is proved from its pinned code (`OnceWalk.onceCall_spec`). On the pool's threads, `Once::call` is a step of the abstract machine, which is trusted.

`scripts/place-gen.py` writes `ProverAsm/Witness/Place/`, one host with every ingested function of the pinned prover. `prove_commit` (`Entry.lean` there) shows that the placed code, the contracts of the C library and one state at 3267, with two threads, hold together on it, and so do the premises of `transform` on its state. It does not show the contracts of `drain` and of the two initializers on this host. `prove_stand` (`Stand.lean` there) shows all of `RuntimeContracts`, the placed code of the commitment and the same start together, on the host with three stand-ins: a `drain` that runs all tasks on the caller's thread, and initializers that only stop. It proves nothing of the pinned `drain`, which needs real threads. No witness joins the premises of `commit_chain` at 2656. The host is synthetic: it is no linked file. Write the pinned assembly (`formal/Bridge/rustc_prover/pin.sh`) and then the host before a build:

```sh
formal/Bridge/rustc_prover/pin.sh
python3 -I formal/Proofs/lean_prover_asm/scripts/image-gen.py  # writes the image's lists, which git ignores
formal/Proofs/lean_prover_asm/scripts/place-gen.py          # writes ProverAsm/Witness/Place/, which git ignores
formal/Proofs/lean_prover_asm/scripts/place-gen.py --check  # fails when a module there is stale
```

## What the transcript's theorems do not cover

- **The prover as it runs**: no prover and no binding links or calls these entry points. The theorems are about the pinned assembly's instructions at a layout, and the prover's build compiles other instructions from the same source. The one program that links them is the test driver of `run/empirical-check.sh`.
- **A transcript**: each theorem is about one call. No theorem composes calls, and none says that a prover's transcript is the one the verifier replays.
- **The scalar type**: the code is compiled at three `u64` limbs. A crate test, not a proof, relates that state to the one over `verifier::E`, and no `Scalar` implementation is proved.
- **The rest of `fiat_shamir_prover`**: `grind`'s search for a nonce, `ProverState` and the proof's bytes, `merkle.rs`, `from_label`, `sample_vec`.
- **Vectorized or `std` builds, threads**: only the pinned configuration above is proved, and one call at a time.
- **Other compiler versions or flags**.
- **`transcript_keccak_f`**: exported, with no statement.
- **The trap paths**: a call of `transcript_observe` or `transcript_absorb_nonce` with a grind's challenge waiting, and any call on bytes that are no state.

[`TCB.md`](TCB.md) gives each of these with its reason.
