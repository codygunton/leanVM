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
scripts/decoder-gen.py                   # writes ProverAsm/Runtime/X64/Decoder/Gen/, which the build reads
scripts/claim-stack-gen.py               # writes ProverAsm/Runtime/X64/Spawn/{ClaimStackData,ClaimStackOk,WorkerChain}.lean, which the build reads
scripts/rows-gen.py                      # writes ProverX64V3Clmul/Runtime/RealRun/Rows.lean, the list of the real-run rows, which the build reads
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
| `prove_any_call_closed` | `formal/Proofs/prover_end/ProverEnd/AnyCall.lean` | The same call with neither open end (`CallEndClosed`): for a fault too each path ends in a return or at a named stop. A main frame of `2^28` cells or more is among the faults. A stop inside `segments::run` of a run that fails is then `SegStopLanes`, a stop of a contract that says more of an error, so neither theorem gives the other. |
| `prove_any_call_closed_allocOnly` | `formal/Proofs/prover_end/ProverEnd/CallAllocOnly.lean` | `prove_any_call_closed` with fewer stops, for hints that look at few cells (`eventsFit x.adv = true`): a stop is at the entry of a failed allocation (`AllocAbort`) or inside a call of the setup of `TOPOLOGY` or `POOL`, at a named end (`TopologyInitEnd`, any stop entry among them; `PoolInitEnd`), also for an input on which the statement's executor fails. `AllocAbort` speaks of addresses of labels: that no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise. `RandomStateSpec` is a premise that excludes a refused request for random bytes; coverage of a real process is not established. |
| `prove_run` | `ProveRun.lean` | For an input on which the statement's executor halts, one path from the entry and one of four ends (`RunOut`): refused before `cpu::prove`, status 18, 2658 with all steps in order, or the first listed stop. After a return the caller's next call is legal, if the caller does its part. `prove_run_setups` also names the ends of the pool's two setups. |
| `p05_fixed_library`, `seed_at_prove_library`, `events_at_prove_library`, `prove_links_library`, `publication_ends_library`, `prove_witness_library` | `LibraryEnds.lean` | P.05 to P.08 and the build's cuts with `LibraryContracts` in the place of `RuntimeContracts`: the setups of `TOPOLOGY` and `POOL` are proved from the contracts of the C library and the kernel. `drain` and the start of a new thread stay premises. The conclusions are those of the older forms. `POOL`'s setup returns, or it is at one of seven named ends (`PoolInitEnd`). What follows such an end is not proved. |
| `prove_run_fit`, `prove_run_limit` | `ProveRunLimit.lean` | `prove_run`, with more said of a stop in `segments::run`. With the premise `eventsFit x.adv = true` (no instruction's hints look at more than `2^30 - 8` cells) it is a failed allocation: no capacity overflow and no `resume_unwind`. `prove_run_limit` has no such premise: the stop is a failed allocation, or `eventsFit x.adv` is false. `prove_run_fit` does not replace `prove_run`: it does not exclude an earlier state at an overflow's entry. |
| `prove_run_allocOnly`, `prove_run_allocOnly_setups` | `ProveRunLimit.lean` | With the premise of `prove_run_fit`: each state that `RunStop` lists on the path up to 2658 is at the entry of a failed allocation (`AllocAbort`), or it is inside a call of the setup of `TOPOLOGY` or `POOL`. The list has no label of an overflow or a panic outside these setups. `AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise. `start`'s contract is a premise that excludes a refused request for random bytes; coverage of a real process is not established. `_setups` names the ends of the two setups. This list is narrower than the one of `prove_run`. An earlier state of the path at another stop entry is not excluded, so neither theorem replaces `prove_run`. |
| `prove_run_known`, `prove_run_room` | `ProveRunKnown.lean`, `ProveRunRoom.lean` | `prove_run`, with the cause of a stop inside the setup of `POOL`: a failed allocation; a refused thread or an assertion of std on a thread's attributes, where a possible run from the entry to the stop makes a call that returns an error (it is not said that this run made it); std's thread ids used up, with its counter at `2^64 - 1`; an end of a new thread's own start, which is a parameter; or no memory for a destructor's record. They take the premises of `poolInitIn_known`, among them `FewThreads` (fewer than 384307168202282326 threads on each possible run from the entry) and the contract of a new thread's start. `prove_run_room` also takes `IdsLeft`, on each possible run too, and has no end for used up ids; `prove_run_room_alloc` is this within the limit on the hints, where a stop in `layout_of` is at the entry of a failed allocation. No theorem gives these premises for a process. Both take `start`'s contract, which has no end for a refused request for random bytes. |
| `poolInit_along`, `poolInit_along_room` | `PoolTrace.lean` | For each modeled execution under these premises, and each place in it where the setup of `POOL` is entered with its precondition: the execution comes to a place where the setup has returned, or to one of the ends above. For a refusal the execution itself has, in this order and from the setup's entry on, the library's call, its return with an error, and the place where std reports it. The places begin at the setup's own call: nothing here ties that call to Prove's entry. |
| `RunOut.joins` | `RunJoins.lean` | Where `prove_run` comes to the end of the build, each dispatch of the model's run has its launch and then its join on the path, and at the join output `i` holds the model's segment `i`, where all segments of the dispatch run in the model. For another end it says only that a state of the path is at Prove's return address or at a listed stop. |
| `prove_run_each`, `prove_run_own`, `prove_run_along`, `prove_layout_on` | `ProveRunEach.lean`, `ProveRunOwn.lean`, `ProveRunAlong.lean`, `LayoutOnRun.lean` | One given modeled execution from Prove's entry (`Trace`), under the premises of `prove_run` (for `prove_run_along`: of `prove_run_known`): it has a place up to which `RunOut` holds of its own states. In these three a stop inside `layout_of` names a call that a possible run makes, and in `prove_run_each` a stop inside a setup too: that this execution makes it is not said. In `prove_run_own` and `prove_run_along` an end inside a setup is the entry of a call of the setup that this execution makes, and from there it comes to its end; in `prove_run_along` a refusal of the C library in `POOL`'s setup has the call, its return with an error and the stop at later places of this execution, in this order. `prove_layout_on` says this of a failed allocation in `layout_of`. **One case is open** (`other` in `OwnEnd`): the execution is at such an end, which a possible run reaches inside the call, before it returns; but the call that is known has returned in the execution; how it came there is not said. |
| `publication_own_each`, `publication_own_ends`, `publication_own_later`, `publication_own_program` | `PublicationOwn.lean`, `PublicationProgram.lean`, `CallPublication.lean` | One given execution of a call, where the statement's executor halts, from Prove's entry or from a Rust caller's call of `cpu::prove`: directive 23 with the published run, 69 and 118 of `prove_execution` with the same run and one number of pages, or the range error at 112; or the first listed stop, with no published run up to it; from Prove's entry also a return with status 4 before the call of `cpu::prove`. It says how the execution goes from one of these places to the next outside the calls of `execute_with`, `memcpy` and `layout_of`. That they are first arrivals is not said: nothing is said of the addresses inside these three calls. The pages are the serial run's, or one more if its cells fill their last page. `publication_own_each` names the ends of `POOL`'s setup, from premises on the threads that no theorem gives for a process; an end inside `TOPOLOGY`'s setup can be any of its contract (`TopologyInitEnd`). From Prove's entry the contract of `start` is a premise, and it excludes a refused request for random bytes: coverage of a real process is not established. `publication_own_program` has no premise on `start`. `TOPOLOGY`'s setup asks for random bytes too, if the thread's keys are not drawn; a request there that never returns is excluded by the contract of this setup (`TopologyInitSpec`) |
| `prove_warm_on_loaded`, `prove_warm`, `prove_run_warm`, `prove_run_cold` | `WarmOnLoaded.lean` in `formal/Proofs/prover_end/ProverEnd/`; `ProveWarm.lean` | **A later call, with `POOL` set up at its entry** (`¬ PoolUninit`), for an input on which the statement's executor halts with `eventsFit x.adv = true` and a rate of 1 to 4. Each run comes to a return before `cpu::prove`'s call, a return with status 18, the state at 2658 with all that the commitment gets, or a failed allocation (`AllocAbort`, by addresses of labels). No end is listed as a stop inside a setup; that the run calls neither setup is not said. A process with one thread never sets `POOL` up. The premise on `start` excludes a refused request for random bytes; coverage of a real process is not established. `prove_run_cold`: for each call, a stop inside a setup only if the pool was not set up at the entry |
| `prove_packets_each`, `prove_packets_on_loaded` | `ProvePacketsEach.lean`, `formal/Proofs/prover_end/ProverEnd/PacketsOnLoaded.lean` | One given modeled execution from Prove's entry, under the premises of `prove_run` (or of `prove_run_on_loaded`), has at places in this order: `prove_execution`'s entry, 118, 1856 with the stack's buffer and the state's window in it, 2009 with the state's words, and 2656 and 2658 with the packet, for one state of the pool (with one thread there is none) and one witness. At 2658 it also has what the commitment gets, for a pool and a witness that are not said to be the same. Or Prove returned before `cpu::prove`'s call (the status is then 4) or with status 18; or it is at a state that `RunStop` lists, at the least place with such a state: that it came to no other stop before is not said. In a setup the listed state is the entry of a call that this execution makes and never returns from, or a state that another way through a call reaches which in this execution returned. `eventsFit` is a premise for the short list only (`md = .alloc`). The contract of `start` has no end for a refused request for random bytes; coverage of a real process is not established. |
| `prove_build_each`, `prove_build_on_loaded` | `ProveBuildEach.lean`, `formal/Proofs/prover_end/ProverEnd/BuildOnLoaded.lean` | `prove_packets_each` with an order of the stops and with one pool. One given modeled execution from Prove's entry comes to the build's start (118); from there, each at a place that is not before the last one: the window (1856) or a stop of the build, then the state's words (2009) or a stop, then 2656 or a stop, then 2658 or a failed allocation. At each stop or later it is at a stop entry of the build's own run (`StopEntry`). At 2656 and at 2658 the packet, the regions that the drop needs and what the commitment gets are for one state of the pool (with one thread there is none) and one witness. Or it is at no state at 118 with the facts of `BuildStart`, and Prove returned (status 18; or before `cpu::prove`'s call, with status 4 where the callees have no run) or it is at a state that `RunStop` lists. A failed allocation is a label and a register: it can be at any place after 118, also after 2658, and is then such a stop. That a stop is the first one is not said. The premises are those of `prove_run` (or of `prove_run_on_loaded`): the contract of `start` has no end for a refused request for random bytes, and coverage of a real process is not established. |
| `RunOut.readyOn`, `CallEndClosed.readyOn` | `CommitReadyOn.lean`, `CallReadyOn.lean` | Where `prove_run` or `prove_any_call_closed` comes to 2658: `prove_execution`'s entry, 118, 1856 and 2656 are before it on the path, in this order, with the facts that the commitment gets. |
| `prove_published`, `prove_published_first` | `ProvePackets.lean`, `ProveFirst.lean` | The part of that run up to `prove_execution`'s entry has the execution that `execute_once` published, which is the serial one (`PublishedEnd`). `_first`: for the first call of a process, from the loaded image and the process's start |
| `prove_passes`, `prove_links` | `ProvePasses.lean`, `LinksAtRun.lean` | The path has each pass of `segments::run` in order. At each pass the lists of linked cells are bounded by the steps. |
| `prove_to_segjoin_narrow`, `once_tied_narrow` | `SegJoinNarrow.lean`, `OnceNarrow.lean` | For hints that read few cells (`eventsFit`: at most `2^30 - 8` for each instruction), the code of `segments::run` stops only at a failed allocation: from the launch of the first dispatch to its join, and in one call of `execute_once`. Stops inside a setup of the pool stay. `prove_run_fit` has these stops; `prove_any_call`, `prove_any_call_closed` and `prove_run` keep the wide ones. |
| `finishFrame`, `finish_at_join`, `finish_at_dispatch` | `ProverX64V3Clmul/Execute/SegRun/Top/FinishFrameOf.lean` | From the join of a pass's segments (2131), the run comes to `finish` (3625) with all that it asks, or to a refused allocation. At each dispatch of the run the premises on the state hold. |
| `pool_at_run` | `PoolAtRun.lean` | The thread pool in the run: from the build's start (118), the six fills of the tables with their returns, and the pool ready at 2656. At a first call with two threads or more it says only that some pool is ready there. |
| `prove_witness_kept`, `prove_caller_kept` | `ProveWitness.lean`, `CallerAt.lean` | At 2656 and at 2658 the memory holds the witness that the model builds, and the caller's own heap blocks are as at the entry but for the output |
| `AtCommit.lateState`, `CommitReady.commitPre` | `Handover.lean` | What the state at 2658 gives to the commitment. `CommitReady.commitPre` gives its precondition, `CommitPre`. Two read-only objects of the file may share bytes, as where the linker gave equal tables one address |
| `prove_reads_unwritten`, `prove_late_error`, `prove_after_error` | `UnwrittenProve.lean`, `LateProve.lean`, `AfterError.lean` | The returns with an error one by one: status 17, status 18, and the errors found before `cpu::prove`; each with the caller's next call |
| `prove_to_ood`, `prove_to_ood_first` | `ProverAsm/Contract/Prove/ProveToOod.lean` | The run goes on through the commitment to the end of `ood_sample` (3748). These two assume more: `execute_once`'s contract, and what the executor's model gives. |
| `caller_ends_together`, `programCall_witness` | `formal/Proofs/prover_end/ProverEnd/CallerEndsTogether.lean`, `ProverAsm/Witness/CallerCall.lean` | The premises of the ends for a Rust caller do not exclude each other: one host, one call and one execution meet all of them, with no premise. A model library, a pool that is set up, and a program of one instruction with no hint. It says nothing of a real process, and not which end the execution comes to |
| `executor_at_caller`, `executor_at_caller_warm`, `executor_at_caller_set`, `executor_at_program_on` | `formal/Proofs/prover_end/ProverEnd/ExecutorFromCaller.lean` | The executor in one given execution of such a call (`ExecutorPlaced`): the first arrival at `execute_once`, where the lanes' `Vec` is new, each pass of the model's run, and the whole call on one list of its own states. With `POOL` set up a failed allocation is the only stop. The premises on the caller are those of `each_execution_from_caller`, and that the blocks of the witness's vectors are live |
| `publication_own_caller`, `publication_own_caller_warm`, `publication_own_program_on`, `publication_own_program_warm_on` | `formal/Proofs/prover_end/ProverEnd/PublicationFromCaller.lean` | One given execution of such a call: the published run at 23, 69 and 118 and the way to it, or the first listed stop. With `POOL` set up the listed stops are failed allocations only. First arrival is not proved. The premises on the caller are those of `each_execution_from_caller` |
| `warm_execution_from_caller`, `warm_execution_from_program_on`, `set_execution_from_caller`, `set_execution_from_program_on` | `formal/Proofs/prover_end/ProverEnd/WarmFromProgram.lean` | The same for an input on which the executor halts, with a rate of 1 to 4. `warm`: `POOL` is set up and the hints are within the limit: no end is listed as a stop inside a setup, and each listed stop is a failed allocation. `set`: `TOPOLOGY` is set (`TopologySet`): no stop inside its setup is listed; one inside `POOL`'s is. That a caller has set them up is a premise |
| `each_execution_from_caller`, `each_execution_from_program_on`, `each_execution_from_program` | `formal/Proofs/prover_end/ProverEnd/EachFromProgram.lean` | One given execution of a Rust caller's call of `cpu::prove` with the program in memory, any valid input and any rate: ready for the commitment at 2658, or a return with an error, or a listed stop. The first names the layout with function ranges and source lines (`callerShape`), the last the C entry's (`shimShape`). That a Rust caller has `ProgramCall` is a premise, and no theorem gives it. The setup of `TOPOLOGY` can ask for random bytes; its contract is a premise that excludes a request with no return, so coverage of a real process is not established. `ListPlaced` is true of the linked test file of P.02 and false of the released library, which is another build (another allocator, compiler and link step): the theorems say nothing of the release. |
| `prove_from_caller_of_execute` | `formal/Proofs/prover_end/ProverEnd/FromCaller.lean` | A possible run from `cpu::prove`'s entry, for a caller that has in memory a program with function ranges and source lines (`callerShape`), on an input for which the statement's executor halts. That a caller's memory has this layout, and the rest of `ProgramCall`, are premises: no theorem gives them for a Rust caller. `ListPlaced` is true of the linked test file of P.02 and false of the released library, which is another build (another allocator, compiler and link step): the theorem says nothing of the release |
| `prove_from_program_of_execute` | `formal/Proofs/prover_end/ProverEnd/FromProgram.lean` | The same for a program with neither (`shimShape`), as the C entry makes it. Only Prove's own call is shown to be such a caller. |
| `prove_any_call_on_loaded`, `prove_run_on_loaded`, `prove_published_on_loaded` | `AnyCallOnLoaded.lean`, `RunOnLoaded.lean`, `PublishedOnLoaded.lean` in `formal/Proofs/prover_end/ProverEnd/` | The same three for a file that passes the check `proverFileOk` and that the loader has loaded (`BytesLoaded`). No layout is shown to pass it. |
| `prove_any_call_closed_refused_on_linked` | `formal/Proofs/prover_end/ProverEnd/AnyCallOnLinked.lean` | One call with any valid input on the host of a linked file with the C library, from the certificate of the file (`LinkedFileFacts`) in the place of `proverFileOk`. The linked test file has this certificate. The premises on the process, the call, the library, the random bytes and the stacks stay; the module lists them. At 67 places the host has the pinned instructions and the file the linker's |
| `prove_any_call_closed_on_block` | `formal/Proofs/prover_end/ProverEnd/AnyCallOnBlock.lean` | `prove_any_call_closed` in a process that loaded a checked file: the places of the thread-locals come from the checks on the file (`proverFirstOk`) and the place of the thread's block, and are not a premise. `ProcessHeld` is in the place of `ProcessAt`; the other premises on the process and the library stay. It takes `RandomStateSpec`. |

No theorem proves these premises of a running program. The rows above take them:

- **the placed code and the linked file**: `ListPlaced`, `MorePlaced` and `Placed` (the functions are in memory), `BuildRunLink`, `LayoutSecs`, `ExecLink` and `ExecOnlyAt`. The rows on a loaded file have checks of a layout and a file in the place of most of them, and no layout is shown to pass these checks. For the linked test file of P.02 its certificate gives them (`lists_placed`, `lists_placed_lib` in `ProverAsm.P02Cert.Lists`);
- **the contracts of the C library** (part of `RuntimeContracts`, with the stacks in `ProveLibraryDf`), which [`TCB-runtime.md`](TCB-runtime.md) explains, and `GetenvDbgProfSpec` (`DBG_PROF` is not set). Also `LibDf`: `bcmp` and the two setups return with the direction flag clear, as the calling convention asks; their contracts do not say it. Between the call and the return the flag may be set, so a library with `std` and `cld` around a copy, such as glibc's `memcpy`, is not excluded. Nothing here shows `LibDf` for a real library. That no step of the whole process changes the flag (`DfKept`) is a premise of the consistency examples' model hosts only, and of fixed texts that are kept as a record;
- **four contracts of our own pinned code**, which `RuntimeContracts` has too, so that these rows assume them (those of `LibraryEnds.lean` do not assume the two setups):
  - `TopologyInitSpec`, the setup `OnceLock<Topology>::initialize`: `host_topology` (`ProverAsm/Witness/CallCode.lean`) proves it on one model host, where a fresh setup always stops. `topology_init_all` (`ProverAsm/Runtime/X64/Topology/All.lean`) proves it from the placed code and hypotheses on the C library and the kernel (`SetupLibc`), which say of a request to the system only what holds if it returns; no theorem shows these for a real library. The end theorems of `ExecOnce/LibraryEnds.lean` take those hypotheses in its place (`LibraryContracts`); the older ones take `TopologyInitSpec` as a premise;
  - `PoolInitSpec`, the setup `OnceLock<&Pool>::initialize`: `runtimeContracts_of_library` (`ProverAsm/Runtime/X64/PoolInit/Library.lean`) proves it from the placed code, the C library, and the creation of threads (`SpawnExternal`). If the library refuses a thread, the setup ends at a named end (`PoolInitEnd`), and nothing is asked of the code after it. `ProverAsm/Witness/PoolEndExamples.lean` has two examples: an ordinary return with the pool ready is no such end, and a library that refuses each thread, where the setup does not return (it ends at `thread`, or at an end of another cause that the contracts leave open). A model witness uses it (`ProverAsm/Runtime/LibcWitness/Threads/Cold.lean`). The end theorems of `ExecOnce/LibraryEnds.lean` take `LibraryContracts` in its place; the older ones take `PoolInitSpec` as a premise;
  - `DrainSpec`, the dispatch to the pool's threads: assumed. It joins a theorem on the pool's abstract machine to the instructions;
  - `OnceCallSpec`, `Once::call`: proved for the run of one thread (`onceCall_spec`), but still a premise here;
- **`RandomStateMasked`**, the contract of `RandomState::new`'s random keys for memory with the 16 bytes of the path's constant (`.LCPI1124_0`), or `start`'s contract at Prove's one call (`StartEnds`), which follows from it and from premises of the groups above (`startEnds_of_keys`). `pool_at_run` alone still takes `start`'s contract at every call (`StartSpecAlloc`, from `RandomStateSpec`), which is false for the pinned code (`RandomStateFalse.not_randomStateSpec`); `pool_at_run_masked` is its repaired form (next section);
- **the state at the call**: `LegalCall`, or for a first call `LoadedImage`, `ProcessStart` and `ProveInput`. After a return with an error the theorems give `LegalCall` for the next call, if the caller does its part (`CallerKeeps`, `CallerInput`);
- **the input**: `ValidInput`. Most rows also take that the statement's executor halts: `Exec.execute` gives a result on the input. `prove_any_call`, `prove_any_call_closed`, `prove_any_call_closed_allocOnly`, `prove_any_call_on_loaded`, `prove_after_error`, `prove_reads_unwritten` and `prove_to_ood` do not (the last one takes `ProveModel`). The facts on its replay (`ReplayFacts`, `ReplayParts`) follow from it, and the theorems of `formal/Proofs/prover_end` do not take them (`prove_published_of_execute` in `ProverEnd/Published.lean`);
- for `prove_to_ood` also `ExecuteOnceShared`, `ProveModel` and `ProveLink`. The rows that end at 2658 do not take the first two: they prove `execute_once`'s contract at the one call that the run makes.

### What these theorems do not say

- **The rows that take `RandomStateMasked`, `StartEnds` or `StartSpecK` do not establish anything for a real process whose system refuses random bytes.** These contracts ask that the call returns, with no end for a failure of the random keys (`start`'s have only a failed allocation). The pinned code has such an end: if the system refuses the random bytes, it panics. `RandomStateSpec` and `StartSpecAlloc` also speak of every memory that their preconditions allow, and those do not fix the 16 bytes of the constant `.LCPI1124_0`; with other bytes there the code panics, so they are false (`RandomStateFalse.not_randomStateSpec`), and only `pool_at_run` still takes one. `randomStateSpecOr_entropy` (`ProverX64V3Clmul/Shim/StartK/RandomStateOr.lean`) has the panic as an end. No row uses it. All rows on the run from Prove's entry take one of the three. `finishFrame`, `finish_at_join`, `finish_at_dispatch`, `once_tied_narrow`, the rows on `Handover.lean` and `CommitReadyOn.lean`, and `prove_from_program_of_execute` do not.
- **No theorem shows a return with a proof.** From Prove's entry nothing is proved after 2658, but for `prove_to_ood` and `prove_to_ood_first`, which reach 3748 under more premises. Nothing is proved after 3748: not the rest of `prove_execution`, not the proof's bytes, not the statuses 0, 3 and 19.
- **No theorem shows that a real process meets the premises.** The witnesses of this package are states and hosts that we made. `cold_premises` (`ProverAsm/Witness/ColdCall.lean`) shows on one model host that the premises of `prove_published_of_execute` hold together, but not `RandomStateMasked`. The theorems hold for a process only if its file, loader, libraries and caller meet the premises.
- **An end can be a stop.** A run can end at a failed allocation, at one of the ends of a setup of the pool (`SetupStopIn`), or at a stop entry inside `segments::run`, and that one can be a capacity overflow (`SegStopOf`, `SegStopLanes`). For an input that faults, each failed allocation's entry is an end, by a capacity overflow too, except in `prove_any_call_closed_allocOnly`. `prove_run_fit` does not list the entry of an overflow for the end inside `segments::run`, for an input with `eventsFit x.adv = true`. For such an input, `prove_run_allocOnly` lists no stop outside the two setups but the entries of a failed allocation. But no theorem proves this premise for a guest program. No theorem excludes the other ends for an input, or bounds the memory that the run needs. So no theorem says that a call returns. `AllocAbort` says that an allocation failed, not why.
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
- the state at the start: `CommitPre`, the loaded image (`ImageSource`), and what the run reads later. The theorems of the table above take this state as a premise, with the thread pool set up. `CommitPre` lets two read-only objects share bytes, as in our linked test file. `prove_to_ood` does not take the state.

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

## The linked test file's certificate (not a default target)

`scripts/p02cert/gen.py` writes `ProverAsm/P02Cert/` (about 110 modules, 27 MB, ignored by Git) from the linked test file `wave0.elf`, which is not in the repository: its path is
`--elf` or `P02_ELF`, and the script stops unless its sha256 is the one in the script. It also needs `objdump` and `readelf`, the pinned assembly (`rustc_prover/pin.sh`) and
the built imports of `cli/P02CertLists.lean`, which prints the statement's lists (`lake env lean --run`). `lake build ProverAsmP02Cert` then checks, for each parsed file that
the literals stand for (`FileTab`): the layout, the stop entries, both images and the cut tables (`ProverAsm.P02Cert.Closed`), and the code of every function and of the linker's stub by main's
`matchX64Program` (`ProverAsm.P02Cert.CodeAll`). `ProverAsm/P02CertSrc/` holds the hand-written lemmas of the code clause, among them `CodeMain.lean`, which accepts the linker's 12 bytes at a relaxed
thread-local pair beside the old text. The certificate says nothing on whether the literals are the file that ships, or on a process.

`ProverAsm.P02Cert.Lists` says that each function of the two lists of pinned functions is in the file's host (`ListPlaced`, `MorePlaced`), and in the one with the C library. `ProverAsm.P02Cert.StaticPlaces` says the same of two
premises on static addresses, `StaticsGot` and `WriterImage`.

The library is `ProverAsm.P02Cert.Library.library` and `library_names` (from the premise `LibAddrs`, the recorded addresses of the 62 imports; the layout, the addresses, the stop entries and the names with it) and the two entry calls are `ProverAsm.P02Cert.Sites.entry_calls`.

The end statement is `ProverAsm.P02Cert.End.linked_file`: from the premise that the bytes are the tree `S.C` it gives `ProverAsm.P02CertSrc.LinkedFileFacts` (the parser accepts the file, as the kernel
proves from the literals; the layout; the stop entries; the cut tables by main's `verifyX64Elf`; both images; the code of every section). The docstring of `LinkedFileFacts` lists what it does not say.
`SecCode.relaxed_refines` (`P02CertSrc/PairRefines.lean`) is main's `relaxed_refines` at each of the 67 thread-local places. The generator runs `cli/P02CertLists.lean` and `cli/P02CertParseData.lean`
(`lake env lean --run`), whose imports must be built first (`lake build ProverAsm.P02CertSrc.ParseFast ProverAsm.Contract.Prove.ImageListsAll ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
ProverAsm.Runtime.X64.LinkedChecks`); `objdump`, `readelf` and Lean's parser only propose literals, and the kernel checks each one.

## The loaded process, P.03 (not a default target)

`ProverAsm/P03/` says that a process at the first instruction of an entry has loaded the linked test file (`Deployment.P03.Target.p03`). `scripts/p03record/build.sh` writes the P.02 certificate, `ProverAsm/P03Rec/Recording.lean` and `ProverAsm/P03Rec/Library.lean` (all ignored by Git)
from the file and from one record of a process, and builds the theorem `Deployment.P03.Target.p03_holds`; with `--generate-only` it only writes. It refuses another file or record by the sha256 and never starts the prover. `scripts/p03record/record.py` made the record;
that the process was as the record says is the premise `ProverAsm.P03.Shows`, which nothing proves. `scripts/p03record/test.py` tries the recorder on a small program.

`ProverAsm.P03.Recorded.lib_addrs` (`Library.lean`) proves the premise `LibAddrs` for the recorded addresses of the 62 imports. So `p08_file_recorded` (if the library does not come back from a stop entry that is its own) and `p03_recorded` speak of one host, the file with the library at these addresses, and `lib_apart`
shows `LibApart` there. In this process `memmove` is `memcpy` (`memmove_memcpy`). The library's code is not in that host: one byte stands for each function, so no contract of a library function can be proved there.
