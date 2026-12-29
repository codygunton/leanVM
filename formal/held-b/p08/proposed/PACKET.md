# Decision packet: P.08 `P08ExecutionPublication`, proposed text (held, nothing applied)

Frozen: `drafts/wave0/Return.lean`, sha256 `5dc2671f5aba`. Proposed: `Return.lean` here; the whole change is `Return.diff`. `tree/…/Wave0/Return.lean` is the frozen file byte for byte.
Base: tip 131 (`0db5b79446`) with SrcPcs' `segjoin/pkg-narrow` (tree `dec20f0b4d55`) and `p08/only118`; both are not landed. Run p08w-73: tree `fcde02b422c2`, 3 of 3 targets (`PublicationProved`, `BeforeGap`, the proposed `Return.lean`), END 05:57:42. DEV only: kernel type checking off, until the stack has its kernel run.

**The proposed target is NOT proved.** The open part is one: the guard `Before` (E58, section 4). All else of its conclusion is proved.

## 1. What is in Lean

|Theorem|Says|
|---|---|
|`publication_tied`|from the proposed premises alone, the run ends as the target says, with `Eventually` in place of `Before`. Its stops are of this run (`Runs`, `ColdStopIn`), which is more than the target asks (E54)|
|`publication_eventually`|the same with the target's own stops|
|`eventually_of_guarded`|the proposed target gives `publication_eventually`: so what is proved is a part of the target, and weaker|
|`guarded_of_frozen`|the frozen target gives the proposed one: the proposal asks no new fact of the code. The frozen target itself is false as written (T11), so this says only that nothing is added|
|`BeforeGap.gap`|a small host where a call meets the strongest contract and `Before` fails for the same end|

`publication_tied` takes no `RuntimeContracts`. SrcPcs' `segRunCalls_of_publication` gives `segments::run`'s contracts from the frozen `PublicationCalls` alone.

## 2. The changes, in three groups

### 2a. Facts of the start: a producer at the real caller is named

|Added premise|Finding|Producer at the REAL caller|New trust|
|---|---|---|---|
|the image's fixed bytes are not in the shared memory `H`|T12|`publish_start` (landed), from `prove_to_cpu_prove`'s `SharedCall` and `ProgramApart`|no|
|the program's 216 bytes are in no live block|T13|the same|no|
|the program's bytes are apart from the result's slot|T14|the same|no|
|the public input is off the GOT slots, the program, the result|T16|the same|no|

`publish_start` has one premise of its own: the linker does not put `hashmap_random_keys`' path string at address 0 (P.03).

### 2b. Facts that remain a condition

|Added premise|Finding|What it is|New trust|
|---|---|---|---|
|`ExecLoaded`: the executor's image, in memory at the entry; `TABLE` aligned to 8 and not at 0; five worker bodies|E40, P.02, P.03|a link and load fact. `ExecLoaded.at_cpu` carries it from `prove`'s entry to `cpu::prove`; no theorem gives it at `prove`'s entry|no: checked from the file by P.02 and P.03, both open|
|`ExtraPlaced`: 21 bodies|E48|`PublicationCalleesPlaced` lacks them. An inventory fact of P.02|no|
|`worker`: + 160 bytes (`Sr + 8224 ≤ Sd`)|S3 and S4, one change|a static sum of the pinned code (6128 for a claim, the frozen lines have 5968). `Sd` is a bound that the statement chooses. The same change as `ClaimRoom` in P.06's packet|no|
|`once : Sr + 2960 ≤ Si`|E50|the room of `Once::call` for the closure that builds `bounded_dlog`'s table. `Si` is a bound that the statement chooses. The setups' contracts go up in it (`TopologyInitSpec.up`, `PoolInitSpec.up`). `OnceCallSpec` at a larger `Si` is another instance of the trusted contract, which the end statements assume at each depth|no contract that they do not have|

### 2c. Weaker conclusions

|Change|Finding|Why|
|---|---|---|
|one more stop: the entry of `resume_unwind`|E53|a claim that panics is raised again there. With `SmallLive` (each live block has fewer than 2^62 bytes) or another repair of E53, this change goes away|
|`∃ P ≥ y.1.pages`, and the run is published with `P` pages|T11|the frozen equality is FALSE for a run with segments (RunPages' counterexample, run on the Rust). The code reserves the page of each cell that a dispatch reaches, so the published memory can have more pages than the serial run's. The cells are the same|

## 3. The frozen premises that stay

- `DfKept` (E52): stronger than the proofs need. IngestPacket's repair (three contracts that say that DF is clear) is not in this packet.
- `PublicationCalls`: unchanged, field by field. Not one contract is added.
- E41 and E43 (a pool that is set up by `Plan::new`, and a pass after a cold setup) are not in P.08's text. The landed `segRun_libs` and `once_closed` cover both.

## 4. E58: `Before` is OPEN

`Before exits` forbids each step FROM an exit, a stop entry or an allocation failure, up to the end of the piece. It may END at one.

|Piece|Exits, beside the 42 stop entries (`abort` and `_Unwind_Resume` are library code, the others are the prover's)|External calls in it|
|---|---|---|
|A: entry to `cpu::prove:23`|`retOf m`, `kp + 23`|all calls of `execute_with`, table below|
|B: `:23` to `prove_execution:69`|`retOf m`, `kp + 67`, `ke + 69`|`memcpy` at `cpu::prove:30`, one call|
|C: `:69` to `:118` or `:112`|`retOf m`, `kp + 67`, `ke + 118`, `ke + 112`|those of `layout_of`; the target takes its contract and the fragment's as hypotheses, and both are also `Eventually` statements|

### The external calls of piece A

By a script over the pinned assembly, `DBG_PROF` not set, without the error texts' and unwinding's own code. "References" = GOT or PLT references; a function can call more often through a register.

|Callee|References / functions|Contract|Own code in the program|Prefix evidence today|
|---|---|---|---|---|
|`malloc`|64 / 20|`MallocSpec`|no|none|
|`calloc`|8 / 6|`CallocSpec`|no|none|
|`realloc`|4 / 2|`ReallocSpec`|no|none|
|`posix_memalign`|8 / 3|inside `RustAllocSpec`; else not reached|no|none|
|`free`|327 / 72|`FreeSpec`|no|none|
|`memcpy`|20 / 8|`MemcpySpec`|no|none|
|`memmove`|6 / 6|`MemmoveSpec`|no|none|
|`memset`|1 / 1|`MemsetSpec`|no|none|
|`bcmp`|6 / 4|`BcmpSpec`|no|none|
|`syscall` (futex wake)|34 / 8|`FutexWakeSpec`|no|none|
|`__tls_get_addr`, by the PLT|3 / 3|`TlsGetAddrSpec`, `PltJmp`|the PLT entry only|none|
|`std::env::var::inner` (`DBG_PROF`), which calls `getenv`, `strlen`, `malloc`, `memcpy`, `syscall`|1 / 1|`PublicationEnvLookup`|yes, but the contract is assumed|none; its own code can be walked, its library calls not|
|`Once::call` (`bounded_dlog`'s table)|1 / 1|`OnceCallSpec`|yes, assumed|the same; the closure's part is proved from pinned code|
|the setups of `TOPOLOGY` and `POOL`|3 / 3 each|`TopologyInitSpec`, `PoolInitSpec`|yes, assumed|the same; they also start threads|
|`parallel::drain`|3 / 3|`DrainSpecMachine`|yes, assumed|none: it runs the claims of the calling thread, and those call the library|
|`__rust_alloc`|-|`RustAllocSpec`|yes|provable from its code and `malloc`'s evidence (`rust_alloc_spec`)|

`log10`, `getpid`, `write`, `open64`, `statx` are reached only with `DBG_PROF` set.

### Does a linked host fact cover any of them

By reading `wave0/Host.lean`. **No.**

- P.02 and P.03 use `mkX64HostExt pinnedSpec lay X hX`. Its program is the pinned code and the further sections `X`. `X` is only structurally checked. The library's code, if it is in the model at all, is in `X`, and nothing is said of it.
- P.03 ties each library symbol to a DSO and an address in an executable mapping of that DSO. So it can show that a library function's ENTRY is not at an exit: the exits `retOf m`, `kp + …`, `ke + …` and all stop entries but two are in the prover's image. This is a fact of one address, not of the addresses that the call passes.
- `RunsProver` does not occur in `formal/` at tip 131 nor in `wave0/`. P.01 is about single instructions of the pinned code.
- No library function has its code in the pinned assembly. So "provable by the code addresses" applies to the prover's own functions only: a placed function without an exit in it does not step from one (`Placed.mask` in the held `p08/mask`).

### The smallest missing condition, per call

For a call of a function `f` from `m`, in a piece with the exits `X`:

> From `⟨m, f⟩` the run ends as `f`'s contract says, and up to that end no step starts at an address of `X`, at a stop entry or at an allocation failure.

As text: the contract of `f` with `Before X` in place of `Eventually (step1 Host.exe)`. It is needed for the calls that P.08's run makes, not for each state. For a library function without a callback it follows from two facts of the real library:

1. up to its return it runs no instruction of the prover's image;
2. it does not enter `abort` or `_Unwind_Resume` before it returns.

It has no supplier. It is NOT added as a premise anywhere.

### Two options, as text only

1. Keep `Before`, and add the condition above per call. This is additional trust in the C library, in `Once::call`, in the setups and in `drain`.
2. Say in the target only where the run ends, as `publication_eventually` does. This is a weaker conclusion: a run could pass `kp + 23` or a stop entry inside a library call before it ends. No proof in the tree uses P.08's guard: `P08ExecutionPublication` has no consumer in `wave0/`.

This packet takes neither. The proposed text has the frozen `Before`.

## 5. Decisions for the statement owner

1. The premises of 2a and 2b, or not.
2. S3 and S4 together: + 160.
3. The stop of E53: the wide one, or a repair.
4. T11: the open number of pages.
5. E58: section 4.
