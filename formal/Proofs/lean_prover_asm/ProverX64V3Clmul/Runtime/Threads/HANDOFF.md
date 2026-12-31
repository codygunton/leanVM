# Threads: where it stands (handoff)

The branch is `prover-fv/worker/a/a-threads`. The design page is `docs/ai/prover-fv/drafts/live/THREADS.md`, outside the repository. Option A, store buffers in the model, is chosen; `THREADS-TSO.md` gives the reasons. The review is `THREADS-review.md`; its M1 to M5, R1 and P3 are fixed, and R2 is kept permissive by the coordinator's rule.

## Done, all built

**Trusted text:** `Design/{Run,X64,Check}.lean`.
- A buffer is a group of entries per step. `Flush.head` / `Flush.pass` with `Arch.pass` (`Ent.Pass`).
- Entries come from `stepS` write spans, plus `Changed` bytes.
- `sfence` emits a marker; library calls buffer distinct bytes, streaming or not.
- `Run.Fair` = `threads` + `drains`. `Atomic` is an obligation. `DrainEnds` reads `Post` on the view.
- Checks: the toy ones, `sb_both_old`, `silent_lands`, `dekker_*`, and on `arch` itself `plain_lands_first`, `sfence_marker`, `nt_marked`, `plain_passes_nt`, `fence_holds`, `plain_keeps`, `entries_bytes`.

**1a:** `ReadFrame.lean`.

**`Spans.lean`:** `AllS.mono`, `AllS.leaf`, `stepS_of_step1Acc`, `changed_of`, `view_entries`.

**1b:** `Lift.lean`, commit `443ba35d7c2e`.
- `StepAt` / `At` are on the view, and `stepAt_of_acc` takes a list `wl` of the writable bytes.
- `eventually_stepAt`, `stepAt_any`.
- `can_step`: a draining step is enabled only on an empty buffer.
- `drain_wait` (by `drains`), `run_lift`; its rely `hkeep` covers every move that is not the thread's own step.

**1c:**
- `Drain/Walks.lean`.
- `Drain/Steps.lean`: the segments in `Acc` = `step1Acc (Kd x job) (InRange (frame x) 88)`.
- `Drain/Counter.lean`: `load20`, `load57`, `load93`, `xadd48`, `xadd84`, each one step from any memory.

## Done: 1c part 3, the composition (`Drain/Run.lean`, not a module): `drain_steps` (a run within `R` from the entry to `Done`, every host) and `drain_ends` (by `run_lift`); the plan it followed:

1. **The rely**, a bundle `Rely x job R`:
   - `ag`: `R → Ag Kd Kd`;
   - `wr`: `R` survives equal writes in the frame;
   - `ctr`: `R d₁ d₂ → Mapped d₂ ctr 8 ∧ wordOf d₁ ctr ≤ wordOf d₂ ctr`;
   - `refl`: after a change of the counter only, `R e e`;
   - `trans`.
2. **Segments into `StepAt`:** `eventually_stepAt hlib`, with `wl` = the frame's 88 bytes. A lemma is needed: `InRange a n q → q ∈ (List.range n).map (a + ofNat ·)`.
3. **Counter steps into `StepAt`:** `stepAt_any`, with `stepS_of_step1Acc` on `load*` / `xadd*` from `view s d` and `changed_of` with the counter's 8 bytes. `R st st` comes from `refl`. `¬ lib` at a counter address follows from `hlib` and `oneStep_placed`.
4. **The memory invariant:**
   - `D₀` is the memory after `head_run`.
   - The frame's bytes `[8, 88)` and the slot agree with `D₀`, and `[0, 8)` is mapped. This gives `Saves`, `Mapped` and `VtableSlotAt`.
   - It is kept by R-moves (through `ag`), by `xadd` (the counter is apart from the frame and, by a premise, from the slot), and by the segments and claims.
5. **The claims as premises:** at `Calls … v w r st` with `J`, a run in `StepAt` to the return.
   - `pc = retOf`, RSP + 8, callee-saved, `df`.
   - `Ag Kd Kd st st'`.
   - The counter's word does not fall.
   - `J`.

   `J` is kept by `R` and by writes to the frame or the counter only.
6. **The loop**, by induction on `n - v`:
   - At `Calls v w`, `w ≤ wordOf mem ctr`.
   - After the claim, the load and `back_run`, `xadd84` returns `v' ≥ w > v`. `claim2_run` gives `Calls v' w'` with `w' ≤ v' + b`, and the counter is `v' + b` (no wrap: `n + 4096 ≤ 2^64`).
   - The first range goes head → `load20` → `load_run` → `first_run` → `xadd48` → `claim_run`; then `leave_run` at 96.
7. **Then `run_lift`:** thread `i` reaches `drain`'s return with `Done` (callee-saved, `J`, `Kd` outside `[0, 80)` as at the entry) in every fair run where the other moves keep `R`.

## Done after 1c

- **The fold** (`e40b25dd57`, `build all` green): `Elf/X64/Frame.lean` proves the two-memory simulation once, `step1Acc_sim`, for any `Rel` with `MemSim Rd Wr Rel` (loads of checked bytes read the same, stores keep `Rel`). `step1_frame_dmem` is its instance for `MemFrame` with every access allowed (`AllAcc.of_all`, `Sym/Access.lean`), `step1Acc_agree` (`ReadFrame.lean`, now 73 lines) for `Ag`, `Block.lean`'s `interp_cont` for `Eq`. Main lands 1a-1c from this commit.
- **D1 and D3** of the review's sixth read (`9a8c258b22`):
  - D1: `run_lift` and `drain_ends` ask `hkeep` only from the entry `n` and while thread `i`'s own steps have kept a byte set `F` (`Lift.Quiet`). `F` is what the thread writes only after `drain` returns, by a write that always CHANGES it (a store of an equal value would leave `Quiet` true): a worker's `lock incq 384` (`exited`), thread 0's `lock incq` of the generation (offset 0) at the next opening, not the job words, which the next job may store unchanged. `StepAt` keeps `F`; `Hyp` gains `fFr`, `fCtr` (`F` apart from the frame and the counter); claims keep `F` by their `StepAt`.
  - D3: `StepAt lib Call Spawn tb F R` has a library branch: a call by `LibCalls` (not the `syscall`, no `Spawn`), which returns (a leaf), lists its writes, and guarantees every post its ends within `R` meet. `can_step` builds its move (`Spans.libEntries_of`).
- **Step 2, first part:** `Pool/Balance.lean`: the pool's words, worker phases, `joinedAny` (a `Finset` count), `Balance` (joins of the entry word = `exited` + joined workers, per JOIN), kept by a join, an exit and every other move; `site_quiet`. `Pool/Exit.lean`: `exit205`, the worker's `lock incq 384(%r14)` (directive 205 of the loop), one step from any memory: `exited` one more, nothing else changed (with `balance_exit`).

## Next, in the coordinator's order

1. **Step 2, the rest** (draft `THREADS-step2.lean.txt` on Lucy):
   - the worker's loop is ingested: `ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code` (`__rust_begin_short_backtrace` of `pool::{closure#0}::{closure#1}`, asm lines 233734-234067); its placement is in `Execute/SegRun/Top/WorkerCode.lean`;
   - `phaseW` as a table of its directives (spin, marked, parking, joining, joined = inside `drain`'s call, other); walks of its segments as in `Drain/Walks.lean`, each segment confined (`Acc`-like) except the pool's word accesses (`lock cmpxchgq` 256, `lock incq` 384, `xchgb` parked), which are single steps from any view as `Drain/Counter.lean`;
   - the loop's lock directives: 27, 39, 83, 86, 89 (thread handle and parker refcounts), 122 (`ThreadId` counter), 139, 145, 154 (parker), 201 (the join, `lock cmpxchgq %rcx, 256(%r14)`), 205 (the exit, done), 250, 261, 274; the call of `drain` is 203. The join is not a `oneStep` (`stepD` forks a `lock cmpxchg` whose success is not known, `Step.lockCmpxchgFork`): state it from `Kraken`'s semantics of `cmpxchg` directly, both outcomes, from any memory;
   - `worker_keeps` by phase with `balance_join`/`balance_exit`/`balance_same`; `OpeningShape` and `all_openings` (one `decide +kernel`) and `opening_keeps`; then `PoolInv` over `Reach`.
   - From `PoolInv`, a worker's `drain_ends` premise: `F` = its `exited` word bytes; `hkeep` in the window from `balance` (no close completes while it is joined) and `job` (the words fixed from opening to the wait).
2. **One real site end to end**, with D2: make the claim's rely depend on its range, `R v w` (no other thread writes the footprint of tasks `[v, w)`), discharged by the `lock xadd` tiling; then discharge `Hyp.claim` once from a real job proof (the smallest site whose claims are proved).
3. **Only then the general `DrainEnds`:** `Atomic`, `Keep`, safety.

Where to start: `Pool/Balance.lean`; `Hyp`, `Rely`, `drain_ends` in `Drain/Run.lean`; `StepAt`, `Quiet`, `run_lift` in `Lift.lean`.

## A site (lane A, line Site; branch `prover-fv/worker/a/a-thsite`)

**Open premise `LibApart`** (`Threads/LibApart.lean`): the C library entries that the model tells apart are apart.
`memcpy` and `memmove` form one class, since glibc resolves both to one function; they are apart from `bcmp`, `memset`, `__tls_get_addr` and `syscall`.
P.02's certificate is to prove it from the checked layout (`LibAddrs`). Every theorem that takes it says so.

- **The stop branch:** `Hyp.claim` ends in `Back ∧ J` or `stop`. `drain_ends` ends in `EndsAt`: the return with `J`, or `AtStop`.
- **D2, a rely per range:** `Hyp` gains `Rc v w`.
  - The claims run within `Rc v w`.
  - `drain_ends` is a loop over the run (`to_first`, `xstep`, `to_next`; `pos_lift`, `xlift`, `claim_lift`).
  - Its premise `hkeepC` asks for `Rc v w` only after the thread's `lock xadd` claimed the range (`XaddAt`).
  - `XaddAt.tiles` / `XaddAt.apart`: no task is taken twice while the counter does not fall.
  - `Lift.run_step`: `run_lift`'s step, factored out.
- **Library calls** (`Site/MemCall.lean`, `Site/Witness.lean`, with `MemCalls`/`TlsCalls` in `Design/X64.lean`):
  - `stepAt_mem`: a `MemCallIn` step is a `StepAt` step within a rely that gives `Ag Rd Wr`.
  - `libCalls_exist`: a `LibCalls` with `MemCalls` and `TlsCalls` exists. Its `frame` and `agree` hold, and its reads at the TLS entry cover the `tls_index` word and the return slot.
  - `Atomic` also forbids other threads to read a library call's writes during its window.
- **The bridge:** `eventually_runStepIn` (`Site/MemCall.lean`) turns a run under `RunStepIn` within `Rd`/`Wr` (the sequential claim proofs) into a run under `StepAt` within any rely giving `Ag Rd Wr` that survives equal writes in `Wr`. It covers `step1In` → `step1Acc` and `MemCallIn` → `stepAt_mem`.
- **The site, `replicate`** (`Site/Replicate.lean`):
  - `SiteJ` is `J`: `ReplInv`, `WORKER_ID`, the stack below the frame, the GOT words, and the job's bytes mapped.
  - `relyR` is `drain`'s rely; `relyC v w` adds agreement on the tasks' regions of `[v, w)`.
  - `ReplSite` is the layout.
  - `claimPre`: `ClaimPre` and `GotSeen` from `Calls` and `SiteJ`.
  - `repl_claim`: `Hyp.claim` from `repl_run`.
  - `repl_hyp`: the whole `Hyp`.
  - `repl_drain_ends`: `drain_ends` at the site.
- **Left to the pool line:** the premises `hkeep` (others keep `relyR`) and `hkeepC` (others keep `relyC v w` after this thread's `XaddAt`). They follow from `PoolInv` with `XaddAt.apart`.
- **Next on this line:**
  - `drain_safe`, a prefix form for `ThreadPool2` on `Pool/Prefix.lean`'s `prefix_step`/`prefix_run`;
  - then `StepAt`'s writes to avoid `F` (agree the `Quiet` change with the pool line first).
