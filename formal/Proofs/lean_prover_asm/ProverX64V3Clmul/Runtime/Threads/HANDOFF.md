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
- **Step 2, second part** (`f46ae0b822`, `c0e0b7a4fa`, `0fd168e156`, `c1555b4f6a` and the plain-step and loads commits after it; each module built alone, not `all`):
  - `Pool/Join.lean`: `join201`, the `lock cmpxchgq %rcx, 256(%r14)` (directive 201), from Kraken's semantics of `cmpxchg` (`stepCmpxchg`, `ok_lockCmpxchgFork`; the pattern of `GrindClaim.cas_step`): both outcomes, from any memory.
  - `Pool/Keeps.lean`: the worker's phase `phaseW k D` (joined at 202 with ZF set, 203, 204, 205, or `D`: in `drain`'s call; `D` is a parameter that holds at no place of the loop, see below); `step_of_acc`: a locked step from any memory is a step of the relation on an empty buffer, memory after it the end's (through `can_step` with `R` equality); `join_step` (both outcomes as `Sys` facts), `keeps_join`, `keeps_exit` keep `Balance`.
  - `Pool/Loads.lean`: the generation's loads (63, 191, 207) and the entry word's (195), one step from any memory (`word_load`).
  - `Pool/Inv.lean`: `Settled` = `Balance` ∨ (entry closed ∧ no worker joined). `Balance` alone is NOT an invariant: an opening stores `0` to `exited` (41517) before `0` to the entry word (41518), so in between `exited = 0` with the old joins still counted; the disjunct covers that window. Kept by `settled_same`, `settled_flush` (entries off both words), `settled_flush_closed` (the opening's other stores landing), `settled_zero` (both words `0`), `settled_join`, `settled_exit`, `settled_plain` (a plain step that keeps who is joined; `plain_step`: memory unchanged). `joined_blocks`: while a worker is joined, `exited ≠ joins entry`, so no site's spin (41543-41549) ends: the pool-level half of a worker's `hkeep`.
- **The claims premise** (checked on `Ntt/Replicate/FnJob.lean`'s `repl_run`, a `ClaimRunIn`) does not have `Hyp.claim`'s form; reported to Main. The coordinator's decisions: Call's clause for `memcpy`/`memmove`/`memset`/`bcmp` is defined from the sequential contract (a lemma), and a stop branch ("returns, or stops at a named exit"). That work, D2 and the real site belong to the second worker (`ThreadSite`, worktree `a-thsite` from `f46ae0b822`: `Drain/Run.lean`, `Lift.lean`, `Threads/Site/*`). This worker keeps `Pool/*` and this section.

## Step 2: what is left, and two findings

1. **`D`, "in `drain`'s call", from state alone.** A worker inside `drain` or a claim runs code thread 0 runs too, so its pc does not tell its phase. The candidate: pc outside the loop ∧ the return slot at the loop's RSP − 8 (in the worker's VIEW) holds `addrOf (k + 205)`. Every call of the loop writes that slot, so a stale `205` is overwritten before the next callee runs. It needs: the claims and `drain` never write the slot in their INTERMEDIATE states (`drain_ends` gives only the end; `Back.ag` only the end). Alternative: phases from the run's history (`Joined r i n` = a successful join of `i` before `n` and no exit since); then an exit step must be shown to follow a join, which is again a fact about `drain`'s intermediate pcs.
2. **Circularity, PoolInv ↔ `drain_ends`.** `Settled`'s preservation at a worker's exit needs the worker to be joined there, i.e. its steps from the join to 205 to be `drain`'s, which `drain_ends` gives only under `hkeep` for ALL later moments, and `hkeep` needs PoolInv. The way out is a prefix form of `run_lift` (`Lift.lean`, now the second worker's file): "if the rely held on `[n, m)`, thread `i`'s steps in `[n, m)` are steps of the confined run and keep `F`" (a safety form, by induction on `m`), and then PoolInv by induction on time using it. Tell the second worker before it changes `run_lift`'s shape.
3. **Still to do here:** the worker's other places (`settled_plain` with "who is joined" unchanged: the walks of 189-210 and 55-68 from `Drain/Walks.lean`'s pattern; the loads 63, 191, 207, 195 are done, `Pool/Loads.lean`); a buffer clause (no worker's buffer holds a byte of the two words; thread 0's holds the opening's stores in order) and its preservation; the openings (`OpeningShape`: the uniform tail is `movq $0, 128(r)`, `movq $0, 384(r)`, `movq $0, 256(r)`, `lock incq (r)`: 71 sites in the `.s`, 77 stores of `0` to 256 in all; the job's stores before it vary, with `leaq` between and immediate lengths; `all_openings` needs a generated list of (function, directive, register)); `opening_keeps`; `Settled` over `Reach` with thread 0's moves as the site's obligation; then the drain_ends premises: `F` = worker `i`'s exit changes `exited` (always, +1), `hkeep` from `joined_blocks` (thread 0 stays in the site's spin) and the job words fixed between the opening and the spin's end.
4. **The second worker's new shapes** (its message, branch `a-thsite`, not yet landed): `Lift.run_step` is `run_lift`'s step case alone (the prefix form of item 2 is an induction over it); `Hyp … R Rc J stop` with a per-range rely `Rc v w`; `drain_ends` takes `hkeep` and `hkeepC` (the rely of a claimed range, from the claim's `XaddAt` on), and ends in `EndsAt` (return ∧ `J`, or a stop). `StepAt`'s `Keeps F` may become "the step's writes avoid `F`"; then `Quiet` is about writes, which is what the exit's `F` (`exited`) needs anyway.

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
- **`drain_safe`** (`Drain/Run.lean`): the prefix form of `drain_ends`, with the rely only on `[n, M)` (`Lift.KeepOn`) and no fairness. Its conclusion is `SafeAt`: still running with `Quiet` up to `M`, or ended at some `n' ≤ M`.
- **`Atomic`** (third worker, `ThreadSite2`):
  - `Lift.StepA` = `StepAt` ∧ `AtomAt`: from every view `R` reaches, the step reads in one piece (`OnePiece`) or only bytes on which memories related by `R` agree; a library call writes, outside `Call.mem`, only bytes of `W`.
  - `Threads/Atom.lean`: `AtomStep r i n k` is `Atomic`'s two clauses for one step, windows from `n`; `atomic_of` gives the trusted `Atomic` from them at every step with `n = 0`. `NoReadOn r i F W n₀ a b` is the premise on the others for clause (b). `atom_step`, `step_upto`, `run_upto` (`prefix_step`/`prefix_run` collecting `AtomOn`, `Fresh` moments).
  - `Drain/Piece.lean`: the counter's five accesses read one aligned 8-byte span (`one_ctr`, by Kraken's `load` and `rmw`); `Hyp.ctrAl` (counter aligned) is the new premise this needs.
  - `Hyp` gains `Wc` (what a claim's library calls write) and its claims run under `StepA … (Wc v w) (Rc v w)`. `drain_safe` gains `hnr` (others do not read `Wc v w` after the claim's `XaddAt`) and concludes `AtomOn`; its running branch `RunsAt` also says the thread can step once its buffer is empty (the safety clause). A window that starts before `n` is the caller's: none does when the thread stepped at `n - 1`.
- **Generic site** (`Site/Generic.lean`): any job whose claims are a `ClaimRunIn` with a constant read set `R`, given `Shape` (claim bytes `W c` ⊆ `J`, apart from `R`; `eff c` nothing outside `W c`; `Inv` needs only `R` and `J` mapped): `site_claim`, `site_hyp`, `site_drain_ends`, `site_drain_safe`, and `site_drain_keep` (`F := keepF`: a dispatch's thread changes only the job's bytes, its stack and the counter, on its view and in its buffer). `Site/Replicate.lean` is its instance (`repl_shape`); `Site/StepSums.lean` a second one, `step_sums::<1>` (`claimRun1`: `memset`, `fold_group`, stops at `AtStop`): `sums_shape`, `sums_hyp1`, `sums_drain_safe1`.
- **Left to the pool line:** `hkeep`, `hkeepC`, and now `hnr` (no other thread reads `siteW v w`: the claim's bytes and the thread's stack); `Keep` proper (after the dispatch's end no thread writes the job: a worker's exit is a locked step, which drains its buffer; the idle loop's writes).
- **Writes avoid `F`:** `StepAt` now asks that no write is a byte of `F` (the write spans of an instruction, `Call.wr` of a library call).
  - `can_step_buf`: a step adds no entry that names a byte of `F`.
  - `Drain/Counter.lean`'s `ctr_wr`: the counter's accesses write only its word.
  - The scratch stack of a library call lies inside the caller's `Wr` (`memIn`), which is the thread's own stack at the site (`Own`).
