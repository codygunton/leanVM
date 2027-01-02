# Threads: where it stands (handoff)

The branch is `prover-fv/worker/a/a-threads2` (from a-thstart, with a-threads merged and ported to the library state;
`a-threads` stays as history). The design page is `docs/ai/prover-fv/drafts/live/THREADS.md`, outside the repository. Option A, store buffers in the model, is chosen; `THREADS-TSO.md` gives the reasons. The review is `THREADS-review.md`; its M1 to M5, R1 and P3 are fixed, and R2 is kept permissive by the coordinator's rule.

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

## Step 2, third part (worker `ThreadPool2`; each module built alone, not `all`)

**The two blockers, settled:**
1. **No return slot.** A worker's "joined" status comes from the run's history: set by its successful join (201), cleared by its exit (205). `drain`'s `F` for a worker is the entry word and `exited` (`WordByte p`; `words_not_frame`, `words_not_ctr` give `Hyp.fFr`, `Hyp.fCtr`). With `StepAt`'s "the step's writes avoid `F`" (ThreadSite, agreed, its item 3), no step inside `drain` or a claim can join, exit or buffer an entry on the two words, whatever its pc; a failed `cmpxchg` inside one changes no status. No fact about `drain`'s intermediate pcs is needed.
2. **The cycle.** The invariant is proved along a run by strong induction over time (`inv_run`, `poolInv_run`); at the move from `m` the rely of a worker in `drain` is known on `[n, m)` only, which is what the safety forms need: `Pool/Prefix.lean` (`Lift.KeepOn`, `prefix_step`, `prefix_run`, no fairness; `38fdf5cbaa`) and ThreadSite's `drain_safe` / `SafeAt` on it (`Drain/Run.lean`, merged at `d7d50729ba`). "Settled over `Reach`" becomes "over a run's prefix": a history status does not live on `Reach` states.

**Done:**
- `Pool/Walks.lean`, `Pool/Segs.lean` (`8f92c4c50e`): the loop's directives 55-68 and 189-210 walked with the 80-byte frame (RSP − 8 .. RSP + 72) as the only region, cut at the pool words' six accesses, 55 and 69; each walk a run within the frame (`WAcc`) from place to place (`WAt`); `try196_run` / `after202_run` give `AtJoin` (RCX = RAX + 1, RAX < 2^63) and `AtDrain` (return address 205, RDI = R14 = the pool, RSP = sp − 8).
- `Pool/Sites.lean` (generated by `scripts/openings-gen.py`, `--check`), `Pool/Openings.lean` (`ce2e97ca79`): 71 openings in 28 functions, `OpeningShape` (the four-directive tail), `all_openings` and `openings_length` by `decide +kernel`, `opening_at`.
- `Pool/Buffer.lean` (`59a2fd43e1`): `BufC` (no worker buffers a byte of the two words; thread 0 at most the opening's whole plain stores of `0`, to `exited` then the entry word, one per group; while either is buffered the entry word is closed and no worker joined; while only the entry word's is, `exited = 0`); `flush_split`; `bufC_flush`: every flush keeps `BufC` and `Settled`.
- `Pool/Run.lean` (`e60bc4b06c` and the next commit): `PoolInv = BufC ∧ Settled`; `poolInv_quiet` (a step that changes neither word nor the joined set and buffers no entry on the words), `poolInv_join`, `poolInv_exit`, `poolInv_run`, `joined_blocks_run`; `wseg` (a loop segment is a `StepAt` run within `RW`, the frame's agreement) with `words_not_wframe`.

## Step 2, fourth part (worker `ThreadPool3`; each module built alone, not `all`)

**Done:**
- **The history status** (`bca473926a`, `c8ab9246e8`): `Balance`, `Settled`, `BufC`, `PoolInv` count the workers of a predicate `J : Nat → Prop`; a move relates `J` before to `J'` after, and only the workers (`1 ≤ j`) need to agree. In a run it is `JoinedH r p i m` (`Pool/Keeps.lean`), read off what worker `i`'s OWN steps do to the two words in memory: set when its step changes the entry word (`JoinsAt`), cleared when it changes `exited` (`ExitsAt`). A step that leaves both words keeps every status wherever the thread is (`joinedH_same`), so nothing about `drain`'s places is needed. `PoolAt r p T m` is the invariant at a moment. `join_step`, `exit_step` state the two locked steps. `WPhase`, `phaseW` are gone.
- **A worker's steps** (`c8ab9246e8`, `1c5d99d29b`): `poolInv_worker` (a step with `QuietAt` of the two words: `step_bufs`, `wordsSame_of_quietAt`, `poolInv_same`); `quietAt_of_stepAt` (a step within any rely whose writes avoid the words: a loop segment by `wseg`, a load, a parking step) and `quietAt_of_safe` (`drain_safe`'s `SafeAt` up to the next moment gives `QuietAt` before `drain`'s first end); `WStep` (quiet, or the join at 201 not joined, or the exit at 205 joined) and `worker_step`; `poolInv_run_workers`: `PoolAt` along a run from thread 0's steps (the sites) and a `WStep` for each worker step.
- **Bounds:** `poolInv_exit` derives `exited + 1 < 2^64` from the balance. `poolInv_join` takes `JoinsBounded r p` (below).
- **The openings** (`1ebc00e08b`, `b5833dbfea`, `Pool/Store.lean`): `store_stepS` (from Kraken's semantics: `movq $0` writes one span, the 8 bytes at its address), `store_group` (one plain entry, the whole 8-aligned word with `0`, no `Changed` bytes), `store_step0` (thread 0's step there is a `Store0` with an `IsZ` entry), `opening_off`, `opening_exited`, `opening_entry` keep `PoolAt`. `BufC` gains the shape "the store to `exited` buffered alone".
- **`drain`'s rely for a joined worker** (`99ad436a67`): `joinedH_stays` (joined while its steps are quiet on the words), `worker_keepOn` (`drain_safe`'s `hkeep` from `PoolAt` up to `M`, the site's guarantee for thread 0 while its wait has not ended, and the other workers keeping `R`).

**OPEN, internal premise of the pool line (Main's rule: never in an end statement or row theorem; owed before the pool line lands as a row):** `JoinsBounded r p` (`Pool/Run.lean`): while open, the entry word stays below `2^63 - 1`. Joins are not bounded by the workers alone: a worker joins once per generation value it reads, and in one window (entry word `0` landed .. close) the generation moves once, so each worker joins at most 3 times (a value read before the window, then the values before and after the bump): at most `3 (T - 1) < 2^63 - 1` for `T < 2^32`. Deriving it needs each worker's `last_generation` (frame/register) through its whole loop, the parking path 69-188 and across `drain` (callee-saved or frame, `Done`), and that only thread 0 bumps the generation, at its openings.

## Step 2, fifth part (worker `ThreadPool4`; each module built alone, not `all`)

**Done:**
- **The worker's place along the run** (`969f012188`, `Pool/Position.lean`): `WPos` (free in a segment, at a load, at the join, on the way into `drain`, in `drain` since its entry `n`, back at 205, after a stop entry, on a path not walked), each ready for the worker's next step; `wpos_step` (each step is a `WStep`, and the worker stands somewhere after it), `wpos_upto` (by induction up to any `M` to which `PoolAt` holds), `worker_wstep` (`poolInv_run_workers`' `hwork`), `poolInv_run_loop` (the invariant along a run from thread 0's steps, a `WorkerHyp` per worker and `JoinsBounded`).
  - The loads write nothing (`word_nowr`: a walk from `tWordRo`, the word read-only), so each is a step within equality on the view (`load_stepAt`, `load_at`); `spin66_run` (where the parking path comes back); `after202_zf` (the join's ZF decides the leaf: a success goes into `drain`, a failure to 191 or the join).
  - `join_step` / `exit_step` give the registers after the step; `WStep` and `poolInv_join` take the join's registers.
  - `WorkerHyp`: the loop frame its own (`frame`: no other move changes it on the worker's view) and mapped, the generation and entry word mapped on the view (`mapF`, `mapG`, `mapE`); `drain`: safe up to every `M` to which `PoolAt` holds (the site's: `repl_worker_drain` below); **OPEN** `off`: from the worker's start (0-54) and each parking (69-188), until it stands again at 55, 66 or 195, its steps avoid the two words, and there it runs with the loop's RSP and the pool in R14 (the code touches the pool only at the generation and the parked flag; the callees take no pointer to it); **OPEN** `stop`: after a stop entry its steps avoid the two words.
- **Thread 0's openings** (`b81b34d820`, `Pool/Window.lean`): `opening_prog` (the tail of each generated opening in the program, for `store_step0`); `CW` (closed and quiet: from a site's wait after its close, `cw_of_wait`; kept by the others' moves `cw_next`, by thread 0's quiet steps `cw_quiet0`, by the counter's store `cw_counter`) gives `opening_exited`'s premises (`win_of_exited`); `Win` (the store to `exited` buffered alone, or landed with the pool closed and quiet; kept by the others' moves `win_next`) gives `opening_entry`'s (`opening_entry_of_win`). `others_move`: a worker's step is a `WStep` (a join fails on the closed entry word; no exit while none is joined), a flush lands an entry off the words or thread 0's store to `exited` (`flush_words`).
- **A worker's `drain` at `replicate`'s site** (`Pool/SiteRepl.lean`): `repl_worker_drain` gives `WorkerHyp.drain`'s clause from one entry by `repl_drain_safe` with `F = WordByte p` (`words_not_frame`, `words_not_ctr`), the entry within `relyR`, and `hkeep` by `worker_keepOn`.

## Step 2, sixth part (worker `ThreadPool5`; each module built alone, not `all`)

**Done:**
- **Thread 0's bump and close** (`4c216e8f85`, `Pool/Bump.lean`; the fifth part's item 3): `bump_acc`, `close_acc` from Kraken's semantics for any place in the program and any base register (`lockIncq r`, `closeD r` = `lock cmpxchgq %rcx, 256(%r)`; the sites close by a `cmpxchg` loop, `orq %rbp, %rcx`); `bump_step0` / `opening_bump` (the generation is apart from both words, the step drains nothing left), `close_step0` (RCX counting RAX's joins and closed: a success leaves the joins and `exited`, closes the word; thread 0's buffer is empty) keep `PoolAt`. Still the site's: thread 0's other steps between its bump and its close (its own `drain`, the loads, the spin) by `poolInv_quiet`, from the site's code.
- **What `drain` writes** (`a11063ff67`, `Drain/Run.lean`, `Drain/Counter.lean`, `Atom.lean`, `Site/Generic.lean`; Main gave this worker those files for the change): `Hyp.claim` keeps every byte outside the claim's `Wc v w` (`StepA tb (F ∨ ¬ Wc v w)`, `site_claim` gives it); the counter's loads write nothing (`ctr_nowr`, from `tCtrRo`); the segment lemmas (`load_at` … `to_next`, `xstep`) take the set they keep explicitly; `Lift.step_upto` says the step taken is the thread's first since `m`. `drain_safe_foot` (`SafeFoot`): as `drain_safe`, and the thread's steps write only `WrAt`: its frame, the counter at its own `lock xadd`s (`XaddAt` at that step), the bytes `Wc v w` of the claims it made before (`FootOn`). `drain_safe` is its corollary, statement unchanged.
- **Pieces of the joint induction** (`62dfa0b8a4`, `Pool/Rely.lean`): `keep_other` (a move that is not thread `i`'s step keeps a set `K` on its view: the mover's step keeps `K` on its own view, the mover's buffer names no byte of `K` when it flushes, and `i`'s own flush keeps `K`), `BufIn` / `bufIn_next` (the buffer clause along a run), `bufIn_foot` (in `drain`, a thread's buffer names only what it named at the entry or `WrAt` of a step since).

- **The library-memory merge** (a-thstart `62fa3e4f77`, held for Cody's review of its trusted part): a step changes memory only on the bytes the library keeps in the thread's view (`step_bufs`), so a quiet step leaves the words only when they are no library bytes: `WordsOff r p i` (`Pool/Run.lean`, OPEN internal premise like `JoinsBounded`: the pool is the program's memory, from the site's layout) is threaded through `joinedH_stays`, `poolInv_worker`, `worker_keepOn`, `worker_step`, `poolInv_run_workers` (all workers), `WorkerHyp.lw`, `others_move` and the windows; `repl_worker_drain` takes `hlw` and `hlm` (the job, its stack and the counter hold no library byte at the entry, `relyR`'s new conjunct); `keep_other` takes `hlib` (the kept bytes are no library bytes on the mover's view).

## Step 2, seventh part (worker `ThreadPool6`; each module built alone, then all of `Runtime/Threads` together, not `all`)

**Done:**
- **The library's streaming stores** (Main's decision (a); `059c362427`, landed as main `24fa7a4ee316`):
  `Design/Fence.lean` (imports only `Bridge…Runtime.Machine`): `InstrAt`, `NtStore`, `SFence`, `MFence`, `Locked`,
  `FlushAt` moved there, `FenceAt`, and `NtFenced exe tr` (every streaming store of a call's run is followed by a
  fence before its return), the form lane B's glibc theorems conclude. `LibCalls.fenced`; `MemCalls` asks it of the
  memory functions (OBLIGATION, lane B), `OthersFenced` of the others (the scan). A fenced call's streaming entries
  are `⟨[(a, v)], true, true⟩`; `Ent.Pass` lets nothing pass a `fence` entry, which still passes older entries
  (`fenced_passes`, `fenced_holds`). RESIDUAL, agreed by Main as a proof obligation on the claims: a fenced call's
  streaming entry may still pass an OLDER own plain entry on the same byte (a claim's plain store, then `memcpy` to
  the same byte), which changes the own view; that is `site_keeps`' `hself`.
- **What `drain` reads** (`0a38a36799`): `AtomAt`/`StepA` take a read set `Rd` (`Reads` only within it);
  `Lift.step_upto`/`run_upto` collect `ReadOn`; `one_ctr` names the counter's bytes (`OneSpan`); `DRd` (`Kd` and the
  counter) for `drain`'s own steps; `Hyp` gains `Rdc` (the claims' read set; `siteRd` at a site: `R`, the claim's
  bytes, the stack); `drain_safe_rd` concludes `SafeRd` (`SafeFoot` and `RdOn`: reads within `RdAt`);
  `drain_safe_foot` is its corollary, statement unchanged; `site_drain_rd`.
- **The joint rely** (`da37728712`, `Pool/Joint.lean`, `Pool/JointSite.lean`): `FootAt` (writes, reads, buffer at a
  move), `keep_feet`, `noRead_feet`, `foot_in_drain`, the induction over time `joint` / `feet_all` (a thread's
  footprint at `m` needs its rely only before `m`; the mover's own flush at `m` is `hB`'s own case). At a site:
  `DispLay` (each thread's stack apart from every other's `KR`, the counter and the claim bytes apart from every
  `KR`, claims on disjoint task ranges apart), `KC` (`KR` and the bytes of the claims made before), `CtrUp`,
  `xadd_disjoint`, `wrAt_apart`, `rdAt_apart`, `site_keeps` (`KC` kept at every move of every thread in `drain`,
  every thread within its footprint), `site_noRead` (`hnr`), `relyR_of_keeps` / `relyC_of_keeps` (`hsite`, `hoth`,
  `hkeepC` from `KC` kept and `RelyRest`).

**Left, in order:**
1. **Instantiate `site_keeps` at `replicate`'s site** and feed `repl_worker_drain`: `In j m` = worker `j` in
   `drain` (`WPos`'s "in `drain` since `n`", or thread 0 in its own `drain`); `hA` from `site_drain_rd` +
   `foot_in_drain` with `KeepOn` from `relyR_of_keeps` (needs `RelyRest` along the window); the premises still open:
   `DispLay` from the replicate layout (`taskRegions`' disjointness gives `wTasks`); `CtrUp` (the counter written
   only by `lock xadd`s, which drain, and bounded: `hroom`); `RelyRest` (mapping kept: no write unmaps; `Lm`: the
   library keeps no job/stack/counter byte); `hB0` (a worker's buffer at `drain`'s entry: its loop frame only);
   `hC`/`hCo`/`hCr`: thread 0's site code between bump and close and the workers' loop places (`wseg`: loop frame
   only; parking and start: item 4), their write and read sets apart from every `KC`/`siteW`; `hself` (the claims'
   own-flush obligation above). Plan for ThreadStart2's StartCalls (decision (c), pending): a late starter's
   library calls may write unmapped bytes and `free` writes the start block, so its `Wo` must be apart from `KC`
   and `Keep`'s `F` must exclude unmapped bytes and the start blocks.
2. **`WordsOff`** (open, internal): needs the pool's words never library bytes on any view: the pool block stays
   allocated (no `free` of it, so `Gives`/`mem_frame` keep it out of `Call.mem`), not derivable from the layout alone.
3. **`JoinsBounded`**, as below.
4. **The parking path 69-188 and the start 0-54**, discharging `WorkerHyp.off`/`.stop`, with write and read sets
   for item 1's `hC`.

**Left from the sixth part (kept for its detail):**
1. **The rely among the dispatch's threads**, at `replicate`'s site: `repl_worker_drain`'s `hsite`, `hoth`, `hkeepC`, `hnr`. The induction over time (as `PoolAt`'s): at each moment every dispatch thread in `drain` has `SafeFoot` up to it, so (`keep_other`, `bufIn_foot`) a move changes a thread's view only at bytes of the mover's `WrAt`. What is still needed:
   - a dispatch layout across threads: each thread's frame and stack (`Own`) apart from every other thread's `KR` and claim bytes; the task regions of disjoint task ranges apart (a `Shape` field: `W (clOf v w _)` and `W (clOf v' w' _)` apart when `[v, w)` and `[v', w')` are, for `replicate` from `taskRegions`); then `WrAt` of `j` is apart from `KR` of `i` and, by `XaddAt.apart`, from `i`'s claim's bytes;
   - the counter: `WrAt` names it at a thread's own `lock xadd` only (a draining step, so no entry), there it rises (no wrap: `hroom` and the tiling bound it); `relyR`'s `ctr` clause from that;
   - `relyR`'s mapping clause (`J` and `Own` mapped stay mapped): a write never unmaps a byte (`Mem.storeInt` keeps `isSome`), a flush lands `some` bytes;
   - **a thread's own flushes**: a streaming entry may pass an older one on the same byte (`Ent.Pass`), so an own flush can change the thread's view (`keep_other`'s `hself`). `memcpy`'s streaming stores and a later plain store to the same byte of the claim would break `relyC`'s agreement on the claim's bytes: needs a fact on the library's entries (an `sfence` before `memcpy` returns, `fence_holds`) or `relyC` weakened to the bytes no own entry is pending on;
   - `hnr` (no other thread reads `siteW v w`): `drain_safe_foot` gives writes, not reads; the claims' read set is `R ∪ W (own claim) ∪ Own` (`ClaimRunIn`'s `Rd`), so a `ReadOn` conclusion like `FootOn` is needed (from `AtomAt`/`Reads` at each step);
   - workers outside `drain` (the loop: `wseg` within `RW`, writing only the loop frame; the parking path and the start: item 4) and thread 0 outside its `drain` (the site's code: the job's words, its stack, the bump, the close, the spin) as movers: their write sets, apart from every `KR`.
2. **`JoinsBounded`** (OPEN, internal). The argument, per window (the entry word's `0` landed .. the close), per worker: each successful join is on a generation value `g` in R12 read before it; after it (`movq %r12, %r13` at 205, or 190 after a failed one) the worker joins again only on a value it read that differs from R13, and the generation only grows, so the values of its joins strictly increase; every join after the first in the window is on a value read in the window, `G` or `G + 1` (one bump per opening), so at most three joins per worker per window, and the entry word, which counts the window's joins (only joins change it while open), is at most `3 (T - 1)`. Needed: R12/R13 at the leaves of the walks (`Pool/Segs.lean`'s leaves give them symbolically), across `drain` (callee-saved, `EndedT`), and across the parking path (an extension of `WorkerHyp.off`: back at 66 with R13 restored from `64(%rsp)`, at 195 with R12 ≠ R13); the site's premise that only thread 0 bumps the generation, once per opening, after the entry word's `0` lands (the `lock incq` drains the buffer); and that thread 0 changes the entry word only by its close while it is open.
3. **The parking path 69-188 and the start 0-54 walked**, discharging `WorkerHyp.off`, with the write sets item 1 needs.

## Step 2, eighth part (worker `ThreadPool7`; all of `Runtime/Threads` built together, not `all`)

**Done:**
- **Same-byte order** (main `625dabe6a2`, trusted, approved): `Ent.Pass` only between entries with no common byte
  (a core's own stores to one byte land in program order, streaming or not; Ex86 for Intel, APM vol. 2 for AMD).
- **`hself` is gone** (`Pool/Self.lean`): a thread's own flush leaves its whole view (`flush_self`, `self_keeps`),
  from `GroupOk` (one value per byte in each group: a library call's entries name distinct bytes, an instruction's
  carry the memory it ended with; `moves_groupOk`) kept along the run (`bufsOk_run`) from the start (`bufsOk_nil`:
  empty buffers). `keep_feet`, `site_keeps` take `BufsOk (r.s 0)`.
- **The dispatch together** (`Pool/JointSite.lean`, `Pool/Dispatch.lean`): `site_keeps` gives each thread its rely
  over its keep window (`Kp`: from its entry to the window's end, past its `drain`), the rely now `KC` kept and
  `NoRd` (no other thread reads what its claims may write, `SW`), so `drain`'s `hnr` comes from the induction too;
  `hCr` asks threads out of `drain` to read apart from `SW`. `SiteEntry`, `entry_rd` (`site_drain_rd` from `KC`,
  `NoRd`, `RelyRest`), `rd_foot` (a thread not yet `Ended` is within its footprint), `site_dispatch`: every thread
  of a dispatch `SafeRd` up to every `M` of the window, every thread within its footprint at every move. `hA` is
  discharged.
- **The port to the library state** (Main's decision): a-thstart's rewrite (`Sys.lib`, `LibCalls G`, `Lg`) with
  a-threads' read sets (`AtomAt`/`StepA`'s `Rd`). `atom_step` gets `Atomic`'s clause (b) on the library's own bytes
  from `StepAt`'s library branch. The sites' `relyR`/`relyC` lost their library conjunct; `siteLg` (the library owns
  no byte of the job or the thread's stack) is the sites' `Lg`, and `hg` (every library state of the run in it) a
  premise; the loop's steps take `Lg := True`. `WordsOff`: the words owned by no library state of the run.

**Left, in order** (all internal premises, none in an end statement):
1. At `replicate`'s site, instantiate `site_dispatch` (`repl_shape`, `repl_run` per thread) and feed
   `repl_worker_drain`; the premises still open there:
   - `CtrUp` (counter not falling, no wrap). Plan: `XaddAt` gains `drained` (the buffer is empty after the
     `lock xadd`, a draining step; from `xadd_mem`/`step_drains`), so no buffer ever names the counter (`BufIn`
     refined as `bufIn_foot`); movers write it only at their own `lock xadd` (`WrAt`) or not at all (`Wo` apart);
     the room needs a bound on the counter: each thread takes at most one batch (≤ 4096) past `job.tasks` in its
     `drain` (after a `lock xadd` with `v ≥ tasks` `drain` ends; state it in `FootOn`'s counter clause), and a new
     layout premise `job.tasks + T * 4096 < 2^64`.
   - `RelyRest` (counter mapped and not falling on the view; `J` and the stack staying mapped): the counter part is
     `CtrUp` on the view (no buffer names it); the mapping part needs that no entry unmaps a byte of `J` or a stack
     (the claims' writes keep `J` mapped; an entry's `none` only from a library call on its own bytes).
   - `hB0` (a worker's buffer at `drain`'s entry: its loop frame only): `WPos.into`'s steps with `F := ¬ wframe`
     (`wseg` allows it) after the join emptied the buffer; thread 0's is empty after its close; then `DispLay`
     gains the loop frames apart from every `KC`.
   - `hC`, `hCo`, `hCr`, `hlib`: items 2 and 5 of the seventh part; `hlib` is now `KC` owned by no library state
     (`siteLg`-like, from `hg`).
2. `WordsOff` from the pool's block never owned by the library (static `OnceLock<Pool>`, never dropped).
3. `JoinsBounded`, 4. the walks 0-54 and 69-188 (`WorkerHyp.off`/`.stop`): as in the seventh part.

## Step 2, ninth part (worker `ThreadPool8`, branch `a-threads3`; all of `Runtime/Threads` built together, not `all`)

**Done:**
- **`CtrUp` discharged** (`95f618501f`): `site_keeps`/`site_dispatch` prove it, it is no premise any more.
  - `XaddAt` gains `pre`/`post` (a `lock xadd` drains: empty buffer before and after) and `batch` (1 to 4096);
    `XaddAt.not_quiet`: a step keeping the counter is no `lock xadd`.
  - `Hyp.wcCtr` (a claim writes no counter byte; `site_hyp` proves it from `Shape.wJ` and `SiteLay`); `SafeRd`
    gains `XOn` (`drain_safe_rd`: of a thread's `lock xadd`s only the last may start past the tasks; `NoX`, `XU`).
  - `bufIn_foot`/`foot_in_drain` take `hc` (the counter written only at a `lock xadd`): no buffer names the counter;
    `WrD` is exact on the counter at the current step (`wrAt_ctr`).
  - `Pool/Counter.lean`: `CtrUp` (moved), `ctr_move`, `overAt`, `ctr_bound`, `ctrUp_of`: the counter stays below
    `tasks + 4096 (1 + k)`, `k` the threads that ran it past the tasks (at most `T`).
  - `Joint.lean`: `feet_upto` (the induction with a fact `Gm` of the moves before each moment; `joint`/`feet_all`
    gone); `site_keeps` derives `CtrUp` inside it.
  - New internal premises: `hc0` (the counter at most `job.tasks` at the window's start; thread 0's site code stores
    0 before the opening), `hroom : job.tasks + 4096 (T + 2) ≤ 2^64` (replaces `job.tasks + 4096 ≤ 2^64`; true of
    the real sites: `T` is the topology's thread count and the tasks are far below `2^63`, to be checked against
    `replicate`'s `ntask` bound when the row is stated), `hDT` (dispatch threads below `T`), `hBc` (entry buffers
    apart from the counter), `hCc` (writes out of `drain` apart from the counter).
- **`hlib` discharged** (`c3182b291c`): `site_dispatch` takes one premise `hlo` (the library owns no byte of
  `DispB`: job, claims, counter, each thread's `KR`) instead of `hg`, `hlb`, `hlc`.
- **The library may take bytes** (Main's decision, commit below): `Lift.StepAt`'s library clause drops the own-iff;
  the call keeps `F ∨ (own g ∧ own g')` and takes nothing from the library (`own g ⊆ own g'`: `free` and the start's
  calls; an allocation, which gives bytes out, is NOT covered yet: `Step.exec`'s `gives` would need the other
  buffers off those bytes, a premise of `run_step` to be designed); `R` does not look at the library's bytes after
  the call (a new conjunct, `Lg g'`). `can_step_buf`/`can_step`/`run_step`/`prefix_step`/`step_upto` conclude the
  end with the view as memory (`EndIn` on `⟨{l.data with dmem := view}, l.pc⟩`; the view is the end's memory at an
  instruction, `split_get`), given `Lg` of the state after. `siteLg` now covers `J`, `KR` and the counter;
  `stepAt_mem`/`eventually_runStepIn` take `hRo`, `site_claim` proves it for `relyC`.

**Left, in order** (all internal premises):
1. At `replicate`'s site: `RelyRest` (counter part: from `CtrUp` and no buffer naming the counter, needs the mover's
   footprint at the same move, so inside `feet_upto`'s `hB`; mapping part: no entry unmaps `J`/`Own`, which needs a
   fact on entries' `none` bytes), `hB0`/`hBc` (a worker's buffer at `drain`'s entry: its loop frame, from
   `WPos.into`), then the instance (`repl_shape`, `repl_run` per thread) feeding `WorkerHyp.drain`.
2. `hC`/`hCo`/`hCr`/`hCc`; 3. `WordsOff` (from `hlo`-like premise on the pool block); 4. `JoinsBounded`; 5. the walks
   0-54 and 69-188.

## Step 2, tenth part (worker `ThreadPool9`, branch `a-threads3`; all of `Runtime/Threads` built together, not `all`)

**Done:**
- **Allocation steps** (`5fa6b9f51a`, Main's decision from the plan owner): `Lift.StepAt`'s library clause asks for an
  end that takes no byte from the library (`∃ g' st', own g ⊆ own g' ∧ ∀ Q, call Q → Q g' st'`): `free`'s end, an
  allocation's failure end (each of `malloc`, `calloc`, `realloc`, `posix_memalign` has one, RAX `0` / EAX `≠ 0` with
  `g' = g`, reachable whenever its precondition holds; the witness's `retG`/`retSt` is one). `can_step_buf` builds
  `Step.exec`'s guard from it, so a thread at an allocation is always enabled: no `run_step` premise, `Ends`' safety
  clause unchanged. The other ends may take bytes, none of `F`.
- **Library bytes may change** (`c17fc09ac1`, Main's decision): the clause's ends keep `F` only outside the library's
  bytes before and after (`LibCallAt`'s frame). `can_step_buf`/`can_step` and `Lift.QuietAt` keep `F` outside the
  bytes the library owns after the step; users needing `F` in full take it from the library owning none of it
  (`WordsOff`, `Hyp.lgCtr` from `siteLg`, `keep_feet`'s `hlib`, `XaddAt.not_quiet`'s `hlc`).
- **`RelyRest` inside `site_keeps`** (`70bc6eea35`): the counter stays mapped and does not fall on a dispatch
  thread's view (no buffer names it: `ctr_off`; mapped from the window's start: `ctr_mapped`, premise `hm0`; `CtrUp`
  up to the move with the mover's footprint: `site_keeps`' `hG` needs only each mover's footprint); the stack stays
  mapped (kept in `KC`); the job stays mapped: `SomeOn r J m` (no buffered entry writes `none` to a job byte, memory
  holds each), internal premise `hJs`. `site_dispatch` dropped `hrest`.
- **A worker's buffer at `drain`'s entry** (`519cfda341`): `WPos.into`/`.drain` carry `BufIn r i _ (InRange (wframe
  sp) 80)` (the join drains, `direct_empty`; the steps into `drain` write only the loop frame, `wsegW`);
  `WorkerHyp.drain` receives it, and is asked only before `drain` has ended. `kc_apart` gives `hB0` from the loop
  frames apart from the other threads' `KR` and the claims' bytes (a layout fact); `hBc` likewise.
- **`replicate`'s instance** (`519cfda341`, `Pool/SiteRepl.lean`): `repl_worker_drain_disp` (`site_dispatch` with
  `repl_shape`, `repl_run` per thread's cell) feeds `WorkerHyp.drain` by `drain_of_window` (`Pool/Dispatch.lean`:
  `SafeRd` up to the window's end `b` gives `SafeAt` up to every `M` before which `drain` has not ended, given
  `hend`: the worker's `drain` ends before `b`). `repl_room`: `tasks + 4096 (T + 2) ≤ 2^64` holds at `replicate`'s
  site for `T ≤ 2^48` (`tasks = chunks · replicas ≤ replicas · msg_len`, the window's words, `< 2^61` by `winNw`).
- **The library owns no live block and no image byte** (`57323a7ea3`, trusted, approved by the plan owner, option
  (b)): `AllocCalls rt A C B K Img` (`Img` the program's image, loaded segments and `.bss`, a parameter the row
  instantiates from the checked ELF) says that in a state in order no byte of a live block and none of `Img` is the
  library's; the witness keeps live blocks apart and off its owned bytes (`WLib.disj`, `.bo`). `ownOff_of`,
  `wordsOff_of_live` derive `WordsOff`; `site_dispatch` takes `hlive` (each dispatch byte a live block, image, or a
  thread's own: `OwnApart`), `hAC`, `hok` instead of `hlo`. The image is FIXED in every end statement and row as
  `HostImage` (`Design/X64.lean`: the bytes of each directive of `Host.exe` at its address for its size, never
  larger than the loaded image); the parameter stays only inside lemmas.
  FOLLOW-UP (no work yet): `HostImage` becomes the checked layout's loaded segments, `.bss` included: lane B's
  `NativeRustc.Binary.Elf64.File.loadSegments : File → List Phdr` (`formal/Bridge/Elf/Binary/Elf64.lean:673`), a
  segment covering `[p.pVaddr, p.pVaddr + p.pMemsz)`, `f` the certificate's `Cert.file`:
  `ImgElf f a := ∃ p ∈ f.loadSegments, p.pVaddr ≤ a ∧ a < p.pVaddr + p.pMemsz`. CAUTION: the layout has load base 0
  (`LIMITATIONS`' load-base row) while the runs load at a PIE base (`0x5555555xxxxx`): shift by the same base the
  Host's labels use; do not round to pages (smaller is safe).

**Left, in order** (all internal premises, none in an end statement):
1. What `WordsOff`/`hlive` now rest on: the pool block live in every state (leaked, never freed), the job's window
   live through the dispatch, `ok` along the run (`ok_keep` gives it for every call, `Spawn` does not), and
   `WorkerHyp.lw` to be given by `wordsOff_of_live`.
2. The window's premises at `replicate`'s site: `hend` (from `joined_blocks_run`: thread 0's wait ends only when
   every joined worker exited, and the window ends at the next opening), `hJs`, `hm0`, `hc0`, the layout
   (`DispLay`, the loop frames apart for `hB0`/`hBc`), and thread 0's entry buffer (its site code after the bump).
3. `hC`/`hCo`/`hCr`/`hCc`: thread 0's site code between bump and close (not walked); the workers out of `drain`:
   extend `WPos`'s `BufIn` (loop frame) to `free`/`load`/`join`/`ret` and read the footprint off each place (loop
   frame, the pool's words at the loads, the join, the exit); `off`/`stop` need item 5. Also owed to PoolOff's
   `worker_off`: its premise `hpark` (`ParkAt`, `Pool/Park.lean`) at 69: RSP, R14, RBX (`syscall`), RBP
   (`__errno_location`), R13 = the word at `64(%rsp)`, the frame words `16`/`48`/`56(%rsp)`, carried through `WPos`
   (walks keep them; `drain` keeps the callee-saved by `EndedT`, the loop frame by `W.frame` and its footprint).
   The same fact is owed to PoolJoins' `joinsBounded_of` (a-pooljoins `956ced7839`, `Pool/Joins.lean`): `∀ n₀` at
   69, `(∀ m' ≤ n₀, PoolAt r p T m') → ParkAt … n₀`; its other premises are `T < 2^32`, `GenSite r p` (the sites'),
   and `ParkBack` (PoolOff's `park_back_r13` with `ParkAt`).
4. `JoinsBounded`: as in the eighth part; needs R12/R13 across `drain` (callee-saved, `EndedT`) and the parking path.
   The loop's shape (asm 233734-234067): R13 `0` before the first load (`xorl %r13d, %r13d`); every load of the
   generation is `movq (%r14), %r12; cmpq %r13, %r12`, and only `jne` reaches the entry word's load and the join
   (`.LBB576_40`); after the exit (`lock incq 384`) and after a closed entry word (`js .LBB576_8`) comes
   `movq %r12, %r13`, so a worker joins again only on a generation value it has not joined on; the spin stores R13
   to `64(%rsp)` before the parking path. Each window's joins per worker: at most one per generation value read.
   DONE by worker `PoolJoins` (a-pooljoins `956ced7839`, `Pool/Joins.lean`, to land): `joinsBounded_of` proves
   `JoinsBounded r p T` (at most four joins per worker per opening, `4 (T - 1)`; `gen_moves_between`) from
   `T < 2^32`, `poolInv_run_loop`'s context, `GenSite r p` (OPEN, the sites': between two moves of the generation the
   entry word was closed; thread 0 changes the entry word only to a closed value; an entry word open at the start is
   `0`) and `∀ i, ParkBack k r p T i` (OPEN: PoolOff's theorem given `ParkAt`, which is owed here, item 3). Left:
   wire it into `poolInv_run_loop`'s `hjb` in a module importing `Pool/Joins.lean` (Joins imports Position).
5. SPLIT OFF to worker `PoolOff` (worktree `a-pooloff`, `Pool/Park.lean`, `Pool/Off.lean`): `worker_off` from the
   start's `StartSafeAt` and the parking path. `worker_stop` (`WorkerHyp.stop`) stays OPEN here: after a caught panic
   the worker runs std's panic and unwind code back through `drain`'s landing pads, not walked (or weaken
   `poolInv_run_loop` to hold up to the first stop). The walks 0-54 (ThreadStart's `Start/Walks.lean` has 0..51)
   and 69-188 (the parking path: `Arc` refcounts at asm listing lines 102/105/108, `drop_slow` 113, `ThreadId` 142,
   `Thread::new` 150, `pthread_setspecific` 157/208, the parker's `cmpxchgl` 176, the futex `syscall` 195/198,
   `lazy_init` 204) for `WorkerHyp.off`.

## Step 2, eleventh part (worker `ThreadPool10`, branch `a-threads3`; the changed modules built, not `all`)

**Done:**
- **Up to the first stop** (`31195fb0a4`, Main's decision: std's unwind code is not walked): `WorkerHyp.stop` is
  gone; `poolInv_run_loop` concludes `PoolAt r p T M` for every `M` with `NoStopBefore r T M` (no worker at a stop
  entry before `M`); `WorkerHyp.off` asks both its clauses only while the worker has not stood at a stop entry since
  `n₀` (agreed with PoolOff); `inv_upto`, `poolInv_upto`, `poolInv_run_workers` take a bound.
  END SHAPES: `DrainEnds` is `Ends … AbortStop AbortStop …`: a panic's stop entry is NO end (its doc: a job whose
  claims can panic does not meet it), an abort is. So the weakening does not weaken `DrainEnds`, but its proof now
  needs (a) that no worker reaches a non-abort stop entry (from the claims: `StopsOk` with every stop an
  `AbortStop`; `drain` itself), and (b) `Ends`' safety clause in the states AFTER a worker's abort stop, where the
  pool's invariant is no longer claimed: the other threads' `drain` relies use `PoolAt`. (b) is open: walk the abort
  paths (`handle_alloc_error` → `__rust_alloc_error_handler` → `abort`, no pool pointer), or restrict `Ends`' safety
  to states before the first stop (a trusted change, Main's call). No row states the pool line yet.
- **`hend`** (`96fcc4193f`): `not_joined_of_wait` (where a site's wait has ended, `exited` = the entry word's joins,
  no worker is joined), `ended_before` (a worker's `drain` entered joined, `SafeRd` up to `b` with `F` the words, not
  joined at `b`: it ended before `b`); `repl_worker_drain_disp` takes `F i = WordByte p`, `JoinedH` at the entry,
  `WordsOff`, and the wait's end at `b` (`PoolAt` and `exited = joins entry`) instead of `hend`. So the window's end
  `b` is the moment thread 0's spin (site asm 124-128) reads `exited` equal to the joins.
- **The library's state along a run** (`b9ba764695`, `Pool/Live.lean`): `lib_run` (a fact of `Sys.lib` holds along a
  run when every library call and every spawn keep it: instructions, flushes, sleeps leave the state),
  `ok_run` (`ok_keep`; a spawn's `ok` a premise: `Spawn`'s contract says nothing of it), `alloc_keeps` (an allocator
  call keeps every live block but the one `free`/`realloc` takes), `block_run`, `wordsOff_of_block` (gives
  `WorkerHyp.lw`).

**What part (4) of the tenth part now rests on** (internal premises, none in an end statement): the pool block live
at the run's start (`Box::leak` before the first opening); `block_run`'s `hnf`: no `free`/`realloc` with the pool's
block as RDI in the run — NOT provable from walked code: any thread's code may call `free`, so it needs a whole-program
fact (the pointer is held only by `POOL` and the workers' closures; the program frees only blocks it owns as `Box`,
`Vec`, `Arc`); `hnh`: library calls off the allocator keep live blocks (`MemCalls`/`TlsCalls`/`ErrnoCalls` leave
`g`; `StartCalls`' contracts and `OthersFenced` do not say: a trusted clause or a premise); `hsp`: `Spawn` keeps live
blocks and `ok` (its contract does not say).

**Left, in order** (all internal premises):
1. `hC`/`hCo`/`hCr`/`hCc` (in part):
   - thread 0 between its bump and its close, `replicate`'s site (asm from 249732, `SourceReplicate.code`, opening at
     directive 93, base R14): after `lock incq (%r14)` (98): `movabsq` R12, the wake loop over the workers' array
     (`584(%r14)` the count, `576(%r14)` the records of 24 bytes: flag at 40, state at 32, handle at 24; the parker
     `xchgl %eax, 40(%rsi)`, locked; `FUTEX_WAKE_PRIVATE` by `syscall` (202, 129, 1) through the GOT), then
     `callq drain` (110: its return address on thread 0's stack), `movq 256(%r14)`, the close loop (113-117), `bzhi`,
     the spin on `exited` (120-128). Writes: thread 0's stack (the call), the parker words (locked, so never
     buffered), the close (entry word, locked). Reads: the pool's words 0/256/384/576/584, the records, the parker
     words, the GOT. The array has a variable length: a loop walk (as `drain`'s claim loop), not a fixed region.
     The `syscall` wake is `Arch.wake` (no futex contract needed for a wake: `Step.wake`).
   - the workers out of `drain` (DONE in part, `690119a896` and the next commit, `Pool/Foot.lean`): `WPos` takes
     `Bo` (what the off paths leave buffered; premise `OffBuf`, trivial for every byte: `offBuf_all`, which
     `poolInv_run_loop` uses) and carries `BufIn r i m (wframe ∪ Bo)` at `free`/`load`/`join` (the join and the
     exit drain); `free`/`into` stand at `WA` steps (`StepA` within `RW`, reads and writes the loop frame; `wsegA`).
     `foot_seg` (segments) and `foot_load` (loads: `word_rd`, `reads_load`) give `FootAt`. LEFT: the join and the
     exit (locked: read set of `join201`/`exit205`, writes the entry word / `exited`), `WPos.ret` (between `drain`'s
     end and the exit the buffer still holds `drain`'s `WrD`: count the thread as in `drain` until its exit, or give
     `ret` `WrD` as `Wo`), a `wpos_foot` over all places, `OffBuf` from PoolOff's `off_foot`, and the `hC` assembly
     (with thread 0's part). None of a worker's loop bytes (frame, pool words) is in any `KC`/`SW` (layout).
   - `hpark` (owed to PoolOff's `worker_off`): RSP, R14, RBX, RBP, R13 = `64(%rsp)`, frame words 16/48/56 at 69,
     carried through `WPos` (walk leaves give them symbolically; `drain` keeps the callee-saved by `EndedT`).
2. The window's premises at `replicate`'s site: `hm0` (the counter mapped at `a`: as `hmapE`/`hmapX`, a premise on
   the pool's bytes); `hc0`: NOT at the bump: between the entry word's `0` landing and the bump a worker may join
   and `lock xadd` the counter, so take `a` = the moment thread 0's `0` to the counter (128) lands (`Pool/Store.lean`
   tracks the stores to `exited`/entry the same way), where the counter is `0`; `hJs` (no entry unmaps a job byte);
   `DispLay` and the loop frames apart (`hB0`/`hBc`): the replicate layout; thread 0's buffer at its `drain` entry:
   empty after the bump (locked), then only the call's return address (the wake loop's stores are locked).
3. `JoinsBounded` (PoolJoins), `WorkerHyp.off` (PoolOff).

## Step 2, twelfth part (worker `ThreadPool11`, branch `a-threads3`; all of `Runtime/Threads` built, not `all`)

**Done:**
- **`Ends` before the first stop** (`72d11bbaff`, `413969df51`, trusted, approved by the plan owner, on main):
  `Design/Run.lean`'s `Ends` takes two named stop sets `Abort Panic`; its safety clause ranges over `ReachPre A
  (Abort ∨ Panic) S0` (reachable through states with no thread at a stop entry, `NoStop`; the last state may be the
  first stop) and ends in `step ∨ Abort ∨ Panic`; after a stop entry nothing is said of any thread. The end clause is
  unchanged: `Out` with `Q`, or a thread at `Abort` (a panic is no end there). `Design/X64.lean`: `PanicStop` (`AtStop`
  and not `AbortStop`; C `abort` lies in it on purpose), `DrainEnds` passes `AbortStop PanicStop`.
- **`Pool/Joins.lean` against the new `WorkerHyp`** (`3713da7d5c`, on main; the file is now this line's): its lemmas take
  "no worker stood at a stop entry up to the moment"; `JoinsBounded` asks the bound only there (`worker_step`,
  `poolInv_run_workers` carry it, `poolInv_run_loop` gives it from `NoStopBefore`); `poolInv_run_gen` is
  `poolInv_run_loop` with `joinsBounded_of` (no `hjb`; `GenSite`, `ParkBack`, `T < 2^32` stay). `JoinsBounded`'s text
  already said `4 (T − 1)`.
- **Footprints** (`Pool/Foot.lean`, `Pool/Site0.lean`, this part's last commit): `foot_in` (a thread whose own state
  on its view steps within `Rd`/`Wr` by `step1In`, at no library place, is within `FootAt … Wo Rd`: `stepA_of_acc`
  with the rely `Ag Rd Wr`); `join_in`/`exit_in` (the join at 201 and the exit at 205 read and write only their word)
  and `foot_join`/`foot_exit`; `foot_open` (thread 0 in a state of `QuietOpen`'s `J` on its view, not at `drain`'s entry
  nor at a library place: reads `OpenRd`, writes `OpenWr`) and `foot_wait` (in `QuietWait`'s `I`, not at `out`: reads
  its slots and `Counts`, writes the entry word). Every site's `DispatchAt` carries both (`.opened`, `.quiet`), so this
  is generic over the sites. `land_zero`/`ctr_window_start`: at `a + 1`, after a move that applies an `IsZ` entry of the
  counter, `hc0` and `hm0` hold.

**Left, in order** (internal premises, none in an end statement):
1. `hC` for thread 0 (`site_dispatch`):
   - the futex wake: DONE (`foot_wake`, `Pool/Site0.lean`; premise: no `Spawn` at `syscall`).
   - thread 0's position through `[a, b)`: before the opening's store to the entry word (the store to `exited`
     pending; its buffer only the counter's and `exited`'s zero entries); then `QuietOpen`'s `J` on its view (its own
     steps keep it: the post of `step1In`, with the rely `Eq` as at the workers' loads; the others' moves keep it by
     `QuietOpen.others` given `OthersOpen` of its view before and after, from the others' footprints off its `keep`
     bytes, the pool's bytes staying mapped, and `Woken`, the workers' array entries, which the workers' start code
     writes: the Start line), its buffer the opening's stores to `exited` and the entry word until the bump drains it,
     then `priv` and the return slot; `drain` (`InD`); from `drain`'s return `QuietWait`'s `I` (its `enter` clause) up
     to `out` (`b`), its buffer holding `drain`'s `WrD` until the close (`lock cmpxchgq`) drains it: extend `InD` to
     that moment, or give thread 0 `WrD` in its `Wo` there (as `WPos.ret` below).
   - `hCo`/`hCr`/`hCc` for thread 0: its writes (`OpenWr`, the entry word, the futex's, the buffered opening stores)
     apart from each worker's `KC` and the counter, its reads (`OpenRd`, slots, `Counts`, `futexRd`, the call's stack)
     apart from each `SW`: the pool's words 0/256/384/576/584, the workers' array, the parker words and the GOT apart
     from the job's bytes, the claims' bytes and the threads' stacks (layout, site obligations).
2. The workers: `WPos.ret` (between `drain`'s end and the exit the buffer still holds `drain`'s `WrD`), `wpos_foot`
   over all places (`foot_seg`, `foot_load`, `foot_join`, `foot_exit`, the paths not walked by `OffBuf` from PoolOff's
   `off_foot`), the `hC` assembly.
3. PoolJoins' obligation on this side: `∀ n₀` at 69, `(∀ m' ≤ n₀, PoolAt r p T m') → ParkAt …` at `n₀` (`Pool/Off.lean`,
   PoolOff, not on main yet), from `WPos`: `WPos` carries no registers; the cuts to 69 (`spin64`, `spin66`) give RSP and
   R14 (`WReg`), the rest (RBX `syscall`, RBP `__errno_location`, R13 = `64(%rsp)`, the frame words 16/48/56, DF clear)
   are the loop's entry values, from the start (`StartOff`), kept by the walks, by `drain` (`EndedT`, callee-saved)
   and, for the frame, by `W.frame`: add them to `WPos`'s places (a `WRegs` beside `WReg`), then `ParkBack` from
   PoolOff's `park_back_r13`.
4. Site and setup obligations: `GenSite r p` (`once`, `entry0`, `start`); `hsite` (thread 0 keeps `PoolAt`); the
   flush at `a` landing thread 0's `IsZ` store to the counter (then `ctr_window_start` gives `hc0`, `hm0`); `hJs` (no
   entry unmaps a job byte); `DispLay`; the loop frames apart (`hB0`, `hBc`); thread 0's buffer at `drain`'s entry
   (empty after the bump, then the call's return address); `T < 2^32`.
5. The row's obligations (Main): the pool block is never freed (`block_run`'s `hnf`); library calls keep live blocks
   (`hnh`; true by C's contract, may become a clause like own-monotone); `Spawn` keeps live blocks and `ok`.

## Step 2, thirteenth part (worker `ThreadPool12`, branch `a-threads3`; the changed modules built, not `all`)

**Done:**
- **The joint rely in the window** (`6e33a0fa9d`, then `155c9f1b02`, `cf1314b64f`): `site_keeps`/`site_dispatch`/
  `repl_worker_drain_disp` ask `hC`, `hCo`-side `hCc` only at the moves of `[a, b)` (before `a` thread 0 stores the
  counter); a thread out of `drain` may name `WrE` (what its `drain` left in its buffer) beside `Wo` once it entered
  `drain` in the window (`WrS`, `RdS` the footprints; `hB0` over `KpD`, both threads); a phase `Q` (the dispatcher
  at its site's code) joins the induction with a rely `Rq` of its own (`hAq`, `hBq`); `feet_upto` passes the
  footprints before a move to `hA` and `hC`, so `hAq`/`hC` get every thread's footprint before `m`.
- **Thread 0 through the window** (`a043e129d9` `Pool/Pos0.lean`, `155c9f1b02` `Pool/Site0Run.lean`): `own_step`;
  `OpenPos`/`open_next`/`open_start`/`open_upto` (in `QuietOpen`'s `J` on its view, its buffer the opening's stores
  to `exited`/entry word and `OpenW`, under `OthersOpen`); `WaitPos`/`wait_next`/`wait_upto` (in `QuietWait`'s `I`,
  under `OthersWait`); `wrE_after`; `site0_q` = `site_dispatch`'s `hAq` for thread 0: `Q 0` is `[s, n 0) ∪ [e₀, b)`,
  `Rq 0` gives `OthersOpen`/`OthersWait` of its views, its buffer in the wait what its `drain` left (`WrE`). Premises
  left in `site0_q`: `hwake` (the futex wake's footprint and `OpenPos` after it: `foot_wake` gives the footprint;
  after the call `QuietOpen.quiet`'s fourth case gives `J` from `RetOf`, to be lifted as `own_step` with
  `FutexCalls`' post), `hI` (at `e₀` thread 0 in `I`: `QuietWait.enter` from `EndedT` and `drain`'s end facts),
  `hnd`/`hout` (no early `drain` entry / `out`: from `J`/`I` and the window's ends).
  `site0_apart` (`31dd2bac8c`): `hCo`/`hCr`/`hCc` for thread 0 from where its writes (`Z`) and reads (`Zr`) lie.
- **Workers** (`cf1314b64f`, `31dd2bac8c`, `Pool/WFoot.lean`): `ret_foot` (`WPos.ret`: at the exit, back from `drain`
  and no step since, reads/writes only `exited`, buffer `WrE`), `bufIn_still`, `wpos_foot` (the walked places,
  else `WLater`: `drain`, exit, stop, off).

**Left, in order:**
1. `hBq` for thread 0: `OthersOpen`/`OthersWait` of its view from the others' footprints (`WrS`): their writes off
   `OpenKeep`/its slots, the pool's bytes staying mapped, `Woken` (Start line: the workers' start code writes the
   array entries), entry word only by joins while open, `Waited` kept (`exited` only by exits).
2. The `hC` assembly at a site: workers by `wpos_foot`/`ret_foot`/`foot_exit`, a worker in `drain` out of the
   dispatch window (`WLater.drain` before `n i` is another dispatch's `drain`: needs the window covering it), the
   paths not walked (`OffBuf` and footprints from PoolOff's `off_foot`, Off.lean not on main).
3. `ParkAt` at 69 (PoolOff2's `Off.lean` a-pooloff `02618c7861`, final): `rspOf = sp`, R14 `p`, RBX `syscall`, RBP
   `__errno_location`, DF clear, words at `sp+16` (cura), `sp+56` (q56), `sp+64` = R13. From the loop's asm
   (233734-): between 55 and 210 the loop writes no RBX, RBP, no frame word at 16/56; `movq %r13, 64(%rsp)` at the
   spin's head (55) is the only write of 64; R13 changes only at `movq %r12, %r13` (after 191/207), before 55. So a
   `WRegs` (RBX, RBP, DF, words 16/56 on the view; at 56-69 `word(sp+64) = R13`) carried by `WPos`'s places: the
   walks' leaves (`Match.regs` with `.reg .rbx` etc., `Match.mem` for the words, `Match.df`), `drain` (`EndedT`,
   callee-saved; DF from `EndsAt`'s fourth clause, dropped by `Ended`: keep it; the frame words: `drain` writes below
   `sp - 8`, needs its footprint in `WPos.drain`), the others by `W.frame`. PoolOff2's back clause gives all of them
   at 66/195 (never 55). From the start: `StartOff`.
4. The rest of the twelfth part's items 4 and 5 stand.

## Step 2, fourteenth part (worker `ThreadPool13`, branch `a-threads3`; the changed modules built, not `all`)

**Done:**
- **The futex wake** (`301a5deb5d`, `Pool/Wake0.lean`): `open_wake` replaces `site0_q`'s `hwake`. At a place of the
  library thread 0 in `J` stands at the wake (`step1In_nocode`: where there is no instruction, the other cases would
  make `μ` smaller). Its move is the call's (`wake_succ`, from `FutexCalls`). After it, `J` holds in two steps: the
  sequential post gives it on the call's scratch writes (`putOn`), and `QuietOpen.others` gives it for the rest (the
  `errno` word and the library's bytes). New internal premises of `site0_q`: `hsps` (no `Spawn` at `syscall`),
  `hown` (no byte of `OpenKeep`, the pool, the array, the records or `sp + 8` is the library's), `hstk` (nor thread
  0's scratch stack), `herr` (the `errno` word is off `OpenKeep` and the array), and `hWk`/`hRk` (the wake's
  footprint lies in `Wo`/`Ro`). `OpenKeep` and `ORely` moved to `Wake0.lean`.
- **`hI`** (`87fbfc428b`, `wait_enter`): `QuietWait.enter` from `OpenPos` at `n 0` and `SiteEntry.thr`'s `At` at
  `⟨X 0, drain⟩` (the registers), and from `EndsAt (X 0)` at `e₀` (not a stop). `site0_q` now takes in place of
  `hI`: `hx`, `hxm` (X 0's RSP and RDI are `mc`'s), `hret` (`retOf (X 0) = retOf mc`), `hend`, `hslot`, `hcnt` and
  `hopen` (the slots, the counts and the entry word at `e₀`).
- **`hBq` for thread 0** (`87fbfc428b`, `site0_rely`): `OthersOpen`/`OthersWait` of its views, from the mover's
  footprint by `keep_feet`. The per-move premises left: `hwk` (`Woken`; Start line, `Start.once_mem` and
  `Start.once_buf` in `Start/Run.lean`, announced by `ThreadStart10`: the Once word goes to 0 only by the worker's
  `xchgl` after its handle store has drained, and no buffer entry names either word after that; the spawn gives
  `num = i` and `σ.thr i = tp`), `hent` (the entry word and `Waited`: joins and exits, the pool's balance), `hKo`,
  `hLo`, `hKw` and `hLw` (the apartness of `OpenKeep` and the slots from the mover's writes and from the library),
  and `hSo`/`hSw` (`SomeOn` for the pool's bytes and the counts, as `hJs`).
- **The `hC` assembly** (`31df838288`, `Pool/SiteC.lean`): `worker_hC` covers a worker out of `InD`, by the place it
  stands at (`WPos`):
  - at a walked place, `wpos_foot`, with the frame, `Bo`, the entry word and the pool's words in `Wo`/`Ro`;
  - at its exit, `ret_foot`, given `hret`: it came back from this dispatch's `drain` and took no step since;
  - in a `drain`, it is this dispatch's (`hdr`), so it is in `InD`;
  - at a stop entry, impossible (`hst`: none in the window);
  - on a path not walked, PoolOff's footprint (`hoff`).

  `site_hC` is `hC`: thread 0 out of `Q` (`h0C`, the moves of `[a, s)`) and each worker by its `WPos` (`hW`).
- **`ParkAt` at 69** (`e8fcc07fcc` and the next commit, `Pool/WRegs.lean`): `WRegs` (RBX, RBP, DF, the words at
  `sp + 16`/`sp + 56`), `parkAt_of` (`WReg 69` with `WRegs` and `word(sp + 64) = R13` is `ParkAt`), `wregs_drain`
  (`drain` keeps them, the two words given) and `wregs_back` (`WRegs` again where `ParkBackAt` comes back).

**Left, in order:**
1. `hnd`/`hout` of `site0_q`. `hnd` follows by choosing `n 0` as the first arrival at `drain` after `s`. `hout` does
   not follow from `I` alone: at a place of the library `step1In` holds of the state itself, so `I` does not exclude
   one. It needs a site fact (the wait code has no call, QuietWait's text), with `b` the first arrival at `out`.
2. `hwk` from `Start.once_mem` when it lands (`ThreadStart10` will say when), and `hent` from the pool's invariant
   (`Balance`, `poolInv_run`: while the entry word is closed there is no join, so there is no new exit).
3. `WRegs` in `WPos`. The walks' state `tW` (`Pool/Walks.lean`) names only RSP, so the leaves do not show RBX, RBP
   or the frame words. Name them in `tW` (RBX and RBP as symbols, the words at offsets 24 and 64 of region 0, which
   starts at `sp - 8`: `sp + 16` and `sp + 56`), check each leaf keeps them, and add `WRegs` (with
   `word(sp + 64) = R13`, offset 72, from 56 to 69) to
   `CutF`, `WAt` and `WPos.free`/`.load`/`.join`/`.into`/`.ret`. Carry them through `drain` with `wregs_drain` (the
   two words off `drain`'s footprint, which writes below `sp - 8`) and the paths not walked with `wregs_back`, and
   start them at `StartOff`. Then PoolJoins' `ParkAt` obligation at 69 is `parkAt_of` after `spin64`/`spin66`.
   `ParkBack` then comes from PoolOff's `park_back_r13` (a-pooloff `2853b5671e`, not on main yet): from `ParkHyp`,
   the thread at `n₀` running (from `WPos`) with its block `tb`, `ParkAt` there and `f.w64` its R13, `ParkBackAt` up
   to every `m` with no stop on `[n₀, m]` and no way back on `(n₀, m]`.
4. `OffBuf` and `hoff` from PoolOff's `off_foot` (not on main yet).
5. The rest of the twelfth part's items 4 and 5 stand.

## Step 2, fifteenth part (worker `ThreadPool14`, branch `a-threads3`; the changed modules built, not `all`)

**Done:**
- **`WRegs` through `WPos`; `ParkAt` at each parking** (`bf6789460e`): the walks' leaves show RBX, RBP, DF and the
  frame words at `sp + 16`/`sp + 56` (`Pool/SegsR.lean`: `regsOk`, `keep64`/`set64` for the word at `sp + 64` in the
  spin, by the kernel; `WRegs` and `W64` moved there). `CutF`, `JCut`, `DrainR` carry `WRegs`; `WPos` and `JPos` carry
  it at every place (at 63 also `W64`); `drain` keeps it (`EndedT` now has DF clear; new `WorkerHyp.drainW`: `drain`'s
  steps keep the two frame words); the join and the exit keep the frame (`join_frame`, `exit_frame`, `rw_locked`).
  `OffFrom k r p sp cura q56 Bo i n` is `ParkAt`'s facts at the parking and the buffer there within the frame and
  `Bo` (`offFrom_parkAt`). `WorkerHyp k r p sp cura q56 T i`: `off` takes `OffFrom … (fun _ ↦ True)`, its Back clause
  gives `WRegs` (and `W64` at 66). `ParkBack k r p sp cura q56 T i` takes `ParkAt`'s facts at the parking.
  `parkBack_of` (`Pool/WRegs.lean`, last commit) gives `ParkBack` from PoolOff's `park_back_r13` given `ParkHyp` at
  each parking.
- **`hnd`/`hout`** (`69946d7ed6`): `first_after` (the first moment from `s` of a property): `n 0` chosen as thread 0's
  first arrival at `drain`'s entry is `hnd`; `b` chosen as its first arrival at `out` is `hnout`. `hout`'s library
  part is the site's wait code: `hIl` (no state of `I` at a library place); `wait_upto'` replaces `wait_upto`.
- **`site_hC` wired** (`5c0b326826`): `repl_worker_drain_disp` takes `h0C`, `hW` in place of `hC`; `workers_hC`
  gives `hW` from `wpos_upto` and `worker_hC` for every worker below `T`.
- **`hent`** (`0da87cc895`): `others_wait` (memory) and `hent_of_pool` (thread 0's view): from `PoolAt` at `m`,
  the workers' `WStep`, thread 0 running with no entry on the pool's words (`wordEnts p (buf 0) = []`) and, open,
  room for a join (`JoinsBounded` at `m`).

**Left, in order:**
1. `WorkerHyp.off` and `OffBuf` from PoolOff's `worker_off_park`/`worker_off_start`/`off_foot` (`Pool/Off.lean`):
   the Back clause now also asks `WRegs` (from a parking `wregs_back`; from the start `StartOff` and the walk
   51 → 55/195). Then `hoff` of `worker_hC`/`workers_hC`. PoolOff3's notes (on main): the parking's Back clause is
   `park_back_r13` then `wregs_back`; `worker_off_park` gives the quiet part and RSP/R14; the two take `ParkHyp` with
   different `F` (`InRange p 8`, `WordByte p`): ask it twice or with an `F` covering both. `off_foot`'s parking case
   is `park_buf` with `B := frame ∨ Bo`, `F := ¬ B`, so `Bo` must contain `ParkWr` and `CURRENT`'s 8 bytes (the
   `AccOk` fields and `fF`). The start's case: `worker_off_start` takes `StartPcOff`, `RefusedOff` and `hk`; what the
   start leaves buffered is open (`POOLOFF-HANDOFF.md`).
2. `hwk` (`Woken`) from `Start.once_mem`/`Start.once_buf` (ThreadStart11, not on main yet).
3. `site0_rely`'s remaining per-move premises, site and setup obligations: `hKo`, `hLo`, `hKw`, `hLw` (the mover's
   writes and the library's bytes apart from `OpenKeep` and the slots: the footprints `WrS`/`Wo` and the layout),
   `hSo`, `hSw` (`SomeOn` of the pool's bytes and the counts, as `hJs`), `hrun0`; for `hent_of_pool`: thread 0's
   buffer off the pool's words in the wait (its `WrE`, apart from the words) and `hroom` (`JoinsBounded` at `m`, with
   `PoolAt` up to `m` and no stop before); `hIl` and the choice of `n 0` and `b` (`first_after`) at each site.
4. `WorkerHyp.drainW`: from the site's `drain` footprint (`drain_safe_foot`: it writes below the loop frame, the
   counter and its claims' bytes).
5. `workers_hC`'s per-worker window premises (`hWw`, `hRw`, `hdr`, `hret`, `hmX`, `hXW`, `hXR`, `hst`, `hnone`).
6. The twelfth part's items 4 and 5 stand.

## Step 2, sixteenth part (worker `ThreadPool15`, branch `a-threads3`; the changed modules built, not `all`)

**Done** (`d411977a0e` and the next commit; merged with fork main `234c58a64c`, LibFix's bundle on it):
- **The library bundle**: `libModel_mem`/`_tls`/`_errno`/`_futex`/`_apart` (`Pool/ReplSite.lean`): the clauses the pool
  lemmas take at a free `off` come from `LibModel rt Call L.errnoOff`, `DrainEnds`' premise; the lemmas keep their
  free `off`, their callers take it at `L.errnoOff`.
- **`hrun0` is gone**: `open_upto`/`wait_upto'` take the rely at a move with `OpenPos`/`WaitPos` there; `site0_rely`
  concludes under "thread 0 runs at `m`"; `site0_q`'s `hRq` takes that condition. So `Rq 0 m` is the implication.
- **`hIl` at `replicate`** (`repl_wait_notLib`): each directive of `waitTable` is an instruction, or directives of no
  bytes before one (`not_lib_chain`: a directive of positive size holds its address, `not_lib_pos`; two of the
  table's places are an `.align`-like directive then a label). `repl_noSlot`: the site has no slot, so `hKw`, `hLw`.
- **`n 0` and `b`**: `first_pc` (the first arrival at a pc from a moment on) gives `hnd`/`hnout`; that an arrival
  exists is the fair run's (liveness), not the safety clause's.
- **`drainW`**: `drainW_of_window`, `not_wrAt_of` (`Pool/Dispatch.lean`): `SafeRd`'s `FootOn` keeps every byte off
  `drain`'s frame, the counter and the claims' bytes, the library owning none. `repl_worker_drain_disp` now also
  concludes it for a set `K` (`hKf`, `hKc`, `hKw`, `hKl`); for `K := FWordByte sp`, `fword_apart` gives `hKf` (RSP
  `sp - 8` at the entry) and `fword_not_pool` gives `hKc`.
- `hroom` is `JoinsBounded` at `m` (with `PoolAt` up to `m` and no stop before), no lemma needed.

**Left** (all internal; the full list with owners is the row draft `docs/ai/prover-fv/drafts/live/C12-POOL-ROW-DRAFT.lean`
on Lucy):
1. `hent_of_pool`'s `hw0` (thread 0's buffer off the pool's words in the wait): `WaitPos` allows the entry word; make
   `wait_next`'s AtomicAt branch add no entry (a `lock`/`xchg` drains: `direct_empty`; a `mov` load has no write span),
   then `WaitPos`'s buffer is `E` alone and `hw0` is `E` (`WrE`) apart from the words (layout).
2. `hKo`, `hLo`, `hSo`, `hSw`, `hJs` (layout and a model fact on `none` entries); `drainW`'s `hKw`, `hKl`.
3. `hwk` when `Start.once_mem`/`once_buf` land; `hoff`, `OffBuf`, `WorkerHyp.off` when PoolOff4's `off_foot`,
   `worker_off_park`, `worker_off_start` land.
4. The row: `ReplOpen`, `ReplPost` to define; the assembly (groups A-E of the draft).

## Step 2, seventeenth part (worker `ThreadPool16`, branch `a-threads3`; the changed modules built, not `all`)

**Done** (merged fork main `d617a7d06e` (pool part 6), `ffe1da1f12`, `5aeb92e013`):
- **`OffHyp` from the pool's side** (`24cfed1969`, `Pool/OffPool.lean`): `OffFs`/`OffFp` (what the start and a parking
  keep: the pool's words, the generation, every byte outside the frame and `Bo`), `PoolBo` (a worker's `Bo`: the
  start's writes `StartWr` and the parking's accesses `ParkBo` = `ParkWr` and `CURRENT`'s 8 bytes); `parkHyp_of`
  (`ParkHyp` at `OffFp` from `ParkPool`: `fF` and the five `AccOk` from `Bo` and the layout `AccLay`, `stkLay`);
  `offHyp_of` (`buf0` from an empty buffer); `startWr_offFs` (`StartSafe`'s `F` premise, given `StartWr` off the
  two words); `parkBack_of_off` (`parkBack_of` now takes `OffHyp.park`'s shape and uses `park_back`);
  `workerHyp_of` (`off := worker_off`); `off_quiet`, `off_footAt`, `workers_hoff` (`workers_hC`'s `hoff`; the reads
  on those paths stay a premise `hrd`: the walks drop `step1Acc`'s `Rd`).
- **hw0** (`fdaeb87f2e`, `Pool/Pos0.lean`): `WaitPos` names only `E`: `wait_next`'s atomic step is locked
  (`locked_of_form` → `FlushAt` → `direct_empty`) or a `mov` load (`load_in`, by `allIn_read`: a read's check does not
  look at `Wr`). `wordEnts_nil`/`wait_words` give `hent_of_pool`'s `hw0`; `site0_q`'s `hRq` also gets thread 0's
  buffer within `WrE` in the wait.
- **drainW's hKw/hKl** (`fdaeb87f2e`, `Pool/ReplSite.lean`): `fword_stack` (the loop frame's words in `L.stack i`,
  from `StartStackIn` at the start's RSP, `376 ≤ startDepth rt`), `fword_hKl` (`OwnApart`), `fword_hKw` (the claims
  off `ThreadsOwn L`).
- **The row draft** (Lucy, `docs/ai/prover-fv/drafts/live/C12-POOL-ROW-DRAFT.lean`): `WorkerStartAt`,
  `WorkerLoopAt`, `WorkerParkedAt`, `ReplOut`, `ReplPost` defined; open list A-F current. Main: `ReplPost`'s frame
  to use BetweenJobs' `Mine` (Keep turned round) instead of `ReplFree`.

**Left:** `hwk` when `Start.once_mem`/`once_buf` land; `OffHyp`'s per-worker pieces (`StartOff` at `OffFs`,
`RefusedOff`, `ParkPool`, `hrd`); the rest of the draft's list.

**The row draft compiles** (`docs/ai/prover-fv/drafts/targets/C12PoolRow.lean` on Lucy, `run.py draft` on a-threads3:
ok; stand-ins `Mine` without `Rseq` and `DrainEnds` without `H` until a-between lands). The plan owner's three gaps:
1. **DispatchLate** (split): ONE pool lemma "PoolAt at `k` gives the sequential `PoolReady` and `WorkerIdsSet` on thread
   0's real view" (the array/records under late starts, `RtAt` under the others' allocator calls, the workers' TLS
   cells), plus, cross-lane, `CallSince.late` and restating the "array is equal" invariants (KnownFaults' table:
   32 sites prove `DispatchAt` via `poolThere_of_since`/`CallSince.write`, equality of the array and `WORKER_ID`s;
   replicate and grind use `Woken` already).
2. **Re-basing at moment 0** (next, yours): `PT`'s history is only `back195`'s `∃ l ∈ [n₀, m)`, consumed only in
   `gen_moves_between` for parkings after a join (`n₀ > 0`), so `PPos … 0 0` is a state fact; a worker at 195 at
   moment 0 is `WPos.load`. Change: `OffFrom`'s `n = 0` case / `OffHyp.start` assume "before its start"; make it
   `WorkerAt` at moment 0: before its start (`StartOff`), inside it (`StartMid`, the start line's; `StartSafe` from any
   `StartMid`), on the parking path (`PPos … 0 0`, run by `ppos_run`), at a walked place (`wpos_upto`'s base). Files:
   `Pool/Off.lean` (`OffHyp.start`, the zero cases of `worker_off`/`off_foot`, `start_buf`), `Pool/OffPool.lean`
   (`offHyp_of`, `off_quiet`), `Pool/Position.lean` (`wpos_upto`).
   For gap 1, the plan owner's cheap way first: (a) `DispatchAt.late` over the definition (DispatchAt at the sequential `o`, `o'`
   with its registers and memory agreeing on `Mine` plus the pool's facts ⇒ DispatchAt at `o'`). Fields outside `Mine`:
   `rtAt` (needs `σ'` with `Late σ σ'`; `PoolReady.late`, `Late.lean:168`), `there.start` (`StartReady`, check Late),
   `opened` (QuietOpen at `o'`: first step + `others`; needs the generation equal, thread 0 its only writer, and
   `Woken`); `entry0`/`exited0` are on the sequential `m`, tied to the real view only by RSP/RDI (`site0_q`'s `hxm`).
   (b) `CallSince.late` + sweep: 84 files use `CallSince`, 87 `.kept`; only if (a) fails. Estimate sent to Main; wait
   for its go.
3. **StartMid** (ThreadStart14, a-thstart f58ad823ef): `Start.StartMid rt sp tb box tp dp p wp np num nl c st d := ∃ j, StartAt … j st d` (`st = view t.st d`, `d` the view, `c` the others' references); only `entry` exists, constructors grow with start_safe; `StartSafe` now starts from any `StartMid`. Replace the draft's opaque `StartMid` and `WorkerStartAt` by it.
Then the row's check: `WorkerAt` at all openings of the records (no record stops at the opening store; buffers not
visible; stops halt threads). Records on pfv-a `~/prover-fv/inputs/records/{keccak,recursion}/record.json`,
`stops[].threads[]` (`rip`, `gpr`); the script used is `/tmp/tp16_stops.py` (nm-symbolized, libc offsets +0x28000).

## Step 2, eighteenth part (worker `ThreadPool17`, branch `a-threads3`; all of `Runtime/Threads` built, not `all`)

**Done** (merged fork main `a46eecd385`; the row draft `C12PoolRow` checks: `run.py draft`: ok):
- **`DispatchAt.late`** (`090d6a469c`, `Pool/DispLate.lean`): DispatchAt at the sequential `o`/`m` and a `Late σ σ'` of
  `o`'s memory to thread 0's real view `d₀` that keeps `OpenKeep`, `Pool::entry` and the word above the return
  address (`hK`) ⇒ `σ'.live = σ.live`, the call view `lateView` (`m` on the site's bytes `SiteB`, `d₀` elsewhere) a
  `Late` change of `m`, and DispatchAt at `⟨{o.data with dmem := d₀}, o.pc⟩`, `σ'`, `lateView`. `m` does NOT stay
  sequential: `QuietOpen.same` ties the call view to the opening, and the thread proof uses QuietOpen (`opens`,
  `others`, `quiet` with `OpenKeep`'s slots and stack) and QuietWait/`hslot` of it. Pieces: `of_late` (the
  certificate at any `Late` change of the call's memory, given QuietOpen there: `there'`, `pre'`, `poolBar'`, `id'`),
  `late_view`, `quietOpen_late` (first step by `step1Acc_agree` + `step1Acc_frame`, then `others`).
- **The pool-side lemma** (next commit, same file): `late_of_idle` (Late from the idle pool's change: the converse
  of `Late.idle`) and `DispatchAt.late_idle`. Its premises are NOT from the pool's invariant: the runtime's view at
  `d₀` (`RtAt rt σ' d₀`, live blocks and threads the same, `own`/`kept`/`hole`: LibraryView), `d₀` = `o` outside
  `IdleBytes ∨ statics ∨ own ∨ unmapped` (thread 0's `KeepMine`), the layout's `hidle` (each idle byte or static
  `LateFree`, the runtime's, or the generation/entry word), `Woken`/`WorkerIdsSet` at `d₀` (`Start.once_mem`).
- **`hlib` → `LibOffProg`** (`4bf9e4b3b7`): the library's places are off the program's placed code
  (`Threads/WalkLib.lean`: `ProgPc`, `LibOffProg`, `walk_thenP`); walks carry their place (`WAcc`, `Acc` are
  `step1AccP`; the parking's `PAcc` is `Start.step1AccPc`; `Pool/WalkPc.lean` removed). Internal premise `SeqOffLib`
  (`drafts/live/SEQ-OFF-LIB.diff.md`): `SeqOffLib.Claims` (`RunStepOff`) in place of `ClaimRunIn` at the sites,
  `SeqOffLib.Open` in `open_wake`/`site0_q`. `lib` stays a parameter (plan owner: until `Host.lib`).

**Left:**
1. Start/* still uses `Lift.eventually_stepAt_nocode`/`eventually_stepA_nocode` (old `hlib`); the start line moves
   to `LibOffProg` (CodePc/HeadPc → `ProgPc` → `not_lib`) and drops the pair.
2. The re-basing at moment 0 (HANDOFF 17th part, gap 2): `OffHyp.start` / `OffFrom`'s `n = 0` case as "at a
   `WorkerAt` place" (`Pool/Off.lean`, `Pool/OffPool.lean`, `Pool/Position.lean`: `wpos_upto`), with `Start.StartMid`
   (on main, `Start/Statement.lean:295`).
3. `repl_next_opening` (end → `between_jobs` → next `ReplOpen`, with `DispatchAt.late_idle`); its open premises are
   `late_idle`'s above.

## Step 2, nineteenth part (worker `ThreadPool18`, branch `a-threads3`; the changed modules built, not `all`)

**Done** (the row draft `C12PoolRow` checks: `run.py draft`: ok):
- **Re-basing at moment 0** (`62b3fd6f8a`). A run may start with a worker at any `WorkerAt` place.
  - `OffFrom`'s first case is now "moment 0, the worker not at a walked place" (`Walked0`: `WPos.free`'s or `.load`'s facts at 0, `Pool/Position.lean`).
  - `wpos_zero` gives `WPos` at 0 from either side. `wpos_upto` and `workers_hC` take the buffer at 0 (`hb0`).
  - `OffHyp.start`, for a worker not `Walked0`, takes one of two things:
    - `StartOff`: before or inside its start (`StartSafe` goes on from any `Start.StartMid`; `StartOff` no longer says "at the entry"), or at its end at 51 (`startOff_end`);
    - the parking path: `¬ Back … 0` and `PPos … 0 0` with `ParkHyp` (`worker_off_ppos`, `ppos_buf`).
  - `offHyp_of` takes the same at `OffFs`/`OffFp`.
  - Why `PT`'s history raises no problem: its only use is at 195 (`back195`). The generation loads of the way back (191, 192 to 195) are walked places, so a worker there at 0 is `Walked0`.
- **`repl_next_opening`** (next commit, `Pool/NextOpen.lean`). From `DispatchAt` at the next site's sequential `o`/`m`, with thread 0 at `o`'s place and its real view `d₀` agreeing with `o` on `Mine L H` (`between_jobs`' end), it gives `DispatchAt` at thread 0's real state `view t.st d₀`, the runtime at `σ'`, and the call view `lateView`. By `late_idle`.
  - Open premises, all internal, are the fields of `IdleView`:
    - `rtAt`, `live`, `threads`, `own`, `kept`, `hole`: LibraryView. Ruling (a): one clause of `LibModel`. The draft, per caller, up to the library's bytes, is `drafts/live/RTVIEWS-DRAFT.md` on Lucy. It is not in Design: it waits for LIB-STEP.md and the reviewer.
    - `idle`: ruling (c), an obligation of the end theorem on `L`, proved with `L` fixed by the setup's layout.
    - `woken`, `ids`: `Start.once_mem`.
    - `cover`: layout. Each mapped byte that is not the runtime's, not idle and not a static is `Mine L H`. Note that `Mine` leaves out thread 0's rseq area, which the kernel writes.
    - `keep`: `OpenKeep` and the return word are in `Mine L H` or are the generation.
    - `gen`, `entry`: thread 0 is their only writer between two dispatches.
- **Row draft:** `WorkerStartAt` is restated with `Start.StartMid`, replacing the opaque `StartMid`; item G is updated and the CHAIN's re-basing is resolved.

**Left:**
1. Per worker, `OffHyp.start`'s pieces from `WorkerAt`: `StartOff` from `StartSafe` at `n = 0`, and `ParkPool` with `¬ Back … 0` on the parking path. Also `Bo i := PoolBo`.
2. `IdleView`'s fields as above. `between_jobs` itself is BetweenJobs' (a draft statement today).
3. **FixesOff** (OPEN, named; from lane B's callrule-land, where `LibContracts` has `MemCalls rt.loose C` and `libModel_mem` uses it): the `Runtime.Fixes` bytes are in no thread's write set. It is the thread form of the sequential `run_data`. No proof now; moot if LIB-STEP.md is adopted.
4. CLAIMS-ENDS.md part 4, items 1 to 4 (lane A): `EndsAt`/`EndedT` with `Stp ⊆ AtStop`; `site_hyp` with library calls, on `SeqOffLib.Claims`; `DrainEndsTo Stp`; `StartEnd.refused` as an end (`Spawn.StartRefused` in `Stp`; `RefusedOff` covers the pool side).
5. After lane B's callrule-land on main: merge, then port to the full calling rule (`drafts/live/CALLRULE-PORT.md`, gate `pfv-callrule`).

## Step 2, twentieth part (worker `ThreadPool19`, branch `a-threads3`; the Threads modules built, not `all`)

**Done:**
- **`IdleView.cover`, thread 0's rseq area** (`52ac331a7c`, `Pool/NextOpen.lean`). `cover` now leaves out `Rseq (L.tp 0)`, as `Mine` does. A new field `rseq` says the area is the runtime's or unmapped at `o` (LibraryView: the thread model's `LibCalls.own` holds every rseq area). `keep`, `gen` and `entry` have no such gap: no site keeps an rseq byte, and both words lie in the `Pool`.
- **The stop set of `drain`'s end** (`e3764dd0f6`). This follows the plan owner's ruling on CLAIMS-ENDS item 3: no `DrainEndsTo`, so `DrainEnds` keeps its fixed set.
  - `EndsAt`, `EndedT` and `Ended` take a stop set `Stp`.
  - `Stp` reads the place and the registers only (`DrainWalk.NoMem`).
  - A claim's sequential stop set is weakened to `Stp` before the lift (`hst : ∀ s, stop s → Stp s`, with `hNM`). `stp_of_at` carries a claim's stop over to the thread's own state.
  - `SafeAt`, `SafeFoot`, `SafeRd`, the `site_*`/`repl_*` theorems, `entry_rd`, `site_dispatch` and `InD` all take `Stp`.
  - `noMem_atStop`, `noMem_abortStop`, `abortStop_atStop`: a site weakened to `AbortStop` meets the pool's invariant, which runs up to the first stop entry.
  - The pool's worker positions (`WPos`, `JPos`, `WorkerHyp`, `WLater`, the replicate window) keep `AtStop`.
  - **Cannot be weakened to `AbortStop`: `step_sums::<1>`** (`Site/StepSums.lean`). Its claims stop at `AtStop` (`fold_group` panics, `claimRun1`), so it stays at `Stp := AtStop`.
- **A start that does not reach its loop ends the dispatch** (`c6382a86b5`, `Pool/Off.lean`: `startEnd_ends`, `noMem_startRefused`). Item 4 of the same part.
- **Merge of fork main `ec4af1d7d1`** (callrule-land, `6c1dcf93c8`).
  - This branch's `SeqOffLib.Claims` is kept, and main's `MemCalls rt.loose` is taken.
  - `SeqOffLib.Claims` walks `RunStepOff` at `rt.loose`, as main's `ClaimRunIn` walks `RunStepIn`.
  - The gate asks one line, `entry …Pool.SeqOffLib.Open syscall`, now in `pfv-callrule.tsv`.
- **`Bo i := PoolBo`, and `StartOff` at 0** (next commit). `offHyp_poolBo` is `offHyp_of` at `PoolBo`. The parking path's accesses lie in it at every generation, because `ParkBo` does not read `w64`. `startOff_zero` gives `StartOff` at 0 from `StartSafe`'s conclusion from 0, and `startOff_end0` gives it from a `StartEndAt` at 0.

**Left:**
1. **`OffHyp.start` from `WorkerAt`**: three pieces are still needed.
   - `StartSafe`'s conclusion at 0 for every `M`. `StartSafe` asks `KeepOn … 0 0 M` and `CountOn` of the others, that is, the pool's rely up to `M`.
   - On the parking path, `¬ Back … 0`. `PT.back195` cannot hold at `PPos … 0 0` (it needs a load before moment 0). `PT.back66` can: a worker at 66 at moment 0 belongs in `WorkerLoopAt`, so the row's `WorkerParkAt` should exclude it. `PPos.seg` at a place of the way back is not checked.
   - `ParkPool` from the layout.
2. **`site_hyp` for claims with allocator calls** (`LocalJob`, `SinkParts`). Today's `site_hyp` is already on `SeqOffLib.Claims` with `MemCalls`, but its read set `R` is constant. `LocalJob`'s claims call `calloc`, `free` and `realloc` (`RtCallIn`, `FreeIn`, `ReallocIn`) under a ghost state. That needs lifting each allocator call to a `StepAt` of the thread model (from `AllocCalls`), as `stepAt_mem` does for the memory calls. Not started.
3. `IdleView`'s fields, **FixesOff**, and item 5 (the cause in the run's history) as before.

## Step 2, twenty-first part (worker `ThreadPool20`, branch `a-threads3`; the Threads modules built, not `all`)

**Done:**
- **Trusted, reviewed (24th read), for the plan owner: a thread's thread-local key refused ends the process** (`7e7b931a6f`, `Design/X64.lean`).
  - `DrainEnds`' ends of the process are `AbortStop st ∨ Spawn.StartRefused st`; `PanicStop` is `AtStop ∧ ¬` that set. Any other `abort_internal` stays a panic stop.
  - `Spawn.StartRefused` (`key::unix::fail`, or `Stderr::write_fmt` with one of the two key messages in RSI) is reached by any thread's first use of a thread-local with a destructor, a worker's start and thread 0's NTT scratch among them, not only by a worker's start. It reads the place and RSI only.
  - `ProcAbort lib` (ATEXIT-END) is not on this branch: when it lands, `AbortStop` in that set becomes `ProcAbort lib`.
- **Trusted, the plan owner's ruling S1 (a): the keep window ends at the first stop** (next commit; `Design/Run.lean`'s `Ends`, docstrings of `DrainEnds`/`PanicStop`, `LIMITATIONS.md`).
  - `Keep r n k` is asked only while no thread stands at a stop (`Abort ∨ Panic`, the safety clause's set) at any `j` with `n ≤ j < k`: the stop state itself included, as in `ReachPre`. Reason: after a refused key the thread prints (`write_fmt` writes `STDERR`'s lock words in `.bss`) before it aborts, so no clause can protect thread 0's bytes after a stop. One rule, no list of printing paths.
  - **Consequence, carried:** `repl_next_opening_or` (`Pool/NextOpen.lean`): `DispatchAt` at thread 0's real state, **or** `StopBefore r n k` (some thread stands at a stop at `j`, `n ≤ j < k`). `between_jobs`' matching "or" is BetweenExample's (`Between*`).
  - **End-theorem obligations carry the same "or"**: every obligation after a dispatch's end (thread 0 at the next opening, `IdleView`'s fields, the next `ReplOpen`, `KeepMine`'s uses) is to hold **or** a thread stands at a stop since the end. No run with a late stop, a late refused key among them, is lost silently: it ends in the stop.
  - **The end theorem splits `StopBefore`** (Main, 25th read): its part in `EndStop` (the named aborts and a refused thread-local key) is an end of the process, as in `Ends`; its part in `PanicStop` is excluded by the no-panic obligations, of each job and of the plain code between two dispatches. A panic is never an acceptable outcome, so a run that reaches one meets no end theorem.
  - **One stop set** (`EndStop`, `Design/X64.lean`): `DrainEnds`' ends of the process, `PanicStop` (`AtStop ∧ ¬ EndStop`) and `StopBefore` all use it, so they cannot drift apart.
- **`OffHyp.start` pieces** (Pool line, next commit):
  - `ppos_not_back0` (`Pool/Off.lean`): on the parking path at moment 0 (`PPos … 0 0`), not at 66 ⇒ `¬ Back … 0`. 195 as a place of the path needs a generation read before 0; a segment (`PPos.seg`, `NB`) or another place is at no place of the way back (`ppos_back`: checked). `offHyp_of`/`offHyp_poolBo` now take "not at 66 at moment 0" in place of `¬ Back … 0`. The row draft's `WorkerParkAt` leaves 66 out (a `WorkerLoopAt` place).
  - `startOff_of_safe` (`Pool/Off.lean`): `StartOff … 0` from `Start.StartSafe` at `n := 0`, for every `M`, given the worker in its start at 0 (`StartMid`, `o 0 ≤ x0`) and the others' rely up to every `M` (`KeepOn … 0 0 M`, `CountOn … 0 M`).
  - `ParkRun`, `ParkLay`, `ParkRun.pool` (`Pool/OffPool.lean`): `ParkPool` is `ParkRun` (library, run, mapping) and its layout, which `ParkLay` gives from the stack's region `s` (at `L`: `s := L.stack i`, `cur := L.record i`, `wp := L.wp`, `tb := (L.tls i).1`, `off := L.errnoOff`): each access off the stack and the pool (`AccIn` ⇒ `AccLay`), the stack at a parking inside `s` (`StackIn`) and `s` apart from the pool (⇒ `stkLay`).

**Left:**
1. ~~`StartSafe` asks a fair run~~: resolved, a-thstart `d3b8883898` dropped `r.Fair` (no stage used it); `startOff_of_safe` holds on every run.
2. The others' `KeepOn`/`CountOn` for the start: item 5 below. 3. `ParkLay`/`ParkRun` at `L`: item 6 below.
4. **`StartHyp.wr` and `dtors` could not both be met** by any rely while `wr` quantified over every `X ⊆ StartWr`: an `X` holding some bytes of std's `DTORS` word breaks monotonicity (d₁ = [1,0,…], d₂ = [0,1,0,…], X = {byte 1} := 0 gives e₁ nonzero, e₂ zero). **Done** (Main's ruling, merge commit of fork main `5c2a6aff40`): `wr` takes `DtorsWhole X` (all or none of the word's 8 bytes). The start's write sets are apart from the word: a frame by `StartStackApart` (`off_dtors`), a thread-local word by `StartWordsApart.tls_dtors`, a library call's frame by the new premise `hDs` of `got_lib`/`plt_tls` (the thread's stack apart from `DTORS`; no caller yet). `adv_at15` takes `StartWordsApart`. **The rely** (`488a2ab95f`, `Pool/StartRely.lean`): `StartR K tp` (the others keep `K`, keep `DTORS` unless it was `0`, keep `DTORS` and the count mapped) meets `StartHyp` for any `W` (`startR_hyp`), given that `Lg`'s states own none of `K`, `DTORS` and the count.
5. **Left for the start's `KeepOn … 0 0 M` at `R := StartR (StartKept …) tp`** (per move of another thread, on the starting worker's view): it keeps `StartKept` (no other thread writes the worker's stack, block of thread-local storage, box, closure data, the workers' array and length, its record and `Once` word, the handle's id and name, the image's words: `Pool.keep_other` reduces it to the mover's own view and buffer); `DTORS` changes only from `0` (std's `lazy_init` `lock cmpxchg`); `DTORS` and the count stay mapped. And `CountOn … 0 M`: the others only drop references to the handle (the `JoinHandle`, dropped once). Both are facts of the whole pool's invariant (no such invariant yet covers a starting worker's bytes); inside the pool's induction they are known only up to the induction's `M`.
6. **`ParkLay` at `L`** (`s := L.stack i`, `cur := L.record i`, `wp := L.wp`, `tb := (L.tls i).1`, `off := L.errnoOff`) is layout: an obligation of the end theorem on `L`, as `IdleView.idle` (ruling (c)), proved with `L` fixed by the setup's real layout. `ParkRun` at `L`: the library's contracts from `LibModel`, the rest (the frame its own, the mappings, `CURRENT` and the count at each parking) from the pool's invariant.

**Merge of fork main `5c2a6aff40`** (a-thstart with ATEXIT-END's `ProcAbort lib`, lane B's `fold_group` without a stop):
- **One stop set, `EndStop lib := ProcAbort lib ∨ Spawn.StartRefused`** (`Design/X64.lean`): `DrainEnds`' ends of the process, `PanicStop lib := AtStop ∧ ¬ EndStop lib`, and `Pool.StopBefore`.
- **`step_sums::<1>`'s site weakens** (`Site/StepSums.lean`): `claimRun1` holds at any `stop` now, so `sums_hyp1`/`sums_drain_safe1` take any `stop` and a `Stp` with `hst`/`hNM`, as `Site/Replicate.lean`. Every site now weakens: `Site/Replicate.lean` and `Site/StepSums.lean` are generic in `Stp`; `Site/Generic.lean` is. Weaken to `AbortStop` (`noMem_abortStop`): `EndStop` is not `NoMem` (`FatalStop` reads the return slot). `Pool/SiteRepl.lean` keeps `AtStop` on purpose (the pool's worker positions run to the first stop entry).
- `Site/Witness.lean`'s `scratch_ret` is now `scratch_ret_w` (it clashed with `Site/Generic.lean`'s, so no module could import both).
- `startOff_of_safe` follows the new `StartSafe`: no `r.Fair`, `LibModel … lib …`, `StartCountApart`, `StartWordsApart`.

**COUNT for item 2 of the twentieth part** (`site_hyp` with allocator calls; after the pool row): the jobs whose claims call
the allocator (`malloc`/`calloc`/`posix_memalign`/`realloc`/`free`: `RtCallIn`, `FreeIn`, `ReallocIn`, `AllocGo`), by
the job's kind, with their sites (fork main `6c1dcf93c8`, `git grep`; paths below `Proofs/lean_prover_asm/`). 14 sites:
- **`ClaimRunAlloc`** (a `LocalJob`, no slot; `ProverAsm/Runtime/ClaimAlloc.lean`):
  1. D3 of the build, `witness::run`'s column (`ProverAsm/Layout/X64/Build/D3/Site.lean`; claims `ProverAsm/Witness/X64/Tramp/Run/Job.lean`: `run_claim`, `run_dispatch`);
  2. `from_committed`'s trampoline (`ProverAsm/Witness/X64/Tramp/Fc/Job.lean`: `fc_claim`; the lone path `Witness/X64/FromCommitted/Lone.lean`);
  3. the lone dispatch (`ProverAsm/Layout/X64/Build/Disp/Lone.lean`, `ProverAsm/Runtime/X64/LoneAlloc.lean`).
- **`ClaimRunSlots`** (a `SlotJob`):
  4. `execute_once`'s `Plan::new` (`ProverX64V3Clmul/Execute/ExecOnce/PlanJob/SiteJob.lean`; `malloc` in `fallible_with_capacity`, `Execute/CapFn`; `free` in `reserve_rehash`, `Execute/ExecOnce/StrRehash`);
  5. `step_sums`' folds (`ProverX64V3Clmul/KeccakGkr/OpenFolds/Dispatch.lean`, `OpenFolds2/Dispatch.lean` for the two windows; two blocks per group, `BitFold::new`'s two `malloc`s, `BitFold/Claim.lean`);
  6. `slot_slices` (`ProverX64V3Clmul/KeccakGkr/SlotSlices/Dispatch.lean`).
- **`SinkParts`** (the sink's `calloc`, `ProverAsm/Contract/Commit/Sink*.lean`):
  7. `DeepPass::in_place` on the pool (`ProverX64V3Clmul/Ntt/Deep/IpSite.lean`, `IpPool`, `IpSeg3`);
  8. `hand_over` (`ProverX64V3Clmul/Ntt/HandOver/Pool.lean`; `transform`'s pool path `Ntt/Transform/HaPool.lean`);
  9. `transform`'s inline deep pass (`ProverX64V3Clmul/Ntt/Transform/DiSite.lean`, one worker);
  10. Merkle `absorb`'s closure (`ProverAsm/Commit/X64/Absorb/ClosureSplit.lean`).
- **`OnceJob`**: 11. `g_powers` (C12.12, `ProverX64V3Clmul/Shim/C12/PowersSafeStatement.lean`, `ProverAsm/Runtime/ClaimOnce.lean`).
- **`posix_memalign` in `finish_grow`, own kits**: 12. transpose (`ProverX64V3Clmul/Ntt/Transpose/Job.lean`, `JobEnd.lean`); 13. gathered and rebuild (`Ntt/GatheredRun/Seg0-3.lean`, `Ntt/Rebuild/Job.lean`); 14. the built rows (`Ntt/BuiltRows/Job.lean`).
- Also allocating inside claims, through the above: `segments::run`'s per-segment walks (`ProverX64V3Clmul/Execute/SegWalk/*/Lift.lean`, 14 files, `AllocKit`).

## Step 2, twenty-second part (worker `ThreadPool21`, branch `a-threads3`; the changed modules built, not `all`)

The design is `drafts/live/POOL-INV.md` on Lucy, approved by Main: a footprint per thread and move (`FootAt`, reads
not tracked), its place deciding which, and named clauses K1 to K7 and `Thread0Off`/`Thread0Writes`.

**Done:**
- **Merge of fork main `107db3c96c`** (`cb3a601116`). No Threads module changed, and `fix-place-index` changed
  nothing.
- **(a), the start's rely from the others** (`dfa259259f`, `dfc27413f0`, `Pool/StartFeet.lean`):
  - `startR_move`: one move of another thread meets `StartR`. It needs the mover within a footprint apart from
    `StartKept` and the count (`StartMove`), `DtorsOnce` (K1) and `DtorsMapped` (K2).
  - `start_keepOn` and `start_countOn` (constant `o`, K3) give the rely up to `M`.
  - `startOff_of_moves` is `StartOff … 0` from `StartSafe`, asking `StartMove` only before the start's first end
    (`startSafeAt_of_noEnd`).
  - `feet_starts` is `feet_upto` with the starting workers as a phase: a start's footprint (what `F` leaves out,
    `start_foot`) comes from `StartSafe` given its rely (`start_quiet`), and its rely from the others' footprints
    (`startMove_of_feet`). `keep_other_any` and `thr_some_run` are `keep_other` for a thread in any mode.
- **`ParkHyp`, `ParkRun` and `ParkPool` ask `CURRENT` and the count from the parking `n₀` on** (`b0d9bf0326`, a new
  parameter). Before its own start a worker has neither, and a worker may start inside the run.
- **(b) and (c)** (`35b418e457`, `Pool/ParkL.lean`):
  - (c) `ParkLayAt L rt i num sp0` is `ParkLay` at the loop's data `L` fixes, an obligation of the end theorem on `L`;
    `parkPool_at` pairs it with `ParkRun`.
  - (b) `parkRun_of` builds `ParkRun` from four sources: `LibModel` (futex and `errno` contracts); `OwnApart`
    (`ParkLg`); the footprints (the frame its own, the array word kept: `keeps_move_feet`, `keeps_run`); and
    `ParkInv` (K2 mappings, K7 `CURRENT`/count from the parking).

**Left, named (none reaches a row):**
1. K1 `DtorsOnce`: the start's half is a guarantee `StartSafe` does not state (ThreadStart17's line); thread 0's half
   is sequential.
2. `OnceClean` (K6, per claim) and `Thread0Writes` (beside `RunsMine`, sequential).
3. Layout, obligations of the end theorem on `L`/`H`: `Thread0Off` (a), `ParkLayAt`, and the apartness that `hap`,
   `hapS` and `hapA` ask of the footprint table.
4. K2 and K7 (`ParkInv`, `DtorsMapped`): mappings from `AllocCalls` (`block_run`); K7's count needs the parking
   path's own count balance, not yet an invariant.
5. Instantiating the footprint table `Wf` for every place (`wpos_foot`, `off_footAt`, `ret_foot`, `foot_in_drain`,
   thread 0's) into `feet_starts`' `hC`/`hA` in one theorem over the run.

## Step 2, twenty-third part (worker `ThreadPool22`, branch `a-threads3`; the changed modules built, not `all`)

The design stays `drafts/live/POOL-INV.md` on Lucy (updated: the plan owner's points on buffers at moment 0, the
box, and K3's lines in the pinned assembly).

**Done:**
- **Merge of fork main `30c2ed7bb7`** (`25a5fb0b28`): `Threads/Instance.lean` and KeccakGkr; `fix-place-index`
  changed nothing.
- **The footprint table as one theorem** (`6e013fd97f`, `Pool/Table.lean`): `pool_feet`, every thread within
  `PoolWf` at every move, up to the first stop `Ms` (from it, every byte).
  - A worker's footprint is the union of its places' (`WorkerFoot`: frame, `Bo`, entry word, `exited`, `drain`'s
    `Dw`). Its place comes from `WPos` (`hpos`, `wpos_upto`'s) and its footprint from `wpos_foot` (which now takes
    the two mappings at `m`, not all of `WorkerHyp`), `off_footAt` (the run's start, a worker not in its start:
    `hOff`), the new `off_foot_park` (from a parking: only `OffHyp.park`, `OffPark`), `hret` (`ret_foot`'s) and
    `drain`'s phase (`In'`, with `hA`/`hB`).
  - A worker in its start at moment 0 (`StartIn`) keeps its start's footprint until it first comes back to its loop.
    `start_quiet_to` gives its steps quiet given its rely up to the move, by `worker_off_start_to` on `StartOffTo`
    (`Pool/Off.lean`: `StartOff` up to `N`; `startPcOff_to`; the unbounded forms are corollaries).
  - `feet_starts` takes the start's rely as `StartRl K tp Kb`, with bytes `Kb` kept at each move.
  - Thread 0 is within `W0` (`h0F`: `Site0`/`JointSite` in a dispatch, `Thread0Off` outside).
- **Merge of a-thstart `ac3ec78f79`** (`27098a03ad`), the plan owner's point 2 on the box: `StartKept` has no box,
  and `StartSafe` asks `BoxOn`/`BoxNotLib`. `startIn_of_safe` takes the rely with `BoxKb` (the box while
  `BoxLive`). `StartFeet` drops the lemmas that `feet_starts` and `pool_feet` supersede (`startOff_of_moves`,
  `start_quiet`, `start_keepOn`, `start_countOn`, `startSafeAt_of_noEnd`, `quiet_of_startSafeAt`).
- **K2 and K7** (`ff03a905a9`, `Pool/ParkL.lean`): `parkInv_of` gives `ParkInv` from three things:
  - the parking bytes mapped at 0 and staying mapped (`StaysMapped` on `ParkMapB`, K2; the sources are in its
    docstring);
  - `CURRENT` at the parking, kept from there on (`wordAt_from`);
  - the count's balance along the parking path (`ParkCount`: a base `x ≥ 2` plus the clone `ParkHeld` holds
    between 83 and 89).
- **The layout apartness as one obligation** (`ffd0f71161`, `Pool/Table.lean`): `PoolApart L p sp Bo K tp box`
  sits beside `ParkLayAt` and `Thread0Off` (a). `hapW_of`, `hapS_of` and `hapA_of` derive from it `pool_feet`'s
  `hapW` and `parkRun_of`'s `hapS`/`hapA` before the first stop.
- **K3 in the pinned assembly** (POOL-INV, plan owner's point 3): the `JoinHandle`'s drop in `pool()` (239181-239190),
  the array entry (233778-233790), `unpark` without a clone (28206-28223), the worker's `CURRENT` (406639, 406695,
  406745), line numbers of `Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`.
- Row drafts (`drafts/targets/C12PoolRow.lean`, `drafts/live/C12-POOL-ROW-DRAFT.lean`, G): comments only.

**Left, named (none reaches a row):**
1. `ParkCount`'s proof (walk the parking path: `step83`, `step89`; the others keep the count, K3) and
   `StaysMapped` (from `OwnApart`, the live blocks of `AllocCalls`, no `munmap` of a stack; the program's stores
   write values).
2. `CURRENT` kept from the parking on (`hkc`): needs a footprint of worker `i` after its start, apart from its
   `CURRENT` (the table's `Bo i` holds `StartWr i`, which holds the whole thread-local block).
3. **Finding**: `ParkHyp`'s `frame`/`arr` are asked at every moment, but the table holds only before the first stop.
   To use `parkRun_of` with `pool_feet`, `ParkHyp` should ask them up to the first stop.
4. The table's premises that are invariants up to the move: `hpos` (`wpos_upto` with the pool's invariant, whose
   `WorkerHyp` needs `OffHyp` up to the move, not for every `M`), `hret` (`ret_foot` in the window), `h0F`, and
   `hA`/`hB` (`site_keeps`' parts for `drain` and thread 0's site).
5. As before: K1 `DtorsOnce`, `OnceClean`, `Thread0Writes`, `Thread0Off` (a), `ParkLayAt`, `PoolApart`, and the
   apartness of `drain`'s writes and of thread 0's footprint from the starts' kept bytes (`hDw`, `h0S`, `h0A`).
6. Merged after this part's work: a-thstart `567ca33459` (Atom.lean: bounded `step_upto_le`/`run_upto_le`,
   `step_upto2`) and `acba620368` (`BoxNotLib` covers the moment after a step from a live box); every module that
   imports `Atom` or `Start/Statement` was built.

## Step 2, twenty-fourth part (worker `ThreadPool23`, branch `a-threads3`; the changed modules built, not `all`)

**Done:**
- **Merge of fork main `76d7cde063`** (`181337f83a`); `fix-place-index` changed nothing.
- **The parking path asks the others only before the first stop** (`900de9def0`; its message was cut short, and
  `1cdd36f078`'s completes it).
  - `ParkHyp`/`ParkRun` take the thread count `T`. `frame` and `arr` hold where `NoStopBefore r T (m + 1)`.
  - The bound runs through every consumer: `park_run` and the rest of Off, `OffHyp`/`OffPark`/`OffBuf` (with
    `T`), `WorkerHyp.off`, `wpos_step`/`wpos_upto`/`worker_wstep`, `ParkBack`, the joins' lemmas, `off_footAt`.
  - `pool_feet`'s cutoff is the run's first stop itself (`PoolWf r T`), so `Ms` and `hns` are gone.
  - `parkRun_of` takes the footprints (`hapS`, `hapA`, and now `hapC`) only there, as `hapS_of`/`hapA_of` give them.
- **`DrainEnds` strengthened at `out`** (trusted, `1cdd36f078`, `c5868be7b8`), as recorded below.
- **K7, the `Thread`'s count, proved along the parking path** (`ba5c12872e`).
  - The old `ParkHeld` (pc in (83, 89]) was wrong: the clone is held through the parker's loop (154, 160, 177)
    and its futex and `errno` calls.
  - `PT` carries the held bit (`heldJ`). `PPos` carries the count's base `x` and at each position
    `Cnt … x h m` (the count on the view is `x + h.toNat`). Segments keep `FC F cur`.
  - `cut_step` does +1 at 83 (`Start.rmw_mem`, `cnt_inc`) and −1 at 89 (`cnt_dec`; `x + 1 ≥ 3`, so no
    `drop_slow`); every other step keeps the count.
  - `ParkHyp.count` is gone. New fields: `cnt0` (K7's base at the parking), `kc` (K3, before the first stop),
    `cown` (K4), `capart` (layout). `capart` comes from `ParkLay.cnt`, which joins `PoolApart`'s end-theorem
    obligation.
  - `ParkHeld`/`ParkCount` are deleted and `ParkInv` has no count.
- **Merged a-thstart `2508e353c3`** (BoxLive's range `≤ 66 ∨ 83–97`; stages 8 to 10).
- Pages on Lucy: `DRAIN-ENDS.md` (what `DrainEnds` still needs; §6, the one theorem "DrainSpecMachine's premises +
  DispatchAt ⇒ DrainEnds" with the ~24–28 site functions) and `DRAINENDS-OUT.diff`.

**Left, in Main's order** (replicate's site to the end first; items of `DRAIN-ENDS.md` §1):
1. K2 `StaysMapped`. No lemma on mappedness exists yet; every use takes it as a premise. It needs three things:
   (a) a fact of the model, that a program step and a flush keep every byte mapped (a store writes a value;
   `Ent`'s `none` arises only from library calls);
   (b) `LibCalls.frame`, for unowned bytes outside `wr`;
   (c) a named obligation for the bytes in a call's `wr` (the contracts write values), unless each contract
   says so.
2. `CURRENT` kept from the parking (narrow `Bo i` after the start).
3. `pool_feet`'s `hpos`, `hret`, `hA`/`hB`, `h0F`, and the cycle `pool_feet` ↔ `OffPark` (the joint induction over
   time: `ParkHyp` up to the move).
4. Replicate's items 7–12 (`DRAIN-ENDS.md` §1), then POOL's setup in the thread model (Main, by name).
5. `JOBS-NO-PANIC.md` (FrozenP08, on Lucy) is now the table of the 71 sites: 40 have it, 31 do not yet.

## Step 2, twenty-fifth part (worker `ThreadPool24`, branch `a-threads3`; the changed modules built, not `all`)

**Done:**
- **Merge of fork main `5afccc9918`** (`935cc28f77`); `fix-place-index` changed nothing.
- **K2, `StaysMapped` replaced by a proof** (`60c7596067`, new `Pool/Mapped.lean`).
  - (a) a step of the program keeps every byte of data memory (`step1_kept`) and its entries give their bytes the
    values at its end (`moves_end`); a flush lands an entry of a buffer.
  - (b) a library call changes nothing off its `wr` and the library's bytes (`moves_frame`, from `LibCalls.frame`).
  - (c) the bytes in `wr`: every contract the pool's threads call under keeps data memory outside the library's bytes
    (`libCallAt_kept`: `__errno_location`, the futex, the start's calls, the allocator, all through `SavedOff`;
    `tlsCall_kept`; `memCallIn_kept`). Only `FatalEnd` does not, and it ends at a stop. So no new obligation: which
    contract a library step of the run is under is each thread's fact, one premise per move (`LibKeepsAt`).
  - `mapInv_run`: `X` mapped in memory at the start, no buffered entry unmapping it (`MapInv`), none of it the
    library's, stays so while each library step keeps it mapped; `MapInv.view` on every view.
  - `ParkInv`, `ParkRun`, `ParkHyp` ask the mappings and the accesses' `AccOk` only before the first stop
    (`NoStopBefore r T m`), as `frame` and `arr`. `parkInv_of` takes `MapInv`, `hown`, `LibKeepsAt`.
- **`CURRENT` kept along the parking path** (`8797973bc3`).
  - The load at 80 writes nothing: a walk from `tAtRo` (the bytes read-only; `Park.lean`'s `acc_nowr`) gives a step
    with no write (`accRo_cut`), so `step80` keeps any `F`, `CURRENT` included; `aCura` asks no `F` off it.
  - `ppos_run` carries `CURRENT` at each moment (`cur_next`): an own step keeps it (`curF`: it is in `F`;
    `curown`), another move by `kcur`. `ParkHyp.cura` (every moment from the parking) is gone; `cura0`, `kcur`,
    `curF`, `curown` in its place.
  - The narrowing of `Bo` after the start: a parking keeps `OffFp` of its own writes (`ParkWr`), not of the worker's
    `Bo` (which holds `StartWr`, so `CURRENT`). `ParkBo` is gone, `PoolBo` is `StartWr ∨ ParkWr`; `parkHyp_of` takes
    no `Bo`; `offHyp_of` asks `Bo` to hold `ParkWr`. The table's `Bo j` is unchanged: the others' footprints need
    only be off worker `i`'s `CURRENT` (`hapCur`), and `i`'s own steps are the parking path's.
  - `parkRun_of` gives `cura0`, `kcur`, `curown` from `hc0`, `hapCur` and `hcT` (`CURRENT` in the thread-local block,
    so `OwnApart`). Layout: `ParkLay.cur`, `ParkPool.curap`; `PoolApart.cnt`, `PoolApart.cur` with `hapC_of` and
    `hapCur_of`.

- **The joint induction over time, the parking half** (`5372c8ab3f`, `acc52349fc`, `c939366826`, and the commit of
  `offPark_at`). A horizon `N` on what comes from the others' footprints:
  - `ParkHyp`, `ParkRun`/`ParkPool`: the others' moves at `m` (`frame`, `kc`, `kcur`) for `m < N`, the array word
    at `m` (kept by the moves before `m`) for `m ≤ N`. `OffHyp`, `OffPark`, `OffBuf` (`m ≤ N`), `WorkerHyp.off`,
    `ParkBack`, `JoinsBounded` carry `N`; every lemma down to `poolInv_run_gen` takes the moment below `N`.
  - A worker's own step at `N` needs no move of the others at `N`: `ppos_quiet`, `ppos_quiet_run`, `park_quiet`
    (quiet up to `m ≤ N`); `off_quiet`, `off_footAt`, `off_foot_park` hold up to `N`.
  - `pool_feet` now asks `hOff` and `hPk` **per move**: at the horizon `M` from the footprints below `M`, used at the
    move `M`. So the table no longer needs the parkings' premises at every moment.
  - `offPark_at` (`ParkL`): `hPk`'s `OffPark … T N` from the footprints below `N` (`parkRun_of` with `hf` below `N`),
    the layout (`ParkLayAt`, `hapS`/`hapA`/`hapC`/`hapCur`, which `hapS_of`… give from `PoolApart`), K2 (`hI`) and,
    per parking, the count's base and `CURRENT`'s value there (`hpk`).

**Left, in Main's order:**
1. The joint induction, the rest:
   - `hOff`'s `OffHyp … M`: `OffHyp.frame` and the start's frame (`worker_off_start`, `start_buf`, `StartOffTo`) still
     ask every moment; give them the horizon as `ParkHyp.frame`, then an `offHyp_at` as `offPark_at`.
   - `hpos`: `wpos_upto` with `M ≤ N` needs `WorkerHyp … N` (its `frame` and `drain` still ask every moment: horizon
     them as `off`), `OffBuf … N` (from `off_foot`), `JoinsBounded … N` and `PoolAt` up to `M` (`poolInv_run_gen`
     with `N := M`, its `ParkBack … M` from `parkBack_of_off`).
   - `hpk`'s per-parking facts: the count's base (K7's) and `CURRENT`'s value at each parking, from the start's store
     at 35 and the loop's and `drain`'s footprints off `CURRENT` between parkings (the start line gives the store).
2. `hret`, `hA`/`hB`, `h0F`: site facts (`ret_foot` in the window; `drain_safe`, `site_keeps`; `Site0`/`JointSite`,
   `Thread0Off`), given at replicate's site (items 7–12).
3. Replicate's items 7–12 (`DRAIN-ENDS.md` §1), then POOL's setup in the thread model.

## Step 2, twenty-sixth part (worker `ThreadPool25`, branch `a-threads3`; the changed modules built, not `all`)

**Done:**
- **Merges**: fork main `035ed4f27a` (`eec46d044b`, `fix-place-index` changed nothing); a-thstart `57f8b1888b`
  (`81c1c5ca71`), with `startIn_of_safe` passing the new `StartBoxApart` (`fa94b84b06`).
- **The frames at the horizon** (`019ef53925`).
  - `OffHyp.frame`, `WorkerHyp.frame`: the loop frame the worker's own only where `NoStopBefore r T (m + 1)` and
    `m < N`; `WorkerHyp.drain` asks `drain` safe up to `M ≤ N` before the first stop.
  - The start's frame: `spos_step` takes the frame at its one move (`hfm`), `spos_run` and `worker_off_start_to` at
    a horizon `Nf`; the step at `m` is quiet from the frame below `m`, where it stands after needs the frame at `m`.
  - `start_quiet_to` takes the frame from the start's own rely (`hRW`), so `pool_feet`'s `hframe` for a worker in
    its start is now `hfK` (the frame among its kept bytes `K j`, layout: the frame is in `L.stack j`).
- **`offHyp_at`** (`7353ee5ac9`, `ParkL`): `ParkFeet` bundles what the parking path at `L` asks of the pool at the
  horizon (`parkRun_of`'s premises but each parking's count and `CURRENT`); `ParkFeet.pool` (a parking's
  `ParkPool`), `ParkFeet.frame` (the loop frame from the footprints below `N`); `offPark_at` takes `ParkFeet`;
  `offHyp_at` gives `hOff`.
- **`OffHyp` asks the start's statement up to `Ns`** (`ca4f3efafa`): `StartOffTo … Ns` with `N ≤ Ns`, not
  `StartOff` at every moment. `N` suffices for `worker_off` and `off_foot`; `off_quiet`/`off_footAt` also take
  `m < Ns`. A worker in its start at moment 0 has its statement only up to the move whose rely is known
  (`StartIn`), so this is what it can give. `worker_off_start` (unbounded) is gone. `pool_feet`'s `hOff` is
  `OffHyp … T M (M + 1)`.
- **`wpos_at`** (`bd75c51db4`, `Table`): `hpos` at `M` from each worker's `OffHyp … M M` and `WorkerHyp … M`
  (`workerHyp_of`): `wpos_upto` with `N := M`, `off_foot`, `OffHyp.buf0`, `poolInv_run_gen` at the horizon `M`.
  At `M = 0`, `hpos` is `wpos_zero` (no `OffHyp` needed: a worker in its start has no statement at horizon 0).

**Finding for `hpk` (the count's base and `CURRENT` at each parking):** the table's footprint is too coarse to give
them. A worker's own footprint (`WorkerFoot`) holds `Bo = StartWr ∨ ParkWr` at every place, and `StartWr` holds
`CURRENT` and the count. So they must come from the worker's places, as an induction along `WPos` (`wpos_step`):
- walked places keep everything off the frame (`WA`'s `F`), a load nothing, the join and the exit their word only;
- `drain`: a new clause, `drain` keeping `CURRENT` and the count (the site's obligation, as `drainW` keeps the frame
  words: `drainW_of_window` with `K` the frame words, `CURRENT` and the count);
- the parking path: `WorkerHyp.off`'s way back must also give `CURRENT` and the count as at the parking (`PPos`
  carries both: `cur_next`, `Cnt` with the held bit clear at 66/195);
- the start's end (`StartEnd.ready`: `current`, `count` `c + 2` with `c ≤ x0`); the bound `x + 2 < 2 ^ 63` needs
  `c + 4 < 2 ^ 63`, one more than `x0 + 3 < 2 ^ 63` gives: ask `x0 + 4 < 2 ^ 63` (the setup's `x0` is small);
- the others' moves by `hapCur`/`hapC` (K3), as `ParkRun.kcur`/`kc`.

The cycle: `WPos` up to `m` needs `WorkerHyp.off` at each parking `n₀ ≤ m`, which needs `ParkHyp` there, which needs
the count and `CURRENT` at `n₀`, which come from `WPos` before `n₀`. It is well founded (`n₀ ≤ m`), so the design:
- `OffFrom`'s parking case and `OffHyp.park`/`OffPark` take the words at the parking as a premise (`XAt n₀`: `CURRENT`
  the `Thread` plus 16, the count `x` with `2 ≤ x`, `x + 2 < 2 ^ 63`), so `offPark_at` needs no `hpk` for them;
- `wpos_upto` becomes a joint induction of `WPos m` and `C m`: the words at `m` (`XAt m`), or the worker on the
  parking path from `n₀ ≤ m` with `XAt n₀` (the path keeps `CURRENT`, `cur_next`, and the count is `x` plus the held
  bit, `Cnt`; at 66/195 and at 69 the bit is clear, so `XAt` again);
- `C`'s step at a walked place, the load, the join, the exit: the worker's step keeps everything off its frame, the
  entry word and `exited` (`Foot.lean`'s walks), the others' moves keep the words (`hapCur`, `hapC`, K3); in `drain`:
  the new clause; from the start's end: `SPos` again at `F := ¬ frame` from `StartEnd.ready` (its steps write the
  frame only).

Done of it (`aa0f2c78ee`): `quiet_in`, `quiet_join`, `quiet_exit` (`Foot.lean`: the step keeps every byte off its
writes, whatever the buffer holds; the walked segments' is `stepAt_run` with `WA`'s `F`), `ppos_back_cnt` (at 66/195
the count is the base), `park_start` also gives the count at the parking, `park_back_words` (back from a parking: the
count as at the parking, `CURRENT` the `Thread` plus 16). Merged fork main `7790d8aef2` (land42) at `3cbce3fbd7`.
The open question of the design is where the count's address lives: `OffFrom`/`WPos` know `cura` (the `CURRENT`
word's address) but not the `Thread` `L.record i`; either a parameter (ripples through `WPos`, `JPos`, `OffFrom`) or
`XAt` phrased as "the count at the `CURRENT` word's value minus 16".

**Left:** done in the twenty-seventh part (above), except item 2, which carries over.

## Step 2, twenty-seventh part (worker `ThreadPool26`, branch `a-threads3`; every Threads module built, not `all`)

**Done:**
- **Merges**: fork main `ca141f0270` (`45bad11862`) and `821827f405` (`e41a590c11`), a-thstart `0722030a01` (the TLS
  contract at glibc's entry, `20afe2fa19`); `fix-place-index` changed nothing. Main landed `6bb443030e` (this line and
  a-thstart together).
- **`CURRENT` and the count along the worker's places** (`14ae3ed27d`; Main's ruling: option C, a parameter `cv`, the
  value `CURRENT` holds, the `Thread` plus 16).
  - `XAt r i cura cv m` (Position): `CURRENT` holds `cv`, the count at `cv - 16` is `x` with `2 ≤ x`,
    `x + 2 < 2 ^ 63`. `XB` its bytes; `XAt.keep`, `XAt.quiet`, `XAt.run`; `keeps_locked` (a locked step keeps every
    byte off its word).
  - `OffFrom`'s parking case, every walked constructor of `WPos` and `JPos`, `ParkBack`, `OffPark`, `OffHyp.park` carry
    or take `XAt`; `WorkerHyp.off`'s way back gives it. `wpos_step` carries it, so `wpos_upto` is one induction over time
    of place and words (`wpos_zero`/`wpos_upto` take `hx0`: the words at a walked place at moment 0).
  - `WorkerHyp` gains `xF` (layout: the words off the frame and the pool's two words), `xown`, `kx` (the others keep
    them below the horizon) and **`drainX`: `drain` keeps `CURRENT` and the count, the site's obligation, named** (as
    `drainW` for the frame words).
  - `OffHyp` gains `x0w`, `xF`, `xown`, `kx`; its start branch asks the start's `Thread` `t` with `t + 16 = cv` and
    **`x0 + 4 < 2 ^ 63` (the pool line's own premise; `StartSafe` unchanged)**; its parking-path branch `cur + 16 = cv`.
  - Off: `ppos_back_words`, `xat_of`, `cv_of_park`, `start_words` (from `StartEnd.ready`: `CURRENT` = `t + 16`, count
    `c + 2`, `c ≤ x0`, then `SPos` at the bytes off the frame). `worker_off` gives the words back on all three paths.
  - At `L` (ParkL): `cv := L.record i + 16` (`XAtL`); `XAtL.park` gives `ParkFeet.pool`'s count and `CURRENT`, so
    **`offPark_at`'s `hpk` is now only "running with its block"**; `ParkFeet.kx`, `ParkFeet.xown` from `hapC`, `hapCur`,
    `hcown`, `OwnApart`. `offHyp_at` asks `x0w`, `xF`; its start premise is named `OffStartL` (`6bb443030e`).
  - Build cost (cpu s before/after): Position 6.3/4.8, Off 19.2/19.9, OffPool 5.3/4.4, Joins 8.6/5.9, Table 3.2/2.7,
    ParkL 4.5/4.3.
- **`pool_feet` driven at `L`** (`5d99e3dc15`, new `Pool/FeetL.lean`): `pool_feet_at`, `hPk` by `offPark_at`, `hOff` by
  `offHyp_at` (`OffStartL … (M + 1)`), `hpos` by `wpos_at` (`OffHyp … M M` for every worker). Asked per move, from
  the footprints below it: `hPF` (`ParkFeet … M`), `hS0`/`hS1` (`OffStartL` up to `M`, and up to `M + 1` for a
  worker not in its start at moment 0), `hW` (`WorkerHyp … M`, from `workerHyp_of` with the site's `drain`, `drainW`,
  `drainX`).

**Left, in Main's order:**
1. `pool_feet_at`'s per-move premises: `hS0` for a worker in its start at moment 0 (`StartIn` gives `StartOffTo … 0
   (m + 1)` given its rely up to `m`; the rely below `M` is `feet_starts`' from the footprints below `M`, so lift
   that out of `pool_feet` or give `OffStartL` from `StartIn` there); `hPF` (a `ParkFeet` constructor: `hf` is the
   footprints below `M`, the rest static); `hW`'s `drain`/`drainW`/`drainX` at replicate: `repl_worker_drain_disp`
   (`SiteRepl`) is generic in `K`, so `drainX` is its second half at `K := XB cura cv` as `drainW` is at
   `K := FWordByte sp`; left are its layout premises for `XB` (`hKf`, `hKc`, `hKw`: the words off `drain`'s frame and
   stack, the counter and the claims' regions) and `hKl` (`ParkFeet.xown`).
2. `hret`, `hA`/`hB`, `h0F` at replicate's site (`ret_foot` in the window; `site_keeps`; `Site0`/`JointSite`,
   `Thread0Off`), then replicate's items 7–12 (`DRAIN-ENDS.md` §1), then POOL's setup in the thread model.

Item 1 done in the twenty-eighth part (below); item 2 carries over, with its plan there.

## Step 2, twenty-eighth part (worker `ThreadPool27`, branch `a-threads3`; every Threads module built, not `all`)

**Done:**
- **Merges**: fork main `247bd4f156` (the joint landing, `7649a6d4f2`), a-thstart `3cabe63721` (`BoxLive` at the TLS
  stub, `7c6af01f2a`); `fix-place-index` changed nothing. Nothing in `Pool/` needed a change for either.
- **`pool_feet_at` asks nothing per move** (`a25f8e19a2`):
  - `hPF` is `ParkFeet` at horizon 0 per worker (`hPF0`); `ParkFeet.up` gives it at `M` from the footprints below `M`
    and their apartness there.
  - `hS0`/`hS1`: a worker not in its start at moment 0 and not at a walked place is on the parking path (`hPS0`,
    `ParkStart0`, split out of `OffStartL`). A worker in its start: `StartIn` now names its `Thread` `t` and asks
    `x0 + 4 < 2 ^ 63` (`startIn_of_safe` takes that room), so `OffStartL … (m + 1)` is `StartIn` at its rely up to `m`,
    which `startRl_move` (split out of `feet_starts`) gives from the footprints below `m + 1` (`poolWf_startK`, split
    out of `pool_feet`). `hpos` at moment 0 is `wpos_zero` (no `OffHyp` there). At `L`, `F j := OffFs …` and
    `tp j := L.record j`, so `hnf`, `hFf`, `hFB`, `hb0` are derived.
  - `hW`: `workerHyp_of` takes the site's `DrainHyp` and `WordsOff`.
- **The table within a horizon** (`acf514be4c`). **Finding:** `pool_feet` cannot hold for every moment at a site:
  after the next opening a worker's `drain` runs another site's job, whose safety (`WorkerHyp.drain`) the site
  cannot give, and the apartness premises (`hap0`, `hapW`, `h0S` …) fail there. So:
  - `PoolWf Hz T …` takes a horizon `Hz` (closed downwards `hHd`, within the first stop `hHz`) in place of
    `NoStopBefore`; past it the footprint is every byte. `hz_le`. For a site, `Hz m` is "before the first stop and no
    opening in `(b, m]`" (`b` thread 0's first `out`).
  - `ParkFeet`'s and `parkRun_of`'s `hapS`, `hapA`, `hapC`, `hapCur` are asked below their horizon `N` only (they
    were used only there). `WorkerHyp.drainW`/`drainX` and `DrainHyp` are asked below `N`.
  - `pool_feet_at`: `hDr` gives `DrainHyp … M` at each `M` within `Hz` **from the footprints below `M`** (drain's rely
    up to `M` comes from them: this is the shape in which the site's pieces can give it inside the one induction).
    The parking path's apartness is `hapS_of` … `hapCur_of` from `PoolApart` and `h0S` … `hDU` (thread 0's footprint
    and `drain`'s writes apart from the workers' stacks, the array word, the counts, `CURRENT`); `hapW` is `hapW_of`.

**Finding for part 2 (`hA`/`hB`/`hret`/`h0F`, the joint induction with the site):** the site's window machinery
(`site_keeps`, `site_dispatch`) and `pool_feet` are two separate inductions over time, each needing the other's
conclusion below the move (the window's `hC` needs `WPos`, which needs `DrainHyp` up to the move, which needs `drain`'s
rely, which needs the window's footprints). They must become one. The plan: `pool_feet` is the one induction, with
`In'` = the dispatch's `InD` (workers and thread 0 in `drain`) or thread 0's `Q`, `Rl'` = `site_keeps`' `Rl'` (`KC`
kept, `NoRd`, `RelyRest`; `Rq` for thread 0), `hA` from `entry_rd`/`rd_foot` (as `site_keeps`' `hA`), `hB` from
`site_keeps`' keep step (to split out of it, as `startRl_move` out of `feet_starts`), `Dw j m` = `WrD`/`WrE` of the
window, `W0 m` = `Wo 0 m` in the window and `Thread0Off`'s footprint outside, `hDr` from `entry_rd` at the relies up to
`M`, `hret` = `ret_foot`, and the counter's `CtrUp` carried as `site_keeps` carries it (`hG`). **Blocker inside the
plan:** `site_keeps`' rely has `NoRd` (no other thread reads what a claim's library calls write, `Atomic`'s
`NoReadOn`), which needs the movers' read sets; `pool_feet`'s table tracks writes only (`FootAt … (fun _ ↦ True)`).
So the table needs a read part (`PoolRd`: a walked place's reads are `wpos_foot`'s; `drain`'s `RdAt`; thread 0's `Ro`;
the paths not walked and a worker's start have no tracked reads today: `workers_hC`'s `hrd` and `start_foot`'s `True`,
named premises until their walks track reads, the start's from the start line).

- **The table's reads** (the commit after `bd1fa805cb`): `PoolRd Hz T Ro R0` (thread 0 `R0`, a worker `Ro`, every
  byte past the horizon); `feet_starts` takes a read table `Rf` and a start's reads `hRs`; `startMove_of_feet`,
  `startRl_move` any read table; `pool_feet` concludes `FootAt … (PoolWf …) (PoolRd …)`, asking a walked place's reads
  in `Ro` (`hRw`: the loop frame, the generation, the entry word) and, named since their walks do not track reads, a
  start's (`hRs`) and a path not walked' (`hrd`, as `workers_hC`'s); `hret` and `h0F` give reads `Ro j m`, `R0 m`.
  `ParkFeet` still takes the footprints without reads (`mono`).

**Left, in Main's order:**
1. The joint induction at replicate as above: `hA`, `hB` (split `site_keeps`' keep step), `hDr` (`entry_rd`,
   `drainW_of_window`/`drainX` at `K := XB …`: `hKf` from `ParkLayAt`'s `aCura`/`aCount` (the words off the worker's
   stack) and `drain`'s stack inside `L.stack i`; `hKc`, `hKw` layout; `hKl` = `ParkFeet.xown`), `hret`, `h0F`, the
   horizon `Hz`, `Ro`/`R0` (`drain`'s `RdAt`, thread 0's window `Ro 0`); then replicate's items 7–12 (`DRAIN-ENDS.md`
   §1), then POOL's setup in the thread model.
   Two things the plan needs first, read off `site_keeps`' proof: (a) its keep step `hB'` (`KC` kept, `NoRd`,
   `RelyRest` at a move, from the footprints in the window below it and the mover's) uses `CtrUp r ctr a m`, which
   `site_keeps` gets from the footprints below `m` **and `XOn`** (of a thread's `lock xadd`s only the last starts past
   the tasks), carried in its `Ft` beside `FootAt`; so split `hB'` out as a lemma taking `CtrUp … (m + 1)` as a
   premise, and (b) let `feet_starts`/`pool_feet` carry an extra fact per thread and move beside `FootAt` (`Ex j m`;
   at a site `In j m → XOn …`, given by `hA` in a phase and trivially out of it), so `pool_feet`'s `Gm M` can hold
   `CtrUp r ctr a M` (`hG`, as `site_keeps`' `hG`). Then in the window `Dw j m` is `WrD`/`WrE` and a worker out of
   `drain` writes `WorkerOwn`, so `site_keeps`' `hCo`/`hCr` become layout: `KC`/`SW` apart from `WorkerOwn` and
   from `Ro`.

The joint induction and `hret`/`hA`/`hB`/`hDr`/`h0F` are done in the twenty-ninth part (below).

## Step 2, twenty-ninth part (worker `ThreadPool28`, branch `a-threads3`; every Threads module built, not `all`)

**Done:**
- **Merge**: a-thstart `d26389a5c3` (`b4d640a901`; `StartBox`/`StartClosure` `dpMapped`/`dpNoWrap`, `StartAt.atShim`).
  Fork main was already in; `Pool/` needed no change.
- **The table carries a fact per move; `site_keeps`' step split out** (`592cd6e9ec`):
  - `feet_starts`, `pool_feet`, `pool_feet_at` carry `Ex j m` beside `FootAt` (`FeetBelow`: the footprints and `Ex`
    below a move, the premises' induction hypothesis). `hA` gives `Ex` in the phases with their own rely, `hEo` out
    of them; `hB` sees the mover's. A start in `In'` is handled by `hA`.
  - `ctrUp_feet` (the counter's bound and bytes mapped, from the movers' footprints and `XOn`), `site_keep_step` (one
    thread's rely at one move, **taking `CtrUp … (m + 1)` as a premise**), `wrS_ctr`, `site_rely_at` (the step at the
    site's `WrS`/`RdS`; it derives `CtrUp` itself from the footprints below and the mover's).
- **One induction: `site_feet`** (`a26789538d`, new `Pool/SiteFeet.lean`): `pool_feet_at` at a site's pieces within
  the horizon `m < b` (no worker at a stop entry before `b`, `hNS`). Named by equations: `Dw` (`WrD` in `drain`,
  `WrE` after it), `W0` (`Wo0` or thread 0's `Dw`), the reads `Rt`/`R0` (`RdAt` in `drain`, `RoW`/`Ro0` out of it),
  `Ex` (in `drain`: `drain`'s own footprint and `XOn`), the site's `Wo`/`Ro` (thread 0's `Wo0`/`Ro0`, a worker's
  `WorkerOwn`/`RoW`). `hcv`: the table and `Ex` give the site's `WrS`/`RdS` at a move of the window. Derived:
  `hA` (`entry_rd`/`rd_foot` in `drain`; `hAq` in `Q`), `hB` (`site_rely_at`; `hBq`), `hDr` (`entry_rd` with the rely
  from the footprints below `M`; `drainW`/`drainX` by `keep_of_safeRd`), `hdr` (from `hent`), `hret` (`ret_foot`),
  `h0F` (`h0o`), `hEo`. Concludes the table with `Ex`, `CtrUp r ctr a b`, each thread's `SafeRd` up to every
  `M ≤ b`, and `Q`'s rely. What `site_dispatch` asked of the threads out of `drain` (`hC`) now comes from the table.
- **The words `drain` keeps, from the layout** (`c5c6373a9f`): `WorkerWords` (a worker's stack, thread-local block,
  `Thread`'s count), `words_in` (the loop frame's words, `CURRENT`, the count are its own, by `ParkFeet`'s
  `ParkLayAt`), `words_not_own` (off its claims' stack, `Own`, by `aCura`/`aCount`); the library's never by
  `ParkFeet` (`hOA`, `hcown`). `site_feet` asks `hXsp` (a worker's `drain` entered at RSP `sp - 8`), `hS200`, `hOwnS`
  (its claims' stack in its stack), `hcw`/`hWw` (the counter and the claims' bytes off `WorkerWords`).
  **Clean cutover**: `site_keeps`, `site_dispatch`, `drain_of_window`, `drainW_of_window`, `repl_worker_drain_disp`,
  `SiteC.lean` (`worker_hC`, `workers_hC`, `site_hC`), `workers_hoff`, `ReplSite`'s `fword_*` removed.
- **`site_apart`** (`6111a7c053`): `site_feet`'s `hCo`, `hCr`, `hCc` from the layout (thread 0's as `site0_apart`'s,
  a worker's `WorkerOwn`/`RoW` apart from the others' `KR`, the claims' bytes, the counter, the others' stacks).
- **`WPos.ret` remembers its `drain`** (`100814a3b8`): `RetFrom` (entered at `n` from the loop, first ended at `e`, no
  step since), set by `ready_drain`, kept while the worker does not step, passed through `WLater` to `pool_feet`'s
  `hret`; `ret_foot` takes the buffer at `e`. So `site_feet` needs no exit premise: only `hent`.

**`site_feet`'s named premises left (the site's, replicate's first):**
- `hent`: a worker at `drain`'s entry (`AtDrain`) at `n' < b` is a thread of the dispatch (`D j`), entering there
  (`n j = n'`) with that data (`X j`). With `D`/`n`/`X` chosen canonically (the workers that enter `drain` before `b`,
  their first entry) it needs: no worker enters `drain` twice before `b` and none before the opening (the
  generation: after its exit a worker spins on the generation, which changes only at the next opening; at `S0` no
  worker is in `drain`). From `PoolAt`/`GenSite`, the joins' balance. [INFERENCE] 200–400 lines, `Pool/Joins.lean`.
- `E` (`SiteEntry` per thread of the dispatch at its entry: the site's layout at `X j`, `relyR` at the entry),
  `hbuf` (its buffer at the entry: a worker's loop frame, `DrainHyp.drain`'s `BufIn`), `ha`, `hrunK`.
- thread 0: `hAq` = `site0_q`, `hBq` = `site0_rely` (their premises: `DRAIN-ENDS.md` item 7), `h0o` (thread 0 out of
  `drain` and `Q`: the opening code 95–108 before `s`, `h0C`, not walked), `Wo0`/`Ro0`.
- the layout: `hl` (`DispLay`), `hXsp`, `hS200`, `hOwnS`, `hcw`, `hWw`, `site_apart`'s premises, `hB0`, `hBc`, `hDw`,
  `h0S` … `hDU` (instantiated at `Dw`/`W0`), `hPA`, `hPF0`; `hc0`/`hm0` (`ctr_window_start`), `hJs`, `hroom`
  (`repl_room`), `sh`/`hrun` at replicate: `repl_shape (repl_cell (E j hD).hs)`, `hoff _ (repl_cell (E j hD).hs)`.
- the pool's (unchanged from `pool_feet_at`): `hPS0`, `hS`, the reads `hRs`/`hRw`/`hrd`/`hXR`, `hmX`, …

**Next, in Main's order:** `hent` (above); then the rest of replicate's items 7–12 (`DRAIN-ENDS.md` §1) against
`site_feet`: 7 (thread 0: `site0_q`'s premises, `h0o`), 8 (the workers' `E`, `StartOff`, `RefusedOff`, `hrd`), 9
(`GenSite`, `hsite`, `WordsOff`, `hc0`/`hm0`, `DispLay`), 10–11, 12 (`DrainEnds` from `site_feet`'s conclusion at `b`
thread 0's first `out`), then POOL's setup.

## Step 2, thirtieth part (worker `ThreadPool29`, branch `a-threads3`; every Threads module built, not `all`)

**Done:**
- **Merge**: fork main `eba79cfde6` (`18236878054a`). `fix-place-index` changed nothing, and `Pool/` needed no change.
- **`repl_site_feet`** (`25b1ca239f`, `Pool/ReplFeet.lean`): `site_feet` at replicate's job, stated as a theorem. Each
  drain's `Shape` is `repl_shape`, its claims' run is `hoff` at its cell (`repl_cell (E u hD).hs`), and the counter's
  room is `repl_room hw hU48`. The premises fit.
- **Finding: `hent` was false.** A worker can join one dispatch twice. It reads the generation `g₁` before the
  opening's bump lands and is delayed. The opening's `0` lands, so its join succeeds, and it runs `drain` on the new
  job and exits (R13 = `g₁`). It then reads the bumped `g₂ ≠ g₁` and joins again while the entry word is still
  open. TSO allows this: the generation is read before the bump lands, the entry word after the `0` lands. This is
  harmless in the real code. The job is written before the Release store that opens the entry word. The second drain
  reads the same job and takes only the tasks left on the counter; its load sees the counter at or past the tasks,
  so it fetches nothing (the case `CounterRoom`'s docstring names). `exited = joins` counts both. No trusted text
  assumes one join per worker (checked: `Waited`, `AllLeft`, `OthersWait`, `EndMem`, `QuietOpen`, `QuietWait`,
  `Woken`, `OthersOpen`, `WorkerIdsSet`, `DrainEnds`). `Waited`'s docstring says "`j` workers joined", but `j`
  counts joins; Main passed that wording to the plan owner. `IN_TASK` is set once in `worker_main` and `drain` never
  touches it. The NTT `SCRATCH` borrow ends inside each claim. In Lean each drain has its own `SiteEntry`, so nothing
  assumes a first entry.
- **Drains indexed by drain** (`bdcc6054f9`): drain `u` is thread `th u`'s, entered at `n u` with `X u` (`InD`,
  `KpD`, `WrS`, `RdS`, `DispLay` with `th`, `site_rely_at`, `site_keep_step`, `wrS_ctr`, `site_noRead`,
  `site0_apart`, `site0_q`, `ret_foot`, `site_feet`, `repl_site_feet`). The apartness premises are between drains of
  different threads (`th i ≠ th j`). The counter's bound counts drains in a finite set `U` (`overAt`, `ctr_bound`,
  `ctrUp_of`, `ctrUp_feet`; `hroom : tasks + 4096 (|U| + 2) ≤ 2^64`, `repl_room` for `|U| ≤ 2^48`). A worker's
  arrival at `drain`'s entry by its own step (`Arr`, `Position.lean`) is recorded by `WPos.drain`, `JPos.drain`,
  `RetFrom`, `WLater`, `DrainHyp` and `WorkerHyp`. `site_feet`'s `hent` asks only of arrivals. The table holds each
  drain a thread runs at a move, so no premise says that a thread runs one drain at a time.
- **`double_join`** (`03d4e92c8f`, `Pool/DoubleJoin.lean`): the positive example. One worker (`T = 2`) joins,
  exits, joins and exits again; `Balance` holds throughout, and at the end `exited = joins = 2`.
- **`site0_q` concludes `site_feet`'s `hAq`** (the commit after `03d4e92c8f`): for a phase `Q` of thread 0 alone
  (`hQj`), in the `∃ u` form. `hBq` is `site0_rely` at `Wr m := WrS … (r.who m) m` with `Rq 0 m` the implication
  `site0_q`'s `hRq` unfolds (its premises `hKo`, `hLo`, `hSo`, `hSw`, `hwk`, `hent`: item 7).

**`site_feet`'s drain premises left:**
- `hent` (arrival form) and `hU` (`D u → u ∈ U`) with `|U| ≤ 2^48`. Plan: take `D` canonically as thread 0's drain
  plus each worker's arrival in `[a, b)`, `u` encoding `(j, n')`. The bound needs the arrivals to inject into the
  joins: at most 4 per worker while the entry word is open (`worker_joins_le`), so `|U| ≤ 4 (T - 1) + 1`. The
  injection needs a join between two recorded arrivals. Make `WPos.into`/`WPos.drain` record "the first arrival
  after the join at `s`" (`.into` is created at the join's step, where the thread stands at 202, not at `drain`'s
  label), so that `hent` is asked only of such arrivals. It also needs `a ≤ n'`: no worker arrives at `drain` before
  the opening (the setup's `S0`). [INFERENCE] 300–600 lines.

**Next:** the `hent`/`hU` plan above; then replicate's items 7–12 against `site_feet` as in the twenty-ninth part's
list (7: `site0_rely`'s `hKo`/`hLo`/`hSo`/`hSw`/`hwk`, `h0o`; 8; 9; 10–11; 12), then POOL's setup.

## Step 2, thirty-first part (worker `ThreadPool30`, branch `a-threads3`; every Threads module built, not `all`)

**Done:**
- **Merges**: fork main `4e24845cd0` (`e94f61c08a`); a-thstart `af16639959` (`98fc1932dd`: `Lift.step_lib_nolib`,
  `Lift.step_lib_post`; the HANDOFF conflict in the start line's section takes a-thstart's text). `Pool/` needed no
  change for either.
- **First arrivals** (`429e3e5659`). `EntArr k r p sp cura q56 i s n`: worker `i` stands at `drain`'s entry at `n`
  by its own step, with `WRegs` and R12 as at its step at `s` (`r12At`). `FirstArr … i n`: a join at `s < n`, an
  `EntArr` at `n`, none in `(s, n)`. `WPos.into` and `JPos.into` carry the join `sj` and "no `EntArr` in
  `(sj, m]`", and walk to `DrainR … (r12At r i sj) true` (`into202` now keeps R12; `zf_eval`, `DrainR` moved to
  `Position.lean`). `ready_into`/`ready_intoJ` first test the state (`arrive_or`): at `drain`'s entry with those
  registers it is the first arrival, whatever the walk says; else the walk goes on, or its end contradicts. So
  `WPos.drain`, `JPos.drain`, `RetFrom` (now with `cura q56`), `WLater`, `WorkerHyp`/`DrainHyp` (now with `q56`)
  and `site_feet`'s `hent` take `FirstArr` instead of `Arr`.
- **Canonical drains** (`Pool/Arrivals.lean`). `Drains … T b u`: `u = 0` (thread 0's) or `u = j + n T` with
  `1 ≤ j < T`, `n < b` and `WArr` (worker `j`'s first arrival at `n`). `drTh T u = u % T`; `drN T n0 u` (`n0` for
  `0`, else `u / T`); `drX r T n0 X0 u`. `drains_hent`, `drains_ge` (`a ≤ n0`, no worker joins before `a`),
  `drains_th`, `drains_le`, `drains_mem` into `drainsSet … T b`, `drainsSet_card` (`≤ 1 + (T - 1) c` when each
  worker joins at most `c` times below `b - 1`; `firstArr_tag`: two first arrivals after one join are one),
  `drains_card` (`≤ 2^48` for `c = 5`, `T < 2^32`). `FourJoins r p T N` (at most four joins of a worker in a stretch
  below `N` where the entry word stays open), `fourJoins_of` (`worker_joins_le`), `fourJoins_zero`,
  `joins_window_le` (at most five before `B ≤ N`, the joins there in one open stretch from `a`).
- **The count inside the induction.** The bound needs the workers' places, which need `drain`'s rely, which needs
  the counter's room, which needs the count. So `pool_feet_at` now counts at each horizon by strong induction:
  `hDr` at `M` gets `FourJoins` below `M`, `hB` at `m` gets it at `m`, and it concludes `FourJoins` at each
  `M < b` as well. `site_rely_at` and `ctrUp_feet` ask `U` only up to the move. `site_feet` takes `hDs` (the drains
  among `Drains`, thread 0's is drain `0`), `hnD` (`n u = drN L.T (n 0) u`), `hjw` (a worker's joins before `b`:
  at or after `a`, the entry word open from `a` to them) and `hroom` (room for `2^48 + 2` batches, `repl_room hw
  le_rfl`); `hU` and `U` are gone. At move `m` it uses `drainsSet … (m + 1)`.

- **The window, one premise** (the commit after `97e64c90b9`). `JoinsUpTo` is a structure: `four` (as above) and
  `opn` (a worker joins only where the entry word is open: `worker_wstep`, `join_step`; `joinsUpTo_of` proves both).
  `OpenWindow r p a b`: before `b` the entry word is open only from `a` on, in one stretch. `site_feet` takes
  `hwin : OpenWindow r L.p a b` and `ha0 : a ≤ n 0` in place of `hjw` and `ha`; `drains_start` gives `a ≤ n u` at
  each move from `JoinsUpTo` there (so `site_rely_at` takes `hKp` up to the move).

**Left of `site_feet`'s drain premises at replicate:** `hwin` (thread 0's opening store of `0` lands at `a` or
later, the entry word is closed before `a` and after thread 0's close until `b`: item 9, `GenSite`'s neighbours) and
`ha0`; with `D := Drains`, `th := drTh L.T`, `n := drN L.T n0`, `X := drX r L.T n0 X0` the rest is `drains_*`.

- **Item 7, pieces** (`c836e037f1` and the next commit): `others_apart` (`Site0Run`: `hKo`/`hKw` from the layout,
  bytes `Z` apart from a worker's own footprint, the entry buffers, the other drains' stacks, the claims' bytes, the
  counter); `notOwn_of` (`Run.lean`: `hLo`/`hLw` from live blocks, the image, `OwnApart`; `site_feet`'s `hlo` uses
  it); `foot_still` (`WFoot`: `h0o` before thread 0's first step, from its buffer at `S0`; `S0` has thread 0 at the
  opening `o`, whose step is the store, so `h0o` is only `[0, s)` — `Q` covers `[s, n 0)` and `[e₀, b)`, `InD`
  `[n 0, e₀)`).
- **K2, `hSo`/`hSw`/`hJs` (`SomeOn`)**: the trusted clauses are in (the library-model change, `LibModel2`):
  `LibContracts.mapsKept` (`MapsKept`, a call unmaps no byte it does not own after) and `SpawnOk` (the same of
  `pthread_create`, a premise of `DrainEnds` and `StartSafe`). Examples: `LibExamples.lean`. Next: `LibKeepsAt` at
  every move from them and `LibCalls.frame`, then `mapInv_run` gives `SomeOn`.

**Next:** item 7's `hwk` (`Woken`: the start line's `once_mem`/`once_buf`) and `hSo`/`hSw` after MAPSWR; item 9
(`OpenWindow`, `GenSite`, `hsite`, `WordsOff`, `hc0`/`hm0`, `DispLay`); 8; 10–12; POOL's setup.

## Step 2, thirty-second part (worker `ThreadPool31`, branch `a-threads3`; every Threads module built, not `all`)

**Done:**
- **Merge**: fork main `feb99ea1e0` (a-threads3 `fd3957966c` and a-thstart `d48987a74a` landed). `fix-place-index`
  changed nothing, and `Pool/` needed no change. The module list gains `Start.LzCalls`, `Start.LzRun`,
  `Start.Stage17` and `Pool.Keep0` (`/tmp/tp31-mods` on Lucy).
- **`GenSite r p N`, with a horizon** (`ec48a4b40d`): `once` and `entry0` are asked only at moves below `N`.
  `poolInv_run_loop`, `poolInv_run_gen` and `wpos_at` ask `hsite` below their horizon. `pool_feet_at`, `site_feet`
  and `repl_site_feet` ask `hgen` at each horizon `M < b` and `hsite` at each move `m < b`, each seeing the table
  below (`FeetBelow`, at `hsite` the move `m` included). After the window thread 0 runs other code, so a site can
  give them only inside it.
- **`Lift.can_step_grp`**: `can_step_buf2` with the buffer's shape after the step (as it was, or one group more,
  off `F`). `can_step_buf2` follows from it, and its statement is unchanged. ThreadStart25 was told.
- **Thread 0's steps keep `PoolAt` (item 9's `hsite`)** (`0ca818729e` and the next commit; new `Pool/Keep0.lean`):
  `keep0_grp`/`keep0_quiet`/`keep0_foot` (a step that keeps the words on its view, the words not the library's),
  `keep0_open` (a step of `QuietOpen`'s walk), `keep0_wait` (a step of `QuietWait`'s walk: no write, or a locked access
  that leaves the entry word or closes it with its joins, `poolInv_close0` split out of `close_step0`). `site0_pos`
  (`Site0Run.lean`, split out of `site0_q`): where thread 0 stands in `Q` (`OpenPos`, `WaitPos`). `site0_keep`:
  `site_feet`'s new `hsiteQ`. `site_feet` now splits `hsite`:
  - in `Q`, `hsiteQ` (in `hAq`'s form; the rely from the table by `hBq`);
  - in thread 0's `drain`, derived from `Ex` with `hDw0` (what its `drain` writes is apart from the words) and
    `hlw0` (`WordsOff r L.p 0`);
  - left: `hsite` at moves before `s`, out of `Q` and of `drain`: the opening's stores (`opening_off`,
    `opening_exited`, `opening_entry`, `Pool/Store.lean`) and thread 0's code before them (POOL's setup, the previous
    site's code).
  `open_wake` asks `hBW` only at moves that are not thread 0's step.
  `site0_keep`'s premises are internal and come from the layout: `hlw`, `hWa`, `hWk`, `hWl` and `hE` (the opening's
  writes, the wake's stack and its `errno` word, and what `drain` left are apart from the words).

**Next:** `GenSite` at each horizon from the same phases (`entry0` holds in `Q` and in `drain` as `hsite` does,
since no such step changes the entry word but the close; `once` needs that no worker writes the generation, from
`PoolWf`, and that thread 0 bumps it once per window); `hsite` before `s` from `Store0` with `BufC`'s shape; then
`OpenWindow`, `hc0`/`hm0` (`ctr_window_start`), `WordsOff`, `DispLay` (item 9); item 7's `hwk` and `hSo`/`hSw`
(after a-libmodel lands); 8; 10–12; POOL's setup.

## Step 2, thirty-third part (worker `ThreadPool32`, branch `a-threads3`; every Threads module built, not `all`)

**Done:**
- **`Keep0At r p T m`** (`Pool/Keep0.lean`): thread 0's step keeps `PoolAt` and changes the entry word only to a
  closed one (`Entry0At`, with no invariant asked: `GenSite` is needed before the invariant is known). `keep0_grp`,
  `keep0_quiet`, `keep0_foot`, `keep0_open`, `keep0_wait` and `site0_keep` now conclude it (no `hinv` argument).
- **`GenSite.entry0` from the phases** (`site_feet`, `repl_site_feet`): `hgen` is gone. `GenSite` at each horizon is
  built inside `site_feet` from `honce` (the `once` clause, still a premise), `hgs` (`start`) and `entry0`: in `Q` by
  `hsiteQ` (now `Keep0At`), in thread 0's `drain` by `keep0_foot` with `hDw0`/`hlw0`, elsewhere by the new `hent0`
  (asked, like `hsite`, only of thread 0's steps out of `Q` and of `drain`).
- **`once`: `QuietOpen` does not give it.** Its `quiet` lets the opening's walk take the atomic access to the
  generation any number of times. Main's ruling: an internal per-site premise, no trusted change.
  `OpenOnceGen r p s e` (`SiteFeet.lean`): of thread 0's steps in `[s, e)` at most one moves the generation.
  `genOnce_of` gives `honce` at a horizon `N` from the previous window's `GenSite r p a` (`hpre`), the entry word
  closed at `a` (`hca`), the generation moving from `a` on only at thread 0's steps in `[s, e)` (`hmv`) and
  `OpenOnceGen`. `word_still`/`gen_still`: a move within its mover's footprint apart from a word (the word none of
  the library's) leaves it, so `hmv` is the table's footprints apart from the generation but thread 0's in `[s, e)`.
- **`repl_lockGen`** (`ReplFeet.lean`, `decide +kernel`): of `replicate`'s 433 directives the only locked one on
  `(%r14)` is the opening's `lock incq` at 96. Seen by `#eval` (not kernel-checked): the back edges into `[0, 96]`
  (284 to 82, 291 to 87) are the lock-at-76 retry paths before the opening; the wake loop (238–259, back to 105) has
  no locked instruction.

**How each internal premise is to be discharged** (the plan owner's rule: at P.02's host or at the record; routes,
not yet proved, but `repl_lockGen`):
- `hDw0`, `hE`: `drain`'s writes (`WrD`/`WrE`, the job's `regionsW`, its stack, the counter, `B 0`) apart from the
  pool's words: `DispLay`'s apartness with `PoolThere.apart`/`far` (the pool is `PoolMem`, off the claims' bytes).
- `hlw0`, `hlw` (and `WordsOff` of the workers): `wordsOff_of_block`/`wordsOff_of_live`, the pool a live block
  (`PoolThere.live`) in every state, each in order (`hok`).
- `hWa`: `priv` is `fun _ ↦ False` at `replicate` (`FnDispatch`); the return slot is below the frame, the
  generation at offset 0: `poolBytes` layout arithmetic (`gen_apart`-like, `bv_omega`).
- `hWk`: a started worker's parker word is in the workers' array (`wp`), apart from the `Pool` (`PoolLive`).
- `hWl`: the futex wake's stack is `drain`'s scratch stack and its `errno` word thread 0's TLS (`herr`), both off
  `PoolMem` by `PoolThere.far`.
- `hent0`, `hsite` before `s`: the opening's stores (`opening_off`, `opening_exited`, `opening_entry`) and the code
  before them (setup, previous site): item 2, open.
- `honce` via `genOnce_of`: `hpre` is the previous window's (the setup's at the first window, where the generation
  does not move before the first opening); `hca` from the previous wait's close (`QuietOpen.shut` on the view, the
  buffer with no entry on the entry word); `hmv` by `gen_still` with the generation off `WorkerFoot` (frame, `Bo`:
  `PoolApart`-like layout; `Dw`: as `hDw0`) and off thread 0's `W0` outside its opening, and a generation-off-the-
  library premise (as `WordsOff`); in the opening thread 0's `W0` holds the generation, so there a flush of thread
  0 needs its buffer without an entry on the generation (the bump is a direct step, the walk's plain writes are
  `priv` and the return slot); `OpenOnceGen` per site from its walk (`repl_lockGen` and the walk's shape).
- `hgs`: the setup's start (entry word closed or `0` at moment 0).

**Next:** `hmv` from the table (`gen_still` at each move); `hent0`/`hsite` before `s`; `OpenWindow`, `hc0`/`hm0`,
`WordsOff`, `DispLay`; item 7's `hwk`, `hSo`/`hSw` after a-libmodel; 8; 10–12; POOL's setup.

## Step 2, thirty-fourth part (worker `ThreadPool33`, branch `a-threads3`; every Threads module built, not `all`)

**Done (`f3e1a1befa`): `hmv` from the footprint table; `honce` is gone.**
- **`OpenPos r priv mc J m`** (`Pos0.lean`): its buffer clause is `OpenB` (the opening's stores to `exited` and the
  entry word, `priv`, the return slot). `open_next` shows it: the walk's other writes (the generation, parker words)
  are atomic accesses, a load writing nothing (`load_in`), a locked access draining the buffer (`direct_empty`).
  `OpenPos` lost `T`, `wp`, `a`; `openPos_foot` still gives `OpenW` (`OpenB.openW`). `openB_gen`: `OpenB` is off the
  generation, `priv` and the return slot apart from it.
- **`site_feet` derives `GenSite.once`** at each horizon `M` (`hmvM`, then `genOnce_of`): from `a` on, a move that
  moves the generation is thread 0's step in `[s, e)`. Every other move is within a footprint off it (`gen_still`):
  a worker's `WorkerFoot` (frame: `gen_not_wframeL` from `ParkLayAt`; `Bo`: `hBog`; the words: `gen_not_word`;
  `Dw`: `hDwF`), thread 0 out of `[s, e)` within `W0` (`Wo0`: `hW0g`; `Dw 0`: `hDwF`), thread 0's flush in `[s, e)`
  by `hb0g` (its buffer off the generation), the generation none of the library's (`hlF`).
- **Premises, all internal** (no trusted change). Gone: `honce`, `hlw0`, `hlw`, `hDw0`. New, with routes:
  - `hpre`, `hca`, `hone`: `genOnce_of`'s at a moment `w` (the previous window's `GenSite` up to `w`; the entry word
    closed at `w`; `OpenOnceGen` per site from `repl_lockGen` and the walk's shape). `w` is NOT `a`: `OpenWindow`
    has the entry word open at `a` whenever it opens before `b`, so `Closed` at `a` would make the premises say the
    window never opens. Take `w := a - 1`, the move landing the opening's store to the entry word;
  - `hb0g` (in `hsiteQ`'s form): discharged by `site0_gen` (`Site0Run.lean`, from `site0_pos`) with `e := n 0`,
    which asks `hWg` (`priv` and the return slot off the generation: as `site0_keep`'s `hWa`, `priv` empty at
    `replicate`, the slot below the frame);
  - `hlF` (the words and the generation none of the library's; gives the workers' `WordsOff`): `notOwn_of` with the
    pool's bytes in a live block (`PoolThere.live`) in every state, `hAC`/`hok`/`hTh` as `site_feet` has them;
  - `hDwF` (`drain`'s writes, for every drain, off the words and the generation): as `hDw0`'s route (`DispLay`'s
    apartness, the pool off the claims' bytes);
  - `hW0g` (`Wo0` off the generation out of `[s, e)`): by the choice of `Wo0` (the futex's and `OpenW` only in the
    opening);
  - `hBog` (`Bo` off the generation): at `Bo := PoolBo`, `poolBo_gen` (`SiteFeet.lean`; the parking path's writes
    by `parkWr_gen` from `ParkLayAt`), left only the start's writes off the generation (`hwS`, as `startWr_offFs`'s
    `hw` for the words).

**Merge**: fork main `dfbd8ca8ff` (MemModel's `Step.wake` with the off-queue set) merged into `53a0b80899` without
conflict; `fix-place-index` changed nothing; every Threads module builds.

**Open in item 2 (`hsite`/`hent0` before `s`):** `OpenWindow` makes the run per window (the entry word closed
before `a`), so "before `s`" is `[0, a)` (thread 0's code from the previous site's end: POOL's setup) and `[a, s)`.
With `a` the landing of the counter's `0` (`ctr_window_start`) and `s ≥ a` (take `s := max (m₀ + 1) a`, `open_upto`
from `open_start`), thread 0's steps in `[a, s)` are at most the stores to `exited` and the entry word (the tail is
consecutive, and the `lock incq` waits for the buffer). Each is a `Store0`: memory unchanged, so `Entry0At` holds,
and `PoolAt` by `opening_exited`/`opening_entry_of_win` with `CW`/`Win` carried by `cw_next`/`win_next` (they need
`hwork`, inside `pool_feet_at`).

## Step 2, thirty-fifth part (worker `ThreadPool34`, branch `a-threads3`; every Threads module built, not `all`)

**Discharging, no new ground.** `site_feet`/`repl_site_feet` have six top-level premises fewer (112 to 106; 11
removed, 5 added), no trusted change:
- **`hlF` proved**: `hlive` (the dispatch's bytes live, image or threads' own) now covers the pool's bytes too
  (`DispB … ∨ InRange L.p poolBytes`); `hlF` follows by `notOwn_of` and `fg_pool` (the words and the generation in
  `poolBytes`). Route of the widened clause: the pool a live block in every state (`block_run` from `PoolLive`'s
  `(p, poolBytes) ∈ σ.live` at the setup, as for the dispatch's bytes).
- **`hDwF` and `hDA` proved** from `hDP` (each drain's buffer at entry, its stack `Own` and the claims' bytes off the
  pool) and `hctr : ctr = L.p + 128#64` (`drain`'s counter is the pool's word at 128: thread 0's
  `movq $0, 128(%r14)`), by `wrAt_in` (`drain`'s `WrAt` at `siteW` within `Own`, the counter and `W`) and
  `ctr_not_z`. Routes: `hctr` the site's `DispLay`/`ctrAt` at the pool; `hDP` the layout of the site (`drain`'s
  stacks in the threads' stacks, the claims' bytes in the job's regions, apart from the pool's live block,
  `LiveDisjoint`; the buffers at entry: thread 0's after the `lock incq` only `priv` and the return slot, a worker's
  only its loop frame).
- **`hent0` proved** from `hmem0` (thread 0's steps in `[a, b)` out of `Q` and of `drain` leave memory: at a site
  these are the opening's stores before `s`, buffered) with `OpenWindow` (closed before `a - 1`) and `hz0` (the move
  at `a - 1` lands the counter's `0`, off the entry word by `hctr`).
- **`hc0`, `hm0` proved** from `hz0 : ∃ a₀ e, a = a₀ + 1 ∧ IsZ ctr e ∧ (r.s a).mem = Ent.apply (r.s a₀).mem e` by
  `ctr_window_start`. Route: the site chooses `a` as one past the flush of thread 0's store of `0` to the counter.
- **`PoolSetup r L Bo w`** (`SiteFeet.lean`, routes in its docstring): `pre`, `ca` (was `hpre`, `hca`), `gs` (`hgs`),
  `P0` (`h0P`), `bog` (`hBog`).
- **`hBog`, the start's writes: only the setup.** ThreadStart27: no start premise gives `StartWr` apart from the pool
  (`StartWordsApart.reads` is apart from `p + poolWorkers` only); it is a fact about the pool's objects. So `bog` is
  `PoolSetup`'s: `poolBo_gen` with each `StartWr` piece a live block other than the pool, a thread's own region
  apart from every live block, or a static.
- **`hW0g`: not local.** `Wo0` is the site's choice (thread 0's writes out of `drain` and `Q`: the opening's prefix
  in `[w, s)`, the wait after `e`); at replicate `Wo0 m := OpenW` in the opening and the futex's `errno` word in the
  wait, so it is `Site0Run`'s, with `errno` off the pool (`herr` widened to `poolBytes`) and the prefix's stores on
  the words (not the generation).
- **`hWg` (`site0_gen`): not local.** `priv` and the return slot apart from the generation: `QuietOpen` gives no
  apartness; at replicate `priv` is the dispatch's (`FnDispatch`) and the slot is in thread 0's frame, which the
  sequential site proof has apart from the pool (`OpenDisp`'s `Apart c.base K.fsz c.X.p poolBytes`).

**`site_feet`'s premises** (`repl_site_feet` the same, less `sh`/`hrun`/`hroom`, which it proves: `repl_shape`,
`hoff`, `repl_room` from `hw`):

| premises | status |
| --- | --- |
| `eDw` `eW0` `eRt` `eR0` `eEx` `eWo` `eRo` | definitions (the caller's `rfl`) |
| `hlF` `hDwF` `hDA` `hent0` `hc0` `hm0` `hlw` `hlw0` `hDw0` `honce` `hmv` `hgen` | proved (this part and the last two) |
| `PS` (`pre` `ca` `gs` `P0` `bog`) | setup, in `PoolSetup` |
| `hlive` (pool clause), `hDP`, `hctr`, `hz0`, `hmem0`, `hwin`, `ha0` | setup/site layout and the site's choice of `a`, routes above and in part 34 |
| `hone` | site: `repl_lockGen` and the walk's shape |
| `hb0g` | proved by `site0_gen` (asks `hWg`: site layout) |
| `hsite` | open, item 2 (below); it now receives each worker's earlier step as a `WStep` (discharged in part 36) |
| `hW0g`, `hsiteQ`, `hAq`, `hBq`, `h0o`, `hCo` `hCr` `hCc` (thread 0's) | `Site0Run` (`site0_keep`, `site0_q`, `site0_rely`, `site_apart`); item 7's `hwk` waits on ThreadStart27 (`Woken`/`once_buf`) |
| `hJs` | waits on LibModel2 (`SomeOn`, with `hSo`/`hSw`) |
| `hp` `hlibP` `hl201` `hl205` `hsys` `hsp` `hst0` `hC0` `hLA` `hlibM` `hspM` `hpD` `hst` `htn` | code placement and the library model: the record (P.02), `LibApart`, LibModel2 |
| `hNS` `hT` `hT0` `hT4` `hT32` `hnone` `h0` `hb0e` `hthr` `hmapG` `hmapE` `hmapEm` `hmapXm` `hmX` `mapF` | the run and the pool's setup (K2 mappings: `Pool/Mapped.lean`) |
| `hPF0` `hPS0` `refused` `hpk` `hBo` `x0w` `xF` `hSt` `hS` `hfK` `hRs` `hRw` `hrd` `hXR` `hap0` `hPA` `hKb` `hDw` `h0S` `h0A` `h0C` `h0U` `hDS` `hDC` `hDU` `hlib` `hD` `hmap` | the workers' and the starts' (`pool_feet_at`'s): ThreadStart27's start line, `ParkLayAt`, `PoolApart` (setup layout) |
| `hl` (`DispLay`), `hDT` `hDs` `hnD` `E` `hbuf` `hrunK` `hQ` `hB0` `hBc` `hent` `hFw` `hXsp` `hS200` `hOwnS` `hcw` `hWw` `hAC` `hok` `hTh` | the site's dispatch (items 8, 10–12; `drains_hent` for `hent`) |

**Item 2, `hsite`: the `WStep`s exposed** (second commit). `hsite` of `poolInv_run_workers`, `poolInv_run_loop`,
`poolInv_run_gen`, `wpos_at`, `pool_feet_at`, `site_feet` and `repl_site_feet` now also receives, at move `m`, that
each worker's step before `m` is a `WStep` (from `hwork`, the invariant having held up to it). That is what
`cw_next`/`win_next` ask of the others' moves. **Finding on the split:** the opening's tail is the stores of `0` to
the counter (128), `exited` (384) and the entry word (256), then the `lock incq` (`opening_prog`). `a` is one past
the flush of the counter's store, so that store, and possibly the other two, are thread 0's steps *before* `a`. So
"`[a, s)` only the two stores" is not the right cut. The carry runs from the previous site's close: `CW` at the
end of its wait (`cw_of_wait`), kept by the others (`cw_next`), by thread 0's steps off the words (`cw_quiet0`: its
code between the sites, the `BetweenJobs` line) and its counter store (`cw_counter`); then `win_of_exited`,
`win_next` and `opening_entry_of_win`. So `hsite` is to be discharged as: `CW` at a moment `c` (the previous wait's
close, a `PoolSetup` field at the first window) and, from `c` to `s`, the shape of thread 0's steps (off the
words, or the opening's three stores in order), which is `BetweenJobs`' and the opening's (`opening_prog`).

**Next:** `hsite` as above (the shape premise from `BetweenJobs`/`opening_prog`, `CW` into `PoolSetup`);
`OpenWindow` (`hwin`); `DispLay`; item 7's `hwk` after ThreadStart27; `hJs` after LibModel2; 8; 10–12; POOL's setup
(`PoolSetup`, `hlive`, `hDP`, `hctr`, `hz0`).

## Step 2, thirty-sixth part (worker `ThreadPool35`, branch `a-threads3`; every Threads module built, not `all`)

`a19bb74117`. No change to trusted text.

- **`hsite` discharged by the carry** (`Pool/Carry.lean`). `tail_carry` carries `CW` from the window's start through
  `cw_quietAt`, `cw_counter` and `cw_next`. It then carries `Win` from the store to `exited` (`win_of_exited`,
  `win_next`). `tail_keep` gives `PoolAt` at each step of thread 0 up to `s`: `keep0_quiet`, `opening_off`,
  `win_of_exited`, then `opening_entry_of_win` at `s - 1`. From `s` on, thread 0 is in `Q` or `drain`, the new site
  premise `h0Q` (route: `Site0Run`'s `Q`, `OpenPos` from `s` to `n 0` and `WaitPos` from `drain`'s end to `b`).
  `site_feet` and `repl_site_feet` no longer take `hsite`.
- **The shape premise is `PoolSetup.tail : OpenTail r L.p 0 s`.** `between_jobs` does not give it directly: its
  `Quiet r 0 (IdleW L)` covers the entry word and the generation, but not `exited` (not in `IdleBytes`). It takes
  one of two forms:
  - up to the store to `exited` at `x`, a step keeps the words (`QuietAt … WordByte`) or stores `0` to the
    counter;
  - then the store to `exited`, no step of thread 0, and the store to the entry word at `s - 1`.

  The stores are `opening_prog`'s. **Open:** that thread 0's code between the sites leaves `exited`. Nothing proves
  it yet.
- **The window is re-based at moment 0** (Main's decision (i)). Before this, `hent`, `OpenWindow` and the
  moment-0 premises counted from the run's start, so `site_feet` could hold only at the first dispatch.
  - The window is now stated on `Run.after r w`, with `w` the previous wait's `out` (the setup's end at the first
    site).
  - `PoolSetup r L Bo s` holds `gs`, `P0`, `bog`, `cw : CW r L.p L.T 0` and `tail`. `pre` and `ca` are gone
    (derived at `0`).
  - The workers at `0` use ThreadPool18's re-basing (`Walked0`, `ParkStart0`, `StartIn`).
  - `hb0e` is now `BufIn r j 0 (¬ OffFs …)`: a worker may be on its way from `drain`'s exit to its parking, with
    frame or `Bo` stores buffered off the words. The same relaxation is in `pool_feet_at`, `offHyp_at`,
    `offHyp_of` and `offHyp_poolBo`. The first site's empty buffers are the instance `bufIn_nil`.
  - **Later window:** `cw` is `cw_of_wait` from the previous `DrainEnds`' `Waited`/`I` at `out`. `P0`, `hb0e`
    and the workers' places are the previous window's `pool_feet_at` (`hpool`, `WPos`): its proof, not yet
    exported.
- **`OpenWindow` fixed** (`Pool/Arrivals.lean`): the entry word is now open in one stretch from some `o ≥ a`. The old
  form had it open at `a`, which cannot hold: the counter's store lands at `a - 1` and the entry word's later
  (FIFO). `joins_window_le`, `drains_start` and `hent0` are adapted.
- **The premise table** (one line each, with giver, proved and record; sums at the foot):
  `docs/ai/prover-fv/drafts/live/POOL-PREMISES.md` on Lucy.
  - Per site and not by `decide`: 14 window-start premises from one generic theorem, and 43 of the site's own, of
    which 11 are instances of proved generic lemmas.
  - Nobody gives about 28 yet.
  - **The stop rule is met**, so items 8 and 10–12 are not started. The proposed cut is a generic window theorem
    that derives the site-layout and phase premises from `DispatchAt.late`, `QuietOpen`/`QuietWait` and `SiteLay`.

**Next:** Main's decision on the cut. Then:
- export `PoolAt`/`WPos` at the horizon from `pool_feet_at` (the window-start route);
- `OpenTail`'s `exited` clause;
- `hwin` from the tail and the wait's close;
- `DispLay`;
- item 7's `hwk` after ThreadStart27, and `hJs` after LibModel2.

## Step 2, forty-fourth part (worker `ThreadPool42`, branch `a-threads3`; paused for the second CSL trial)

- **Fork main merged** (`1269e6d6e464`: `start_safe`, the `StartSafe` cut, `Start.After`). One conflict,
  `Pool/Table.lean`'s `startIn_of_safe`: both sides kept (`RefusedOff k r i F N`, main's `hstop`, still unbounded).
  `fix-place-index`: no change.
- **`ParkFeet`'s horizon: not started in code**, paused by the plan owner for the second CSL trial. The plumbing is
  mapped in `drafts/live/WINDOW-HORIZONS.md` ("The plumbing, mapped"): with `hok` from `ok_run` (a spawn keeping
  `ok`, via the `Spawn` slot change), `ParkHyp.lg` needs no bound; an index `Nl` (= `OffHyp`'s `Ns`, `OffPark`'s
  `M + 1`) for `ParkHyp.cown`, `hlibA`, K2, with `m < Nl` on the listed step lemmas and walks of `Pool/Off.lean`
  and the 33 uses in Off, OffPool, ParkL, StartAt, Table, WRegs. Then the four fields out of `ParkFeet` as new
  `WinSetup` fields limited to `WinHz` (tell `WindowExample2`).
- **Left, in Main's order**: `ParkFeet`'s horizon; the Pool switch to `TextOk`/`LibOffInstr` (ThreadStart31's
  names); `startIn_of_safe`'s bounded `hstop` (`∀ j < N`); delete `Run.after` from `Pool/Carry.lean`, import
  `Start.After`; condition 4's recorded rows; the proof. Trip wire (the plan owner's): 8 rounds, or one more hollow
  premise in `WindowThm`/`WinStart`/`ParkFeet`, then compare with the CSL numbers again.

## Step 2, forty-third part (worker `ThreadPool42`, branch `a-threads3`; the internal limits)

Every Threads module of `/tmp/tp41-mods` built before each commit; not `all`. No trusted change, no `sorry`, no
`WindowThm`/`WinSetup`/`WinStart`/`WinRely` name or field changed (only `RefusedIn.off`'s statement, now to
`RefusedOff … N`).

- **The internal limits** (`drafts/live/WINDOW-HORIZONS.md`, Status): `site_feet` and `repl_site_feet` ask every
  moment premise up to `b` (`m ≤ b`, a move `m < b`), but `hnone`, `hT` (invariants of `ThreadsAt`) and `hPF0`'s
  `ParkFeet` fields. Each inner lemma asks them up to its own horizon: `WordsOff r p i N` (`a6827369d7`, from
  ThreadPool41's patch), `WorkerHyp`'s `mapF`/`mapG`/`mapE`/`xown`, the memory's entry word and `exited` mapped in
  the worker/joins/window lemmas (`51c1d3781c`; the one-move lemmas at the one moment), `hok`/`hlivP`/`notOwn_of`,
  `Carry.lean`'s tail (`N` with `M ≤ N`), `RefusedOff k r i F N`, `StartIn … N`, `OffHyp.mapF`/`mapG`, the start's
  tail (`spos_step`: quiet up to `Nf`, its position below `Nf`) (`c121652c24`), `OffHyp.park`/`OffPark` (`n₀ ≤ N`),
  `feet_starts`' `hD`/`hmap` (`47835080af`). `pool_feet` and `pool_feet_at` take `N` with `Hz m → m < N`.
- **Left of the internal limits, with its design** (WINDOW-HORIZONS, "Open"): the library's facts and K2 that
  `ParkFeet` carries (`hok`, `hlibA`, `hcown`, `hI`) and that reach `ParkRun`/`ParkHyp` (`lg`, `cown`, the parking
  bytes mapped) and `OffHyp.xown`. Findings: `ParkFeet.after` carries them into the next window (as `WinStart` did the
  start's facts before `WinRely`); and the parking path has two horizons, the footprints' `N` and the library's,
  which must be the start's `Ns` (a step at `N` reads the library at `N + 1`, and `hH1` has the library only up to
  `m + 1` for `OffHyp … (m + 1) (m + 1)`). Plan: `Ns` into `ParkHyp`, `ParkRun`, `ParkPool`, `OffPark`; the four
  fields out of `ParkFeet`, as `pool_feet_at`/`site_feet` premises up to `b` (`hlibA` from `hlivP`; `hcown`, K2 new
  `WinSetup` fields limited to `WinHz`: a `WindowThm` change, tell `WindowExample`).
- **`hlivP`** is no invariant of `PoolLive`: that no call frees the pool is a fact of every thread's calls. It stays
  a premise up to `b`, from `WinSetup.poolLive`. `hok` is one (`ok_run`), given a spawn keeping `ok`.
- **Left after this**: the above; condition 4 (recorded rows for the window theorem's premises at `replicate` and
  `step_sums::<1>`, not started); the start line's merge (re-base `StartIn` at `b`, `startIn_of_safe`'s `hlg`
  bounded, `LibOffProg` → `LibOffInstr`), the `Spawn` slot change; the window theorem's proof.

## Step 2, forty-second part (worker `ThreadPool41`, branch `a-threads3`; a stop at `out`, `Kb` absolute, thread 0's phase)

Every Threads module of `/tmp/tp41-mods` (`tp39-mods` with `Pool.Phase0`) built; not `all`. No trusted change, no
`sorry`.

- **A stop at `out` is a stop end** (Main's decision on `hNb`): `WinEnd`'s stop branch is `StopBefore r w (b + 1)`.
  `Ends` (in `DrainEnds`) counts an end of the process at the moment `n` thread 0 first reaches `out` (its second
  case at that `n`); a panic there is excluded as any other, by the jobs' no-panic obligations. `winStart_out` takes
  `hN1 : NoStopBefore r L.T (b + 1)` in place of `hN` and `hNb`; `noStopBefore_of_not` gives it from
  `¬ StopBefore r w (w + n)` (every stop entry is `EndStop` or `PanicStop`).
- **`hlw`**: `wordsOff_of_win` from `WinLib.hAC`, `hTh`, `WinSetup.hok`, `poolLive`, `hnw` (as inside `site_feet`).
- **`Kb` indexed by the run's moment**: `WinStart.hS`/`hlib` read `Kb j (w + m)`, so one `Kb` serves every window
  (the start line's re-basing gives the rely at `Kb j (b + m)`). `winStart_out`'s `hlib'` is gone: it is the window
  start's `hlib` at `b + m`. Left in `winStart_out`: `hS'` only (`Start.startSafeAt_after`, ThreadStart30's
  `Start.After` on a-thstart `23aa1c0ea5`, not on fork main yet; at the merge delete `Run.after` from
  `Pool/Carry.lean` and import `Start.After`).
- **`Pool/Phase0.lean`**: thread 0's phase `Phase0 s (n 0) e₀ b` (`site_feet`'s `Q`; `site0_q`'s `hQj`, `hQ0` by
  `Phase0.th`, `phase0_zero`); `phase0_q` (`site_feet`'s `hQ`), `phase0_in` (`h0Q`), `phase0_out` (out of the phase
  and of `drain`, before `b`, thread 0 is before `s`: `hmem0`, `h0o` asked of the opening's tail and before only).
- **The window's horizon** (`dc57b98cd0`; `drafts/live/WINDOW-HORIZONS.md`, the list): `WinHz` (up to thread 0's
  first `out`, before any stop since `w`); `WinSetup … Hz`'s moment fields guarded by `Hz m`, `refused` is
  `RefusedIn … Hz`; the start facts of the window's moments moved from `WinStart` to `WinRely … St w Hz`
  (`StartInH`): a window's end can not give facts of the next window's moments. `Pool/HorizonTests.lean`: two
  concrete runs (a store after `out`, a worker at a stop) where the old premise fails and the limited one holds.
- **`siteLg` and `hlive` bounded** (`eef9e77e0d`): `drain`'s bounded theorems and the site forms ask the library's
  states up to their horizon (`run_upto_le`, `step_upto_le`); `site_feet`'s `hlive` is split, the dispatch's bytes
  live up to `b` only (false past `out`: a later job frees them), the pool's over the run (`hlivP`).
- **Example (c)** (`e633e2089e`, `b4a2e85c76`): `Threads/DrainEndsEx.lean` (`threadsAt_noSpawn`, `exL`, `exS`,
  `drainEnds_premises_of`) and `ProverAsm/P03/DrainEndsEx.lean` (`drainEnds_premises_recorded`, closed at the
  recorded host, in `ProverAsmP03`'s globs; build `+ProverAsm.P03.DrainEndsEx` after
  `scripts/p03record/build.sh --generate-only`). `Spawn` never answers until the `Spawn` slot change (agreed,
  after the start line's landing: `Spawn` returns `Option (Nat × Thr)`, `SpawnOk` `j < T ∧ t.tb = (L.tls j).1`,
  with the scan gate and `SETUP-OWED.md` conditions; the diff to Main first).
- **Left, in order**: the internal limits (about 150 sites: `∀ m, Mapped …`, `hok`, `WordsOff`/`WorkerHyp.lw`,
  `xown`, `RefusedOff`, `ParkFeet`'s `hok`/`hlibA`/`hcown`, `hlivP`: each bounded by its lemma's horizon, so the
  limited `WinSetup` can feed `site_feet`); after the start line's landing: merge (drop `Run.after` from
  `Carry.lean`, import `Start.After`; replace `startOff_of_safe`/`startIn_of_safe`'s temporary `hstop` by the
  `NoStopBefore` bound; `LibOffProg` → `LibOffInstr` in Pool's users), then the `Spawn` slot change; then the
  window theorem's proof. Tell `WindowExample` of every `WindowThm`/`WinSetup`/`WinStart` name change.

## Step 2, forty-first part (worker `ThreadPool40`, branch `a-threads3`; the workers' part of `WinStart` at `out`)

Every Threads module of `/tmp/tp39-mods` built; not `all`. No trusted change, no `sorry`.

- **`x0w` is gone** (open item: "the worker holds no clone at a walked pc"). Instead of proving that, the selector
  changed: `OffFrom`'s first case, `OffHyp.start`, `OffStartL`, `site_feet`'s and `WinStart`'s `hPS0` now read "not
  at a walked place WITH ITS WORDS" (`¬ (Walked0 ∧ XAt)`), and `wpos_zero` walks a worker only with its words. A
  worker at a place of the loop's shape without its words (e.g. at 191 on the way back holding its clone: count
  `x + 1`) is on its parking path, which carries it (`PPos`). `x0w` is dropped from `wpos_zero`, `wpos_upto`,
  `worker_wstep`, `poolInv_run_loop`, `Joins`' section (`gen_moves_between` … `poolInv_run_gen`), `joinsUpTo_of`,
  `OffHyp`, `offHyp_of`, `offHyp_poolBo`, `offHyp_at`, `pool_feet_at`, `site_feet`, `repl_site_feet`, `WinStart`.
- **`pool_feet_at`, `site_feet`, `repl_site_feet` export at `b`** each worker's `ParkFeet` at the horizon `b` and its
  `OffBuf` up to `b` (the array word export is `ParkFeet.arr` of it).
- **`Pool/StartAt.lean`**: `ParkFeet.after` from any horizon; `PPos.cnt`; `parkStart0_after` (a worker on its
  parking path since `n₀`, not back since, is there at `b` re-based: `ppos_run`, `PPos.after`, the count its base
  plus the clone, room 2 left), `parkStart0_of_park` (from a parking: `XAtL` there gives the base's room 3),
  `parkStart0_of_start` (from `ParkStart0` at the window's start); `StOut` (a worker still in its start since the
  window's start); **`winStart_out`**: `WinStart … (StOut …) b` from `PoolAt`/`CW` at `b`, no stop entry before `b`
  nor at `b` (`hNb`), `WordsOff` (`hlw`), `site_feet`'s exports (`WPos`, `ParkFeet`, `OffBuf` at `b`), `hpk`,
  `hBoW`, the window's start's `hPS0` and its starts' facts. `winStart_of_walked` is deleted (subsumed).
- Left in `winStart_out`: `hS'` (`StartIn` on `r.after b` for `StOut`) and `hlib'` (the library owning none of the
  start's kept bytes on `r.after b`, at `Kb i m`: note `WinStart` keeps one `Kb` across windows), the start line's
  (ThreadStart29); `hNb`: `WinEnd`'s stop branch is `StopBefore r w b`, which does not cover a worker at a stop entry
  at `b` itself (the window theorem's proof has to exclude it or the branch to reach `b + 1`).
- **Next**: `StartIn` re-based (ThreadStart29); the phase premises from the lifted `QuietOpen`/`QuietWait`, the
  layout premises, the end clause, `KeepMine`, atomicity, condition 4.

## Step 2, fortieth part (worker `ThreadPool39`, branch `a-threads3`; `site_feet` at `out`)

Every Threads module of `/tmp/tp31-mods` built, with `Pool.SiteForm`, `Pool.WindowThm` and `Pool.StartAt`; not
`all`. No trusted change, no `sorry`.

- **`site_feet` (and `repl_site_feet`) export the pool at `b`**: `PoolAt` up to `b`, each worker's `WPos` at `b`
  and the array word at `b` (`pool_feet_at`'s third part now gives the array word too; `ParkFeet.arr` moved from
  `Pool/StartAt.lean` to `Pool/FeetL.lean`). Inside: `hmvM`, `hgen` at `M ≤ b`; `drain`'s clauses `hDrL` at
  `M ≤ b` (was inline in the `pool_feet_at` call).
  - `GenSite` at `b`: `entry0` at the move `b - 1` needs **`hab : a ≤ b`** (new site premise): before `a - 1` the
    entry word is closed by `OpenWindow`, which speaks only of moments below `b`.
  - `DrainHyp` at `b`, a worker whose first arrival at `drain`'s entry is `b` itself: the dispatch's drains are
    now those entered up to `b`: **`hDs` at `Drains … (b + 1)`, `hent` with `n' ≤ b`** (`drains_hent` at `b + 1`
    gives it). `hKp` takes `Drains … b` back by `drains_le` for a drain entered before `b` (`hDsb`). A drain
    entered at `b` is in `D` but in no `InD`/`KpD` (both ask `m < b`), so nothing else changed.
- The StartIn re-basing (open item 4) is asked of `ThreadStart29` (its route: shifting `StartSafeAt`/`StartOffTo`
  to `r.after b` from the facts on `r`, after its library merge and `start_safe`).
- **Merge** of fork `main` `537c665ca6` (the library model; `75eba229db`). `Pool/MapsKept.lean` is gone on main: the
  build list is `/tmp/tp39-mods` on Lucy (`tp31-mods` without it, with `SiteForm`, `WindowThm`, `StartAt`).
- **`hSo`/`hSw`/`hJs`** (`SomeOn`): `someOn_run` (`Pool/SiteFeet.lean`) at every moment, from `MapInv K` at the
  window's start, none of `K` the library's after any move, `LibContracts.mapsKept` and `SpawnOk`
  (`libKeepsAt_of`, `Pool/Mapped.lean`). `LibKeepsAt` (and `mapInv_step`'s `hL`) now ask the move's end at the
  library's state of the next moment, not at every state (what `MapsKept`'s `own g'` needs).
- **Open item 1, the way back's history**: `PT`/`PPos` take `pre : Prop` (approved): `PT.back195`'s history is
  `pre ∨ ∃ l, …`. In-run parkings (`park_start`, `park_run`, `park_back`) are at `False`; `OffHyp.start` and
  `ParkStart0` at `True`, carrying `¬ Back … 0` in place of "not at 66" (`ppos_not_back0` deleted).
  `PT.after`/`PPos.after` (`Pool/StartAt.lean`) re-base a worker's parking place at `b`.
- **Open item 2, the count's room** (Main's decision: room 3 on the base, Pool-internal): `XAt` carries
  `x + 3 < 2 ^ 63`; `ParkStart0`'s and `OffHyp.start`'s base `x + 3`; Pool's `StartIn`, `OffStartL`, `OffHyp.start`
  and `startIn_of_safe`, `start_words` `x0 + 5` (the Start line's `x0 + 3` unchanged); `XAtL.park` weakens to 2
  (`ParkHyp.cnt0` keeps room 2). A worker holding its clone at `out` has count `x + 1` with room 2 left, so
  `ParkStart0`'s count clause holds re-based. The setup gives `x0 + 5` (the count there is about `T + 2`).
- **Next**: `h = false` at a walked pc from the path's structure (`x0w` for an off-path worker standing at a walked
  pc, e.g. 191 on the way back: its count is its base); then the off-path workers' part of `WinStart` at `out`
  (`PPos.after`, `ParkFeet.after`, the count at `b` from the base, `¬ Back` at `b` from `wpos_out`'s `OffFrom`; a
  worker parking exactly at `b` by `park_start`); `StartIn` re-based when ThreadStart29 gives it; then the phase
  premises, the layout premises, the end clause, `KeepMine`, atomicity, condition 4.

## Step 2, thirty-ninth part (worker `ThreadPool38`, branch `a-threads3`; the walked workers at `out`)

Every Threads module of `/tmp/tp31-mods` built, with `Pool.SiteForm`, `Pool.WindowThm` and `Pool.StartAt`; not
`all`. No trusted change, no `sorry`. LibModel3's library-model commit is not on fork main yet: nothing merged.

- **`Walked0` gains the join** (`Pool/Position.lean`): a window re-based at a wait's end may start with a worker at
  its join (201, RCX = RAX + 1, its `lock cmpxchg` to fail on the closed entry word). `wpos_zero` puts it in
  `WPos.join`. Only `wpos_zero` takes `Walked0` apart, so nothing else changed.
- **`Pool/StartAt.lean`** (new): the workers' part of `WinStart` at `out` when each worker is at a walked place.
  - `wpos_out`: with `CW` at `b` (no worker joined), a worker's `WPos` at `b` is `Walked0` on `r.after b` with its
    words (`XAt`) and its buffer (frame and `Bo`), or a path not walked since `n₀ ≤ b`, not back since. `into`,
    `drain` (`joinedH_quiet_run`) and `ret` are joined; `stop` is the stop branch.
  - `ParkFeet.after` (with `ParkInv.after`, `noStopBefore_after`): `hPF0` at `b` from the horizon-0 `ParkFeet` and
    the array word at `b`; `ParkFeet.arr` gives that word below a horizon.
  - `winStart_of_walked`: `WinStart … (fun _ ↦ False) b` from `PoolAt`/`CW` at `b`, no stop before `b`, the
    `ParkFeet`, the array word at `b`, `Bo` off the pool's words (`hBoW`, **a new setup premise**: `hb0e`'s
    `¬ OffFs` form needs it, `bog` covers only the generation) and every worker walked at `b`.
  - `Run.after_after`: `(r.after w).after d = r.after (w + d)` (the window's `WPos` is on `r.after w`).
- **Open, the workers on a path not walked at `b`** (`wpos_out`'s second case). Findings:
  1. *Parking path.* `ppos_run` gives `PPos … n₀ b`. It re-bases to `PPos (r.after b) … 0 0` (`ParkStart0`) but
     for `PT.back195`, whose history (the generation's load at 103, some `l` in `[n₀, m)`) cannot lie before the
     re-based `0`: a worker on the way back between 104 and 195 at `b`. Proposed: a `Prop` parameter `pre` of
     `PT`/`PPos`, the history `pre ∨ ∃ l, …`; `pre := False` at the in-run parkings (`park_back`, `ParkBackAt`
     keep their history), `pre := True` in `ParkStart0`, which then carries `¬ Back … 0` (known at `b`: no way back
     since `n₀`) in place of "not at 66" (`ppos_not_back0` only at `pre := False`). About 55 lines of
     `Pool/Off.lean` name `PT`/`PPos`.
  2. *The count's room.* `ParkStart0` (and `ParkHyp.cnt0`) ask the count word `x'` with `x' + 2 < 2 ^ 63`. Holding
     its clone (`h = true`, 86 to 177) the count is `x + 1` with only `x + 2 < 2 ^ 63` known. Either room 3 in
     `XAt` and `ParkHyp.cnt0` (the start's `x0 + 4` becomes `x0 + 5`), or `OffHyp.start`'s parking case takes a
     `ParkHyp` without `cnt0` (only `park_start`, at an in-run parking, reads it).
  3. *`x0w` for such a worker*: it may satisfy `Walked0` at `b` (e.g. on the way back, its steps to 191 only the
     frame's). `CURRENT` holds along the path (`ppos_run`); the count is item 2.
  4. *A worker still in its start at `b`*: `St'` and `StartIn (r.after b)`, the start's statement from a moment
     inside it (`Start.StartSafeAt` at `n_s = 0` on the re-based run from a `StartMid` at `b`: the start line's
     `StartSafe` goes on from any `StartMid`; a re-basing lemma for it is the Start line's to give), and `hthr`,
     `hfK`, `hlib`, `hD`, `hmap` by shifting.
  5. `WPos`, `PoolAt` and the array word at `b` itself (one move past `site_feet`'s horizon `· < b`).
- **`pool_feet_at`'s third part takes the horizon apart** (second commit, `Pool/FeetL.lean`): at any `M` whose
  moments below lie in `Hz`, given no stop before `M`, `GenSite` at `M` and `drain`'s clauses (`DrainHyp`) at `M`,
  `PoolAt` up to `M` and each worker's `WPos` at `M`. So `M = b` needs no `Hz b`. Its internal `hPF`, `hH`, `hH1`,
  `hW1`, `hpoolOf` take the same. `site_feet` still drops the third part. To feed `M = b` it needs:
  - `GenSite` at `b`: `hmvM`/`hgen` stated with `M ≤ b` (only `hW0g`'s `m < b` uses the bound), and `entry0`'s
    `hent0` case at `s = b - 1` (there thread 0 is in `Q` or `drain` by `h0Q` once past the opening);
  - `DrainHyp` at `b`: its keeping clauses need only moves below `b`; its `drain` clause at `M' = b` asks a `SafeAt`
    for a worker whose first arrival at `drain`'s entry is `b` itself, which `hent` (arrivals before `b`) does not
    cover. Either `hent` up to `b` (the canonical drains `Drains … (b + 1)`), or `SafeAt … b b` from `RunsAt` at the
    entry (the entry's `Pos`, `drain`'s own walk), or rule the arrival out at `b` (it is joined, against `CW` at
    `b`; but `cw_of_wait` uses `PoolAt` at `b`).
  Then `PoolAt`, `WPos` and the array word (`ParkFeet.arr` at horizon `b`, from `hPF`) at `b`.

**Next**, in order: `site_feet`'s export at `b` (above); then items 1 to 4 of the open list; then the phase premises
from the lifted `QuietOpen`/`QuietWait`, the layout premises, the end clause, `KeepMine`, atomicity, condition 4.

## Step 2, thirty-eighth part (worker `ThreadPool37`, branch `a-threads3`; the adapter, condition 3, the start at `out`)

Every Threads module of `/tmp/tp31-mods` built, with `Pool.SiteForm` and `Pool.WindowThm`; not `all`. No trusted
change, no `sorry`.

- **The one adapter** (`49696e0124`). `Pool/SiteForm.lean` now holds the site form (`SiteRow`, `PoolAtOpen`,
  `SiteAtOpen`, `JobBytes`, moved from `WindowThm.lean`, names unchanged) and `Open.dispatchAt_of`: each kit's
  `AtOpen.dispatchAtTo` body once, over the row, from `SiteRow.KitOk` (one `decide`: the opening's check, its finals
  fixed, the pool in a callee-saved register, the wait's known registers among the finals, the wait's check, no own
  slot, no slot holding the pool, `ret = call + 1`) and the two halves, at the row's view `SiteRow.view`. A kit with
  own slots would need the adapter with slots (none of the two instances has one). `repl_window` uses it
  (`replRow_kit`) and now lacks only `hS0`, `hT`, `hoff`, `A`, as `sums_window`.
- **Condition 3** (`2eedc7a903`). `IdleW` (`BetweenRun.lean`, the bytes thread 0 may not write between two sites)
  holds all of the pool's words: the counter and `exited` beside the generation and the entry word. Every proof
  treats `IdleW` as a set, so no walk changed. The stretch therefore ends at the opening's tail `o₂ = o - 2`:
  `Arrive` now has thread 0 where `o₂` stands, `Quiet r 0 (IdleW L) w s₀` and no opening since `w`; `TailTo`
  (a per-site premise) relates `o₂` to the opening `o` by the tail's first two stores (`tailMem`). `openTail_of`
  gives `OpenTail` (`PS.tail`, with its `exited` clause) from that and the tail's three stores.
- **The start at `out`**: `pool_feet_at` also exports `PoolAt` up to each horizon and each worker's `WPos` there
  (`site_feet` ignores them, `⟨hF, hFJb, -⟩`). `Carry.lean`: `poolAt_after`, `cw_after`, `gs_after`, `h0_after`
  re-base `PoolAt`, `CW`, the entry word and `BufsOk` at `out` to the next window's moment `0` (`PS.P0`, `PS.cw`,
  `PS.gs`, `h0`), with `joinedH_never`.

**Next**, in ThreadPool36's order: the workers' part of `WinStart` at `out` (`hb0e`, `hPF0`, `hPS0`, `x0w`, the
starts) from the exported `WPos` at `b` (the ThreadPool18 re-basing: `Walked0`, `ParkStart0`, `StartIn`);
`site_feet` to export `PoolAt`/`WPos` at the window's end (its horizon is `· < b`, so `out` itself needs one more
move); then the phase premises from the lifted `QuietOpen`/`QuietWait`, the layout premises, the end clause,
`KeepMine` and atomicity.

## Step 2, thirty-seventh part (worker `ThreadPool36`, branch `a-threads3`; the cut's statement, step 1 only)

The plan owner's cut: one window theorem; a site gives its `DispatchAt` and its claims. `Pool/WindowThm.lean` (copy:
`drafts/live/WINDOW-INSTANCES.lean` on Lucy) states it, proves nothing of it, and instantiates it at two sites. No
change to trusted text, no `sorry`.

- `WindowThm`, a `def … : Prop`. Premises by giver: `WinCode`, `WinLib`, `WinSetup` (once); `WinStart` at the
  window's start `w` (the previous `WinEnd`, or POOL's setup); per site `SiteRow` with `SiteRow.Ok` (one `decide`),
  `DispatchAt`, `SeqOffLib.Open` of the opening's states, `SiteClaims`; the arrival `Arrive` (`between_jobs` and
  `IdleView`, or a stop). Conclusion `WinEnd`: `AtomicAt`/`LibOffAt` up to thread 0's first `out`, then (unless a stop)
  `DrainEnds`' end clause, `WinStart` at `out`, `KeepMine` to the next opening.
- `SiteRow` is the plan owner's "SiteLay"; that name is taken (`Site.SiteLay`, the thread's layout at `drain`'s entry).
  Its rows: the opening's tail (`OpeningShape`), the only lock on the generation in `[o - 2, hi)`, the wait's states
  near an instruction. `replRow_ok` and `sumsRow_ok` by `decide +kernel`.
- `repl_window` (replicate, opening 95) and `sums_window` (`step_sums::<1>` in `open`, opening 601, five dispatches
  in the function, its own frame). Each names as premises what the site's landed theorems do not give; their
  docstrings list them.

**Found by the second site:** its `DispatchAt` needs `SiteOpen.AtOpen`, which nothing produces, and 14 of its 26
fields are the pool's and the runtime's state at the opening, not the function's. So the site's input should be its
dispatch theorem as a function of that state, with the window theorem giving the state (`DispatchAt.late` already
re-derives `PoolThere` at a `Late` change). Also `hroom` (no bound on `y.tasks`), `SeqOffLib.Open`, and the
generation's row as a range (the certificate names a label at 3388, outside `[599, 1008)`).

**The re-cut** (plan owner: yes; `drafts/live/SITE-FORM.md`, sent to lane B):
- a site gives its dispatch theorem as a function of the pool's state: `PoolAtOpen` (14 fields, the window gives
  them) → `SiteAtOpen` (12 fields, the function's) → `DispatchAt`; plus `SiteClaims` and `SiteAtOpen` at its
  sequential opening. Landed sites: one adapter `Open.dispatchAt_of` (to write), the common body of the kits'
  `AtOpen.dispatchAtTo`; `sums_window` shows it at one kit, `AtOpen` built from the two halves field by field.
- `hroom` is no site premise: `DispatchAt.room` (`CounterRoom`) with at most `5 T + 1` drains.
- `SiteRow.visits`: the directives the opening's checker visits (`openVisits`, `Open.ok`'s ways), one output, two
  rows in `SiteRow.Ok`: each near an instruction (`SeqOffLib.Open`), no lock on the generation but the tail's
  (`OpenOnceGen`). `replRow_ok`, `sumsRow_ok` hold.
- `WinEnd`'s atomicity starts at the opening `s₀`; thread 0 between sites is `between_jobs`', no atomicity claimed.
- `sums_window` now lacks only `hS0` (the function's half), `hoff` (claims, by the jobs' checks) and `A` (arrival);
  `repl_window` also `hsite` (replicate's `DispatchAt` is inside `pool_dispatch`: the adapter gives it).

**Next:** the proof of `WindowThm`, and `Open.dispatchAt_of`.

## The library model (worker `LibModel2`, 1 Jan 2027; branch `prover-fv/worker/a/a-libmodel`)

Trusted text changed in `Design/X64.lean` (plan owner's rulings P0, P1, M3; reviewer's 29th and 30th reads):
`LibCallAt`'s return keeps data memory off `own g' ∨ Rel` (not `own g ∨ own g' ∨ Rel`); `FatalEnd` unmaps nothing
the library does not own at the end; `LibContracts` gains `mapsKept` (`MapsKept`), `others` (`OtherCalls`: group A
of `otherRows`, 24 rows; no call at `pthread_create`), `otherApart` (`OtherApart`) and `text` (`TextOk lib`:
`entries`, `off`, the rebuild's form); `DrainEnds` and `StartSafe` take `SpawnOk Call Spawn rt L` (32nd read, L1:
the frame names the new thread's index by its block, `NewThr L i`, and holds the creator's stack scratch; the creator
returns as a library call with EAX `0` exactly when a thread is made; the new thread starts at the routine (RDX),
argument (RCX) in RDI, DF clear, RSP `8` modulo `16` in `L.stack i`). `StartLibs` loses its
fields `sys`, `startLib`, `memLib`, `tlsLib`, `freeLib`: they are theorems from `text.entries` (same names).

- The witness (`Start/Witness.lean`, `libModel_exists`) meets every clause: its merge set is
  `mergeL F g g' d' = F ∨ own g' ∨ (own g ∧ mapped in d')`; group A by `rowAt` (unique by `OtherApart`, `other_uniq`).
- Right and wrong libraries: `LibExamples.lean` (`unmapLib_maps`, `wrongLib_fails`, `wrongLib_not_others`,
  `newSpawn_ok`, `unmapSpawn_fails`, `otherSpawn_fails`, `noThreadSpawn_fails`).
- `TextOk.off` at P.02's host: `Instance.libEntry_off` (ported from the rebuild); `TextOk` whole and `OtherApart` at
  the recorded host: `text_ok`, `other_apart` (`scripts/p03record/library.lean.in`).
- Gate: `scripts/lib-calls-scan.sh` against `scripts/lib-calls-expected.txt` (61 external functions, syscall 202, 318,
  332, 186; group A equal to `otherRows`; every entry the contracts name an external symbol of the pin), in
  `check-all.sh`'s lean_prover_asm gate.
- Next premises to get a giver (the pool's setup): `ThreadsAt`, `OwnApart`, and `L`'s stacks, blocks and records
  apart (what makes `SpawnOk`'s `NewThr L i` no running thread's).
- The stack rows: `sysconf` 8 KiB, `dlsym` 16 KiB, `__xpg_strerror_r` 4 KiB, checked against glibc 2.41's source and
  the local glibc 2.44's code (stack painting): 1.4 KiB measured on `/sys`'s path, at most about 4.2 KiB on the
  `sched_getaffinity` fallback (a 4 KiB mask, `getsysstats.c`); `dlsym` 1.4 KiB; `__xpg_strerror_r` 1.9 KiB for an
  unknown number (C locale), 0.4 KiB for a known one.

**Use parameters** (30th read; the end theorem fixes them; also at `DrainEnds` as a comment): `S0` (the site's state;
`ThreadsAt` discharged from the setup), `L.p` (`reg m .rdi` at the site's call of `drain`), `L.tls` (the program's
`PT_TLS` size, ending at the thread pointer), `L.stack` (the real stacks; a worker's the USABLE stack, below its static
TLS and TCB, which glibc's `allocate_stack` puts at the top of its stack mapping: measured `[lo, tb - 0x130)`,
REALRUN-LAYOUT.md), `L.statics` (lane B's rows 11 to 13), `L.errnoOff`, `L.rseqOff`, `L.record` (the real ones),
`out` (the site's
`DrainOutAt`), `I` (the site's `QuietWait` invariant), `Post` (the job's), `H` (from the job's `Post`), `A` (P.08's
cuts), `rt` (the runtime); `StartSafe`'s `Lg` is `Call.ok`, its `R` framed by `StartHyp`, its `F` the complement of
`StartWr`.

## `DrainEnds` at `out`, and no panic (worker `ThreadPool23`, 1 Jan 2027)

- **`DrainEnds` strengthened** (trusted, plan owner approved, 26th read; `1cdd36f078` and the next commit;
  `drafts/live/DRAINENDS-OUT.diff`). It takes the site's invariant `I` (`QuietWait`'s). At `out`, thread 0's state,
  with its view as memory, is in `I` (registers, DF, place). The wait is over (`Waited L.p j`, `j < entryClosed`;
  `L.p` is `DrainSpecMachine`'s `reg m .rdi`). `Post` holds of the view. A later form may take the site's
  `QuietWait … J out I` as a premise, once the statement gains `J`, `slot`, `m`.
- **Plan owner's ruling: no claim panics.** This is each job's obligation, proved before the lift. A panic is no end
  of `DrainEnds`, so LIB-STEP's `DrainDone` stop branch names only `EndStop` (Main added this to `LIB-STEP.md`).
  The jobs and sites whose no-panic proof is still missing. This is agent 611611's list of 1 Jan; `CLAIMS-ENDS.md`
  part 2 is older. The exact table over all 71 sites will be `drafts/live/JOBS-NO-PANIC.md` (FrozenP08).
  - done, only named refused allocations left as ends: transpose, gathered, lanes, deep, hand-over, both `rows`
    jobs, `from_committed`, `RowsSums`, `StepSums`, `RecDrain` (on main); `OpenFolds`, `SlotSlices` with
    `BitFold::new`, `Skip`, `Witness::layer` (land40); earlier: grind, `fill_eq`, `g_powers`, `replicate`, D2, the
    back jobs, the append jobs, the count and fix passes, D3, the fills within `OpsFit`, C2.06;
  - no proof at all: `OpenStepSumsClosure02`, `OpenAtInstanceClosure1`, `ProverPartClosure1`, `ProverSumsClosure1`,
    `ProverSumsClosure12`;
  - under way (`ClaimsEnds`): `mle_eval_par`'s and `absorb`'s jobs;
  - not yet listed: WHIR, Bus, `table_sumcheck`, `build_leaves`/fill, the executor's claims (within `eventsFit`;
    outside it `LimitStop`'s panic is not refuted);
  - the sites with no `DispatchAt` (35) or with `PoolThere` as a premise with no producer (4), `SITES-71.md`, have
    no sequential site proof yet, so no no-panic proof either: WitnessProve 788/1057/1447; OpenOpen
    165/599/1008/1451/2142; ProverProveLayer 647/2597/5233/7140; LeafProveBalance 2499; TableSumcheckProve
    2258/4253/5176; GkrProveProductsWith 771/3563/3879/5758/6815/8044; DeepPassWithMessage 98; StackOpen
    307/649/2383; WhirRecursiveProver (10 sites); WhirRoundMsgLsb 293; WhirFoldLsb 85; WhirFoldAndMsgLsb 350.

## Next, in the coordinator's order

1. **Step 2, the rest** (draft `THREADS-step2.lean.txt` on Lucy; what is done of it is above):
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
  - `libCalls_exist`: a `LibCalls` with `MemCalls` and `TlsCalls` exists. Its `frame` and `agree` hold.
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
- **`drain_safe_foot`** (`Drain/Run.lean`, pool line): `SafeFoot` = `SafeAt` and `FootOn` (the steps write only `WrAt`: the frame, the counter at the thread's own `lock xadd`, the bytes `Wc v w` of its own claims). `Hyp.claim` runs `StepA tb (F ∨ ¬ Wc v w)`: a claim keeps every byte outside `Wc v w`.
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


## A thread's start (lane A, C12.09; worktree `a-thstart`, workers `ThreadStart` to `ThreadStart5`)

**The statement (approved in shape):** `start_safe` in `Threads/Start/*`, the safety form of `drain_safe`. Thread `i`
starts at `thread_start`'s entry, and the others keep `workerHand`/`StartRely` on the run. Conclusion: still in its
start, or at a NAMED stop (each with its cause, as `PoolInitEnd`), or at the first generation load. That load is
`Closure0Closure1Closure12` directive 51 (asm 233803; directive = asm line − 233752 in that function). There: RSP
`sp - 376`, R14 the pool, R13 `0`, and on its view `WORKER_ID = num`, `IN_TASK = 1`, `CURRENT = t + 16`, the entry's
handle `t` with `Once` word `0`, the count `c + 2` (`c ≤ x0`), `DTORS ≠ 0`. TLS goes through ONE accessor
(`blockOf tb o`).

**The library model (held trusted text; lands on Cody's word).** The approved design (plan owner, after
`ThreadsBreaker`'s eleventh read, `docs/ai/prover-fv/drafts/live/THREADS-review.md`); the diff against main is
`docs/ai/prover-fv/drafts/live/LIBSTATE-DESIGN.diff`.
- `Design/Run.lean`: `Sys … G` has `lib : G`, one per process; `Arch.step tb g s P` passes `P g' s'`;
  `Moves A tb g s g' s'`; `now l g' e` (an entry lands at once when its bytes are the library's after the call);
  `gives g g' e` (the guard over the bytes that leave the library).
- `Design/X64.lean`, `LibCalls G`: `call/rd/wr` on `g`; `own g` (meaningless bytes); `ok`, `ok_keep`, `mono`; `frame`
  outside `wr ∪ own g ∪ own g'`; `agree`; `fenced` (main's fenced-streaming clause, kept). `MemCalls`, `TlsCalls`
  (state unchanged; `rd`/`wr` are `libRd`/`libWr` with the `tls_index`'s 16 bytes at RDI the named read, and `TlsCall`
  lets the scratch below the return slot and the library's bytes change, as `TlsGetAddrSpec`), `OthersFenced`;
  `StartCalls` (atexit, five pthread calls); `AllocCalls` apart (free, malloc,
  calloc, realloc, posix_memalign). `free`'s block is in `heapR`/`heapW` (it reads and writes it; without it its
  contract cannot meet `agree`, the witness found it). `LibOff`; `Reads`/`Atomic`/`Keep` on `own`.
- `LibApart.lean`: `StartApart` = `startHeapAddrs` (the start's and the allocator's entries) `Nodup` and apart from the
  memory functions, `__tls_get_addr`, `syscall` (without pairwise apartness `StartCalls`' `returns` has no witness).
- `Lift.lean`: `StepAt … tb F R Lg s P`, `AtomAt … W R Lg`, `StepA … R Lg`: `Lg` is the library states a step may
  start from (a rely on `Sys.lib`, given to `run_step`/`run_lift` as `hg : ∀ k ≥ n₀, Lg (r.s k).lib`). A library step
  keeps `own` (same after it) and the view keeps its bytes; its entries that land at once change nothing the thread
  sees (`view_split`). `can_step_buf` takes `hg : Lg S.lib`.
- `Site/MemCall.lean`: `stepAt_mem`/`eventually_runStepIn` take `hM : ∀ g, Lg g → ∀ q, Wr q → ¬ own g q` and
  `hsp` on the new `Spawn`; `memCallIn_frame` moved here from `Site/Witness.lean`. `libCalls_exist` is for any `G`.
- `Start/Witness.lean`: `libCalls_all_exist` — ONE `LibCalls WLib` with `MemCalls ∧ TlsCalls ∧ StartCalls ∧
  AllocCalls ∧ OthersFenced`. `WLib`: blocks (one size, none in the hole), keys, owned bytes (none in the hole);
  `free` frees; the pthread calls and allocations return an error or nothing (`retSt`, `retG`).
- BUILD: `Design/*`, `Lift`, `Site/MemCall`, `Site/Witness`, `Start/Witness`, `Start/Walks`.
- ThreadsBreaker's Fourteenth read (and follow-up): clean after F1 (`Handed` allows `realloc` in place: `∀ n',
  B g p n' → Old p`) and F2 (`OwnApart Th`; `DrainEnds` asks it of `ThreadsOwn L`, each thread's stack, TLS block
  and `errno` word; `PoolLayout.errnoOff`, tied by `ThreadsAt` and `ErrnoCalls`, premises of `DrainEnds`). Plan owner approved (b54eea535c); lands on Cody's word. Lane B's
  certificate covers `StartApart` (`ProverAsm/P03Rec/Library.lean`). `start_safe` must fix its own bytes the same way.
- OWNERSHIP: `a-threads2` (`ThreadPool7`) owns `Lift`, `Atom`, `Drain/*`, `Pool/*`, `Site/*` (ported there; `AtomAt`
  and `StepA` take a read set `Rd`); `a-thstart` keeps `Start/*` and the StartCalls/AllocCalls part of `Design`.
  Merge `a-threads2` in before using its files.

**Done of the walks:** `Start/Walks.lean`, the loop head 0..51 (directive 0 the label, 1-7 the pushes and `subq`; so
directive = asm line − 233733 up to 39, one less after the dropped `#MEMBARRIER`): `sHead` 0→11, `sArr` 14→24/252
(the pool's words read only), `sCur` 25→27/240, `sInc` 28→31/282, `sOnce` 32→247/39/48, `sDec` 40→41/48, `sDrop`
42→48, `sGot` 50→51; cuts `[11, 12, 13, 24, 27, 31, 39, 41, 48, 49, 51, 240, 247, 252, 282]`, the frame 128 bytes.

**Landed state (worker `ThreadStart4`, 62d52ee149; waits for the plan owner's read of
`docs/ai/prover-fv/drafts/live/LIBSTATE-DELTA.diff`, the trusted change since b54eea535c, and lane B's
`P03Rec/Library.lean`, which must prove `StartApart glibcAlloc`):**
- `ErrnoCalls rt C off` is defined from `ErrnoLocationSpec`: at `__errno_location` a call is `ErrnoCallIn`, one
  `LibCallAt` step with no footprint of the caller's, RAX `tb + off`, the library's state unchanged, and it returns.
  `DrainEnds` takes `rt`. A stronger post (memory unchanged outside the scratch stack) fails `agree`: the library's
  own bytes may differ in the view. `LibCallAt`'s frame is `NoEffectPost` in the thread model.
- `AllocEntries` (`LibApart.lean`; `glibcAlloc` the current pin's names, the only place they appear):
  `AllocPc A`, `HeapPc A`, `heapR A`, `heapW A`, `AllocCallIn rt A`, `AllocCalls rt A`, `StartApart A`.
  `LibApart` dropped its allocator clause (`StartApart A` has it), and with it `LibApart.alloc` (`Site/MemCall`, no
  caller; ThreadPool7 told).
- `startHeapAddrs A` holds `__errno_location`. `libCalls_all_exist hA (hS : StartApart A) rt off Th` gives
  `ErrnoCalls` too.

**Done of the start's code (each module built, no walk stuck):**
- `Start/Walks.lean`: the single steps at the loop head's cuts (`tls12`, `tls13`, `tls24` at RAX plus the
  `@DTPOFF`, an alias; `inc27`, `dec39`; `once31`; `got48`, `got49`). The cold paths: `cInit` 240→242,
  `cInitRet` 243→244, `once244`, `cInitOnce` 245→250/34, `cOnceRet` 251→34, `cBack` 34→39/48, `cBounds` 252→255.
  282 is `ud2`. `.LBB576_4` is directive 34, not 32.
- `Start/ThreadStart.lean`: `thread_start` (directive = the asm's instruction and label count; frame 80 below the
  return address, RBP 72 in the 88-byte region; `tFrA` adds the 16-byte alignment of 8 and 24 for `vmovaps`).
  Walks between the cuts `tCuts`, and the single steps of the box (8, 36, 58, 59, 62), the handle's `ArcInner`
  (9, 19, 37, 40, 60), the thread-locals (15, 18 with an alias; 35, 85 through RAX), `DTORS` (24, 86) and the
  vtable's size word (69).
- `Start/LazyInit.lean`: `LazyKey::lazy_init` (frame 40 below the return address): walks between `lCuts`, and
  `DTORS+8`'s loads (5, 14) stepped alone.
- `Start/LazyCas.lean`: `cas30`, `lazy_init`'s `lock cmpxchgq` on `DTORS` (30) from any memory, as `join201`.
- `Start/Hooks.lean`: the `call_once` shim (240702: the closure's 56 bytes copied, then the hooks (23) and the pool's
  loop (26), `ud2` after) and the spawn hooks `Closure0Closure1Closure0` (an `align` directive at 48, the `#APP`
  markers no directives: the directive numbers are the dump's, not the asm's). Walks between `hkCuts`; the closure's
  words and `SPAWN_HOOKS` (its state byte at `@DTPOFF+8` by an alias, its word through R14) stepped alone.
- **The hooks' indirect calls (59, 63) are not reached** (worker `ThreadStart5`): the program installs no spawn hook
  (no `add_spawn_hook` in the pinned file; the dispatcher's `SPAWN_HOOKS` is `0` at the setup, `StdUsable`), so each
  worker's vector of hooks to run is `Vec::new()`. The loads of its capacity and length (32, 34) read `0`
  (`hkVecData`; `data32_r12`, `data34_rax`), and the walks from 35 (`hkVec0`) and 73 (`hkEnd0`) skip the loop (49 to
  64) and the buffer's `free` (76). `SpawnHooks::drop` takes the old hooks (it stores `0` through RDI), so from 24
  (`hkDropped`, `hkTaken`) the old count's `lock decq` (27) and `drop_slow` (30) are not reached either. The closure's
  data holding the zeroes is the start's premise, given at the spawn.
- **`thread_start`'s call through the vtable from the image** (`Start/Call68.lean`, worker `ThreadStart5`):
  `call68_run`: at 68, R12 `startVtableLabel` and its slot at `24` holding `startCallLabel` (the shim's entry,
  `shim_label`), the call is one step to the shim, return address 69, RSP 8 lower, other registers kept, reading the
  vtable and the frame, writing the frame. `call68_image` takes the slot from `ThreadImage` (the image's words that the
  threads' code reads, carried by `StartReady` and `WorkerImage`). That R12 is `startVtableLabel` is the box's
  (the start's premise, given at the spawn).

- **The statement** (`Start/Statement.lean`, worker `ThreadStart5`, a definition; its proof open): `StartSafe rt L S0
  Lg R F`, premises as `DrainEnds` (`ThreadsAt`, `ErrnoCalls`, `OwnApart (ThreadsOwn L)`); a thread at
  `thread_start`'s entry at `n` with `StartBox` (handle, closure data with the empty hooks vector, vtable
  `startVtableLabel`, pool, number), `FreshTls`, `ThreadImage` and the count `x0` on its view, the others keeping `R`
  (`KeepOn`) is at `StartSafeAt` at `M`: `RunsAt`, or an end of `StartEnd` (`refused`, `alloc`, `ready` at directive
  51 with RSP `sp - 376`, R14 `p`, R13 `0`, `WORKER_ID`, `IN_TASK`, `CURRENT`, the entry's handle and `Once` word, the
  count `c + 2`, `c ≤ x0`, `DTORS ≠ 0`). TLS through `blockOf tb o` only.
- **The count and the rely** (worker `ThreadStart6`, approved by Main): the count at the entry is `x0 + 1` (the box's
  reference and the others' `x0`, the `JoinHandle` that `pool()` drops after the spawn), `x0 + 3 < 2 ^ 63`; the
  thread's two at the end are `CURRENT`'s (ts 9) and the record's (loop head 27, kept by `initialize`); the box's is
  dropped at ts 60. `StartSafe`'s docstring has the derivation. New premises: `StartHyp Call Lg R (StartKept …)
  (StartWr …)` (R reflexive, transitive, keeps the thread's stack and TLS block, the box, the closure's 56 bytes, the
  workers' array and length, the record's handle and `Once` word; keeps `DTORS ≠ 0`; holds after equal writes to
  `StartWr`; ignores the library's bytes), `StartWr` apart from `F`, and `CountOn r i F tp o n M` with `o n = x0`
  (the others' references `o k` never grow, change only at their moves, and move the count by exactly their change).
  Both are INTERNAL premises: they are discharged where the workers are spawned, the pool's setup (`pool()`'s spawn
  loop, `PoolInit`/`Spawn`: the main thread's only later touch of the handle is the `JoinHandle`'s drop, and it
  writes none of `StartKept`), never left on a row (C12_09Start lists them `not checked`, "discharged at the pool's
  setup").

**Next:**
- The calls at the cuts, by `TlsCalls`, `StartCalls`, `MemCalls` and `AllocCalls glibcAlloc` (part 3, open). Done
  for it: `TlsCalls` names its reads and writes (3a28ab25ec), `StartCallIn` and `free` keep the library's bytes
  (`∀ q, own g q → own g' q`, 5528066427), `StepAt` lets a call take bytes (563676d7ce). ThreadPool9's `Lift` change
  is a-threads3 5fa6b9f51a (merge it once it is on main): the library clause's existence is an end taking nothing
  (`∃ g' st', (∀ q, own g q → own g' q) ∧ …`), and Q's premise is `(∀ q, F q → own g q → own g' q) → EndIn R P st →
  Keeps F d st.data.dmem → Q g' st` (the library's bytes may change); `stepAt_mem` shows the pattern. Then: one lemma in `Start/` as `stepAt_mem`, for a call whose
  contract at its place is `LibCallAt … Pre Post` (premises from `Lg` and the view, `R` reflexive and ignoring library
  bytes, `F` apart from `libWr`, `Spawn` never at the place, `wl` all addresses as `eventually_runStepIn`), and its
  instances at `thread_start` 14 (TLS), 29 and 93 (`pthread_setspecific`), 49 (`memcpy`: `stepAt_mem`), 53, 56
  (`pthread_self`, `pthread_setname_np`), 66 (`free` of the box); `lazy_init`'s key calls; the hooks' 13 (TLS);
  `register`'s tail call of `__cxa_thread_atexit_impl` (its TLS, `pthread_setspecific` and allocations are the
  fallback, not reached); the loop head's 11 (TLS).
  `drop_glue<[Box<dyn FnOnce()+Send>]>` (hooks 72) is ingested as `Runtime.DropBoxFnOnceSlice` on lane B's
  `prover-fv/worker/a/ingest-drop` 414031583d (after merging: `builds/fix-place-index`, `inventory.py`). It IS
  reached (`hkVec0` goes from 35 to the call at 72 with RSI, the length, `0`), so it needs its walk from a length `0`
  (its loop not entered).
- **Part 3's lemmas** (`Start/LibCall.lean`, worker `ThreadStart6`, on ThreadPool9's `StepAt` of c17fc09ac1: a
  library call's ends keep `F` outside the library's bytes): `stepAt_lib`, a call whose contract cut to its label is
  one `LibCallAt` with pieces that may name the library's state (`LibPre` its premises on the view, `LibRet` a
  return), is a `StepAt` when `R` is reflexive and ignores the library's bytes and the contract's `Post` keeps the
  library's bytes. Its instances by entry: `stepAt_start` (any of `startLabels`, with the disjunct lemmas
  `startIn_atexit`, `startIn_self`, `startIn_setname`, `startIn_setspecific`, `startIn_keyDelete`,
  `startIn_keyCreate`; `startKeep` gives `hown` as `.2`), `stepAt_errno`, `stepAt_free` (`AllocCalls`), and
  `stepAt_tls` (`TlsCalls`, not a `LibCallAt`: its return built by `Site.retWith`); `memcpy` is `Site.stepAt_mem`.
  The sites map to them: ts 14, hooks 13, loop head 11 → `stepAt_tls`; ts 29, 93 and `lazy_init`'s
  `pthread_setspecific` → `startIn_setspecific`; ts 49 → `stepAt_mem`; ts 53 → `startIn_self`; ts 56 →
  `startIn_setname`; ts 66 → `stepAt_free`; `lazy_init`'s `pthread_key_create`/`pthread_key_delete` →
  `startIn_keyCreate`/`startIn_keyDelete`; `register`'s tail call → `startIn_atexit`. What each site supplies
  (`hpre`: stack, alignment, a live key through `Lg`; `hP`: the walk's state after the return) comes from the walks
  and is stated where `start_safe` composes them.
- **The callees' walks** (`Start/Callees.lean`, worker `ThreadStart6`): `register` is `Runtime/Register.lean`'s
  `head`/`tail` (a tail call of `__cxa_thread_atexit_impl`, the slot not `0`: one `StartCalls` call); `SpawnHooks::drop`
  from a `0` word is `ProverAsm.Runtime.Spawn.HooksDrop.wEntry`; `OnceLock<Thread>::initialize` is walked there
  (`iHead`, `iRet`). **Open:** a new worker's record is not complete, so the start calls futex `Once::call`
  (`Isa/OnceCall`, ingested) from `initialize` (16), which calls the `call_once_force` closure of
  `OnceLock<Thread>::initialize` through the vtable `.Lanon.607ba1a7bd7acfc380732952602b524f.11`. That closure is
  NOT ingested (lane B), and `Once::call` has no walk in the threads' model (`lock cmpxchg` of the `Once` word, the
  closure, the swap to COMPLETE `0`, the futex wake when a waiter queued: a `syscall`).
- `start_safe`: a `StepAt` variant whose library steps depend on `g` (keys live, through `Lg`). It fixes its own
  bytes as `DrainEnds` does (`ThreadsAt`, `ErrnoCalls`, `OwnApart`). **Started** (worker `ThreadStart6`):
  `Start/Segs.lean` has the loop head's frame segments as runs on its frame alone (`HAt k fsp p j`: pc, RSP `fsp`,
  R14 the pool, the frame mapped; `sCur_run`, `sInc_run`, `sOnce_run`, `sDec_run`, `sDrop_run`, `sGot_run`, the
  last ending at 51, `StartEnd.ready`'s place), and `Start/Lift.lean` lifts such runs to `StepAt` under `StartHyp`
  (`eventually_stepAt_start` for any bytes `X` in `StartKept` and `StartWr`; `frame_stepAt` for a frame, in the
  thread's stack). `StartHyp.wr` now takes the step's bytes `X ⊆ W` (as `drain`'s `Rely.wr` takes its frame), so a
  segment's equal writes need agree only on `X`.
  **The other frame segments** (worker `ThreadStart7`):
  - `Start/Frame.lean` is the walk on one frame for any function (`FAcc b n`, `envF`, `fwalk`), with the leaf lemmas
    (`leaf_mapped`, `leaf_ptr`, `leaf_saved`, `Saved`, `load_frame`) and the branch conditions as registers
    (`zero64_eval`, `zero32_eval`, `zero32s_eval`, `eq64_eval`, `dec64_eval`).
  - `Start/TSegs.lean` has `thread_start` (`TEntry`, `TAt`: RSP `fb + 8`, RBP `fb + 72`, with `fb` 8 modulo 16 for
    `vmovaps`): `head_run` … `clos_run` on the path to the shim's call (68), and `key2_run`, `lazy_run`, `spec2_run`
    for `DTORS`' first registration.
  - `Start/LSegs.lean` has `lazy_init` (`LEntry`, `LAt`, `LRet` at the return 42; `keyAt` the keys'
    4-byte words in the frame).
  - `Start/HkSegs.lean` has the spawn hooks (`HkEntry`, `HkAt`, `HkRet` at 85).
  - `Start/ShSegs.lean` has the shim (`shHead_run` reads the closure's 56 bytes, read only, and writes the frame;
    `shLoop_run`). `shEntry`'s closure region is now 56 bytes, `StartKept`'s `dp 56`.
  - Each leaf states its branch condition on the registers or the frame at the segment's start, and the registers
    that the next cut uses: callee-saved (`Saved`), call arguments, and the values the next access reads through.
  - `Start/Lift.lean`: `frame_stepAt` is one lemma for every frame. `eventually_stepAt_start` takes a read set `Rd` and
    a write set `Wr` apart, so the shim's head lifts with the closure's bytes (`StartKept`) read only.
  - What the composition still has to carry: a frame's words from one segment to the next, across the accesses and
    the calls. The leaves state the restored registers (`LRet`, `HkRet`) and the shim's loop arguments as the frame's
    words at the segment's start. The stores that put them there are in the earlier segments' `Match` (its memory
    part), which no run states yet.
  - For the accesses: a one-region access walk is `fwalk` with `envF a n` when its region is written, as the count's
    `lock incq` is. A read-only region (the box, `DTORS`, the vtable) needs the env's `roRegions`, as `call68_run` has
    it, so that its write set is empty.
  - The accesses' leaves (checked with `#eval` on `run … [i+1] i`) are all one step to `i + 1` with no condition:
    - the box's reads set R15 (8, 36), R14 (58, the closure's data), R12 (59, the vtable) and RDI (62) from its
      words at 0, 8, 16 and 0;
    - the `ArcInner`'s set RCX (19, the id at 16), RSI (37, the name at 24) and RAX (40, the length at 32);
    - `DTORS` (24, 86) sets RDI;
    - `cur35` and `id85` are stores through RAX, and `tls15` and `tls18` are accesses at RAX plus the `@DTPOFF`.
  - An access walk has one region, not the frame. So carrying `TAt` across it needs a lemma that the walk's run
    changes no byte outside its write set, at least that the frame stays mapped. No such lemma is in `Sym/Access.lean`
    (`AllAcc` says only which bytes are accessed). It can come from `Elf/X64/Frame.lean`'s `step1Acc_sim` with a
    relation "equal outside `Wr`", or the access walk can take the frame as a second region, as `call68_run` does.
  - The image's words the start reads are now in `StartKept` (`StartImage`, Main's decision): the GOT entries of
    `threadSyms`, the worker closure's vtable (32 bytes), the handle closure's vtable slot, and the `tls_index`es.
    They are read at `vt69`, `call68` and the loop head's GOT loads. The premise is internal and is discharged at the
    pool's setup, because the image is read-only to every thread: the GOT after RELRO, the vtables in
    `.data.rel.ro`.

  **Next, in order (superseded by `ThreadStart8`'s list below, and that by `ThreadStart10`'s):** the accesses at the cuts as one-step `StepAt`s on their words (`tls*`, `inc*`/`dec*` on the count
  with `CountOn`, `cur35`, `id85`, the box, `DTORS` with `StartHyp.dtors`); the calls by `Start/LibCall.lean`; then
  the composition as `drain_safe`'s (`Lift.step_upto`, `RunsAt`, `AtomOn`), carrying the facts of `StartEnd.ready`
  (the TLS words through `blockOf`, the record's words, the count `c + 2` from `CountOn`).
  - Blocked on walks: `Once::call` and the `call_once_force` closure. The closure is not ingested yet; its mangled name
    went to lane B, and it is the only function on the start's path still missing.
  - To write: the walk of `drop_glue<[Box<dyn FnOnce()+Send>]>` from length 0. It is `Runtime.DropBoxFnOnceSlice`, on
    main since `f80653ccb3`.
- **The start's premises P1 to P4 and the stops** (worker `ThreadStart8`, approved by Main). `StartSafe` now also
  takes, all internal, each discharged at the pool's setup where the workers are spawned:
  - `StartStackIn L i rt sp` (the `startDepth rt = startFrames + rt.budget` bytes below `sp` and the return address
    in `L.stack i`: `pthread_create` starts the thread at its stack's top) and `StartStack` on the view (mapped,
    not wrapping, `sp % 16 = 8`). `startFrames` is `2048`, a bound on the frames down to the loop head and
    `OnceLock::initialize`, to be checked once `Once::call`'s closure is walked.
  - `StartTlsIn L i tb` (the words of `startTlsWords` in `L.tls i`: the loader's block) and `StartTls` (mapped).
  - `StartHandle d tp np nl`: the `ArcInner`'s 40 bytes mapped, the name `np` and its length `nl` (the pool names
    its workers), the name's `nameCopy nl` bytes that `thread_start` copies mapped. `StartKept` gains the handle's
    words at `tp + 16` (24 bytes) and the name's bytes (a `Thread`'s id and name never change), so `StartSafe` takes
    `np`, `nl`.
  - `StartRecord d p wp num`: `num` below the workers' length (`poolWorkersLen`; the bounds panic at the loop head's
    252 is not reached), the record's `Once` word futex INCOMPLETE `3` (the pool makes the records fresh, only this
    worker initialises its own), its handle word mapped.
  - The row checks `StartStack` (`rt.budget = 2048`), `StartTls`, `StartHandle`, `StartRecord`: they hold on
    `keccak` and `recursion` (both workers). `StartStackIn`/`StartTlsIn` are not checked (`L` free). The row's
    `StartHyp` is listed by parts and `eq_o` is its key now; `run.py complete` is clean.
  - **The stops need no new `StartEnd` constructor** (Main agreed): `refused` names `thread_start` 97 and
    `lazy_init` 60 (`key::unix::fail`) and 47, 55 (`write_fmt` with the keys' messages); `thread_start` 99 and the
    loop head's 282 (the count's `ud2`) are not reached by `x0 + 3 < 2 ^ 63`, `thread_start` 104 by `FreshTls`
    (`CURRENT` and `ID` `0`), the hooks' 96 (`panic_access_error`) by `FreshTls`'s `SPAWN_HOOKS` state byte `1`.
- **The single accesses, part 1** (worker `ThreadStart8`, `Start/Access.lean`): `eventually_keep` (a confined run
  changes no byte outside its write set, from `step1Acc_frame`), `acc_one` (a one-step access walk as a run to its
  leaf, with that frame), `reg_read` (a read of a read-only region's word into a register, no byte changed), `w_one`
  on one writable region with `same_of_nowr` and `word_of_wr`. `thread_start`'s instances: `box8_run`, `box36_run`,
  `box58_run`, `box59_run`, `box62_run`; `tls15_run` (ZF is `CURRENT = 0`), `tls18_run` (`ID` into RDX),
  `cur35_run`, `id85_run` (the stores, the word written, nothing else). `Start/Lift.lean`: `ro_stepAt` (read-only
  on kept bytes, any `F`) and `word_stepAt` (a kept word the thread alone writes) lift them to `StepAt`.
- **Frame words across segments, part 1** (`Start/Frame.lean`): `leaf_word_reg` (a word a leaf wrote from a
  register, the walk's writes checked by `decide`), `leaf_word_kept` (a word no write of the leaf covers),
  `mapped_same`, `wordOf_same` (bytes apart from a step's writes). `lhead_saved` and `hkHead_saved`: the prologues'
  saved words that `LRet` and `HkRet` restore from. `thread_start`'s own saved words need no carrying: the start
  never returns from the shim's call at 68.
- **The single accesses, part 2** (`ThreadStart8`): `StartHyp` takes `tp` and gains `mapped` (Main's word: `DTORS`'s
  8 bytes and the count's 8 bytes at `tp` stay mapped under `R`; `DTORS` is `.bss`, the `ArcInner` is live while
  this thread holds a reference; discharged at the pool's setup; the row lists it `not checked`). The `ArcInner`'s
  reads are walked again on its 24 kept bytes (`tArcRo`: R15 the region's base less 16; `idRo19`, `nameRo37`,
  `lenRo40`) and stated as `id19_run`, `name37_run`, `len40_run` (`reg_read` takes the base register's offset).
  `Start/Lift.lean`'s `view_stepAt`: a step that reads a word the others may change (from every view), writing only
  `Wr`, is a `StepAt` whose end keeps `K` outside `Wr` as the thread's own memory held it.
- **Next, in order** (the accesses left, then as before):
  - `vt69`, `box62` and the code after 68 are not on the start's path (the shim's call does not return before the
    generation load; `drop_slow` at 63 is not reached): no need to lift them.
  - **Done, part 3** (`ThreadStart8`): the words the others may change as ONE step from any memory
    (`DrainWalk.oneStep`, its state `tNext j S` checked by `rfl`): `dtors_step` (24, 86: RDI the key's word, no byte
    changed) and its lift `Lift.dtors_stepAt` (from every view, by `view_stepAt` and `StartHyp.mapped`; RDI the
    word in the end's memory); `cnt_step` (9, 60: the count's 8 bytes alone, `tCnt`; the word the leaf's `v`, no
    other byte changed, the flags as `tNext j tCnt` gives them).
    `Lift.cnt_stepAt`: its lift from every view `d` (the post names `d`, related to the thread's memory by `R`, and
    the count's new word `v` on `d`), the count's 8 bytes apart from `F`.
  - Next: the count's value from `CountOn` at the composition (the `d` of `cnt_stepAt` is the view at that moment);
    evaluate `v` (`x ± 1`) and the flags for `inc_run`'s and `drop_run`'s branch conditions. `AtomOn` will want the count's and `DTORS`' steps as `StepA` (one piece, as
    `Drain/Run.lean`'s `ctr_at`): `stepA_any` with `one_reads`.
  - The loop head's `tls12`, `tls13`, `tls24` (`word_stepAt`), `once31` (kept), `got48`, `got49` (`StartImage`),
    `inc27`, `dec39` (as `inc9`). The hooks' and the shim's accesses.
  - Then the calls (3), the composition (4), `Runtime.DropBoxFnOnceSlice` from length 0, and the walks of futex
    `Once::call` and its closure `Runtime.ThreadCellInitClosure` (lane B landed it, a1176c4778: every function on
    the start's path is ingested now), which also fix `startFrames`.
- **Worker `ThreadStart9`** (each module built alone; `run.py complete` not re-run):
  - `Start/Count.lean` (`61d8e37d95`, `a0f1c65589`): `one_cnt`/`one_dtors` (one aligned 8-byte span, so
    `OnePiece`), `cnt_stepA`/`dtors_stepA` (the count's and `DTORS`' steps as `StepA` for `AtomOn`, reading only
    their word); `cnt_inc`/`cnt_dec` (the count `x` to `x + 1` with SF = OF, ZF clear below `2 ^ 63 - 1`; to `x - 1`
    with ZF clear from `2`: the branches of `inc_run`, `drop_run`, `sInc_run`, `sDec_run`); `RmwStep`, `rmw_step`,
    `rmw_mem` (a `lock` read-modify-write of one word in the run: it drains, the view is memory before and after, the
    word goes `x ± 1`, nothing else changes; the run-level form to combine with `CountOn` at `step_upto`'s `m'`, as
    `Drain/Run.lean`'s `xadd_mem`/`xlift_of`), instances `incStep9`, `decStep60`, `incStep27`, `decStep39`;
    `flush_lock_at`, `not_lib_at` (any placed code).
  - Alignment (`c562764cd6`, Main's word): `StartHandle.align` (`tp` 8-aligned) and a `StartSafe` premise `DTORS`
    8-aligned (the Host does not fix the label; it is `LinkOk.align` of `(dtorsKeyLabel, 8) ∈ setupImage.aligns`,
    `ColdPool.lean:113`, at the pool's setup). The row checks both (`StartHandle`, `eq_hMod`).
  - `Start/HeadAccess.lean` (`a0f1c65589`): `tls12_run`, `tls13_run`, `tls24_run`, `once31_run`, `got_run` (48, 49;
    the slot word a hypothesis). Lifts: `word_stepAt` (thread-locals, the `Once` word), `ro_stepAt` (GOT slots).
  - **`syscall`'s GOT slot** (`4ed23bd0a9`): the loop head's 48 reads it but `threadSyms` lacks it. Main's ruling: a
    `StartSafe` premise `WordAt view (gotAddr "syscall") 8 …` and `StartImage` keeps the slot (the row checks it,
    key `WordAt`; the count's and `wp`'s are now `WordAt#2`, `WordAt#3`) UNTIL lane B's Bridge rebuild with the fs
    base adds `"syscall"` to `threadSyms`; then replace the premise by `ThreadImage`'s slot.
  - `Start/OnceWalks.lean` (`4ed23bd0a9`): futex `Once::call` walked (`oHead`, `oJmp`, `oReload`, `oLoop`,
    `oWait`, `oAfter`, `oWake`; frame 112, the `Once` word; cuts at the GOT loads 14/15, the wait 62, `errno` 65,
    the closure's call 76, the wake 86, the return 95, the loop heads 18/20/48), the `call_once_force` closure
    (`cWalk`, to its return; the `unwrap_failed` calls cut), `drop_glue` of the hooks' slice from length `0`
    (`dHead`, to its return 42). No run lemmas on them yet (as `TSegs.lean`'s over `fwalk`).
  - **`startFrames`**: the frames reach `sp - 552` (the closure under `Once::call` under `initialize` under the loop
    head); the deepest library call is `Once::call`'s futex `syscall` at RSP `sp - 536`. `2048` stays (a bound).
  - **Left, in order:** the run lemmas of `OnceWalks` (leaf facts: the `lock cmpxchgl` from `3` to RUNNING, the
    closure's store of the handle, the `xchgl` of COMPLETE `0`, no waiter queued so no wake); the hooks' and the
    shim's accesses; the calls (part 3 instances); the composition `start_safe` (`Atom.step_upto`/`run_upto` with
    `StepA` runs, `rmw_mem` at the count's steps with `CountOn`).
- **Worker `ThreadStart10`** (each module built alone):
  - Row keys: `run.py complete --rows C12_09Start` ok (77 keys; `WordAt` is `syscall`'s slot, `WordAt#2` the count,
    `WordAt#3` `wp`, `eq_hMod` `DTORS`' alignment, as ThreadStart9 guessed). `check --own lane-a4`: no `FAILS`;
    `recursion` holds everywhere incl. `+ ready` (workers 1 and 3), `keccak` holds for the first worker (the seventh
    not reached: one worker), `plain` not reached; the row is `partly` for that reason only.
  - `Start/OnceSegs.lean` (`ec6245060d`): futex `Once::call` on its frame and the `Once` word (`OAcc`, `OAt`,
    `OSaved`, `ORet`): `oHead_run` (0→14), `oJmp_run` (16→20), `oLoop_run` (20, word `3`: `lock cmpxchgl` to
    RUNNING `1`, then the closure's call at 76 with RSI the `OnceState` at `fb + 32`, word `0`, `poisoned` `0`),
    `oAfter_run` (77: `xchgl` of COMPLETE `0`; old value `1`, no waiter bit, so no futex wake; to the return 95).
    `cWalk_run`: the `call_once_force` closure stores the value slot's word (the `Thread`, i.e. `tp`) in the record's
    handle word and zeroes the slot and the environment's word 0; the `unwrap_failed` calls not reached. On the start's
    path the futex wait (62), `__errno_location` (65) and the wake (86) are not reached (no other thread writes the
    word), so `FutexCalls` is not needed by `start_safe`. `Start/Frame.lean`: `word_sym_at`, `word_val_at`,
    `word_kept_at` for any region of any walk.
  - `Start/HkAccess.lean` (`772ddb33e4`): the spawn hooks' accesses: `data9_run`, `vec0_run` (32, 34: the zero
    words), `data33_run` (the closure's data, read only: `ro_stepAt`), `state15_run`, `tls19_run`, `tls21_run`,
    `tls92_run` (`SPAWN_HOOKS`: `word_stepAt`). The shim's one access (the closure's 56 bytes) is `shHead_run`'s.
  - `Start/CallSites.lean` (`150d16d8d6`): the call instruction of every call site as one step: `got_call`
    (`callq *l@GOTPCREL`: frame and slot read, the return address written), `plt_call`, `reg_call`, from one-step walks
    ending at a `CallLeaf` (`callLeaf_sites`): ts 14, 29, 49, 53, 56, 66, 93; `lazy_init` 8, 17, 22, 33; loop head 11;
    hooks 13, 23, 72; `Once::call` 62, 65, 86. `Start/Lift.lean`'s `frameRo_stepAt` lifts `got_call` (the slot in
    `StartImage`). `Start/SiteCalls.lean`: `got_then`/`plt_then` chain the call instruction and the library's step
    (given at every `CallEnd` state) into one `Eventually StepAt` run; each site's instance is `got_then … tsSpec29
    callLeaf_sites.2.1 …` with `hcall` from `stepAt_start`/`stepAt_free`/`stepAt_tls`/`Site.stepAt_mem`.
  - Promised to `ThreadPool13` (the pool's dispatch rely, `OthersOpen`'s `Woken`): at the assembly, in
    `Threads/Start/Run.lean`, `Start.once_mem` (per move of worker `i` in its start, over memory: the `Once` word at
    `0` stays `0` and the handle word stays; a move that makes it `0` leaves the handle word `σ.thr i`) and
    `Start.once_buf` (while the word is `0`, `i`'s buffer names neither word). Both locked steps drain the buffer;
    the handle's plain store precedes the `xchgl`. `num = i` and `σ.thr i = tp` are spawn-side premises.
  - **Left, in order:** (3b) at each site, `hcall` of `got_then`/`plt_then`: the library step by its contract (`stepAt_start` with
    `startIn_setspecific` at ts 29/93, `startIn_self` 53, `startIn_setname` 56, `startIn_keyCreate`/`keyDelete` at
    `lazy_init`; `stepAt_free` 66; `Site.stepAt_mem` 49; `stepAt_tls` at ts 14, hooks 13, loop head 11; `register`'s
    tail call `startIn_atexit`), each composed with its `got_call`/`plt_call` as one `Eventually StepAt` run from the
    site to the return address, the site's `LibPre` from the segment's leaf; (4) `start_safe`'s assembly as
    `drain_safe`'s, with `once_mem`/`once_buf`.
- **Worker `ThreadStart11`** (each module built alone; after it, `ThreadStart12` below):
  - **`TlsCall` fix** (trusted, `da69aa4a4c`, approved by the plan owner through Main, on main): `TlsCall`'s return
    now also has `SavedOff own m m'`, `HoleKept m m'` and `m'.df = false`, as `LibCallAt`'s. Without them every
    register but RAX and RSP, and the scratch stack's mapping, came back arbitrary from `__tls_get_addr`. Users adapted:
    `stepAt_tls` (`retWithF`) and `Site/Witness.lean` (`w_frame`, `w_agree`).
  - **3b, the library's step at each call site** (`Start/SiteLib.lean`): `lib_at` (`LibCallAt` contracts: the
    `StartCalls` entries and `free`) and `tls_at` (`TlsCalls`) give the step at any `CallEnd` state. The contract's
    premises come from `SiteOk`: at the site the frame and the call's stack (`callStk`: the `rt.budget` bytes below
    the return address, and the return address) are in the thread's stack (`StkOf`), the call's stack is mapped,
    RSP is 16-aligned and DF is clear. The step returns to `LibBack`: the return address, RSP as at the site, the
    stack outside `callStk` and the named writes `Wn` as at the site, its mapped bytes still mapped, the callee-saved
    registers, DF clear, and the contract's guarantee. `got_lib` and `plt_tls` chain them with the call instruction
    (`got_then`, `plt_then`) into one run from the site. `start_cut` and `free_cut` cut `StartCalls` and
    `AllocCalls` to a label (`got_lib`'s `hcall`), and `callEnd_key` carries the key argument from the site. The
    instances are `got_lib … tsSpec29 callLeaf_sites.2.1 (start_cut hS … startIn_setspecific) …`, one per site; each
    site's `Pre` (a live key through `DtorsLive`, the name's NUL byte, the out word of `pthread_key_create`) comes
    from its segment at the composition. `CallEnd` (and `got_call`, `plt_call`, `reg_call`) now also states that the
    frame is mapped. The memory call at ts 49 is `Site.stepAt_mem` on `MemCallIn` at the `CallEnd` state.
    `register`'s tail call jumps rather than calls, so it is `stepAt_start` directly at its jump's end.
  - **`start_safe`'s premises** (`Start/Hyps.lean`, Main's decision: theorem premises, `StartSafe` unchanged):
    - `StartLibs`: the contracts `StartCalls`, `TlsCalls`, `MemCalls`, `AllocCalls glibcAlloc … HostImage`,
      `LibApart` and `StartApart glibcAlloc`, with `ok` along `Lg`, the entries at `lib` places, and `Spawn` at none
      of them. Main asks that these be exactly the end theorem's contract assumptions; tell Main if a form differs.
    - Internal run premises, **obligations of the pool's setup**:
      - `DtorsLive` (c'): once `DTORS` holds a nonzero key, that key stays live;
      - `StartNoRead`: no other thread reads the thread's stack or the box during its start. glibc's TCB is the
        library's own, kept out of `L.stack i` by `OwnApart`.
    - `stk_not_own`: the stack is none of the library's, by `OwnApart (ThreadsOwn L)` and `i < L.T`.
  - **Found for part 4: a library call whose contract changes the library's state cannot keep `StartKept` in its
    `P`.** The contract's frame allows changes on `own g'`. `P` cannot name `g'`, and `Lg g'` is not known inside
    `Eventually`. So after such a call (`StartCalls`, `free`), the kept bytes outside the stack and the TLS block (the
    box, the closure's 56 bytes, the record, the handle's words, the image) are known only at the run level. There,
    `Quiet` with an `F₂` holding `StartKept` minus the thread's own writes keeps them on the view
    (`can_step_buf`: `Keeps (F ∧ ¬ own S'.lib)`), and `S'.lib` is in `Lg`. `StartHyp.keep` and `StartHyp.lib`
    together imply that no state of `Lg` owns a byte of `StartKept`: change `d` at the byte and `R` still relates
    the two memories. So the composition splits at each such call and takes it with `step_upto`, as `drain_safe`
    takes its `lock xadd`, then restarts `run_upto` on the next segment. `TlsCalls` and `MemCalls` leave `g` as it
    is, so those calls can stay inside a segment's `Eventually`. The stack and the TLS block are `ThreadsOwn`, so
    `OwnApart` keeps them in every `P`.
  - **Left, in order:**
    - `AtomAt` of each step, for `AtomOn`. **Done:** `eventually_stepA_start` and `frameRo_stepA`
      (`Start/Lift.lean`) cover the confined segments, and `got_thenA`/`plt_thenA` (`Start/SiteCalls.lean`) the call
      instruction with a library step given as `StepA`. `atomAt_kept` (`Start/SiteLib.lean`) gives a library call's
      `AtomAt` when its reads are kept bytes (`libRd`: the stack, the image's `tls_index`, `oldBlk` the box) and its
      writes are in `W` (`StartNoRead`'s stack and box). The memory calls use `Site.atomAt_mem`. **Left:** read set
      `Rd := StartKept` for every step (`AtomAt.mono`, `Lift.eventually_rel`), and the `rd` clauses of the contract
      cuts (`start_cut`, `free_cut` give `wr` only; `StartCalls`' `.1`, `AllocCalls`' `.2.2 … .1`, `TlsCalls`' `.1`).
    - The composition `start_safe` (part 4), as `drain_safe_rd`. It runs from `PosA` through each segment
      (`pos_upto`, with `StepA` runs), takes the count's steps with `rmw_mem` and `CountOn`, and takes the
      `StartCalls`/`free` calls one at a time, as above. It carries `StartEnd.ready`'s facts: the TLS words through
      `blockOf`, the record's words, `c + 2` and `DTORS ≠ 0` (`StartHyp.dtors`). It takes `StartLibs`, `DtorsLive`,
      `StartNoRead`, `hsys`/`hsp` (in `StartLibs`) and `stk_not_own`'s premises.
    - `Start.once_mem` and `Start.once_buf` (promised to `ThreadPool13`, in `Threads/Start/Run.lean`) are facts of
      the same composition: which moves worker `i` makes in its start. They come with part 4.
- **Worker `ThreadStart12`** (each module built alone: `Start.Run`, `Start.Hyps`, `Pool.Off`):
  - **The read set** (a17614ed19, `Start/SiteLib.lean`): `StartRd` (`Start/Statement.lean`) = `StartKept ∨ StartWr`:
    the kept bytes, and the start's own writes, of which the count at `tp` and `DTORS` are read (in one piece). Not
    `StartKept` alone, as planned: those two words are not kept. `stepA_rd`, `eventually_rd` lift any step or run
    whose `Rd ⊆ StartRd` (the frame, the kept words, `tp`'s and `DTORS`' 8 bytes). The contracts' read clauses:
    `start_rd`, `free_rd`, `tls_rd`; a call site's `AtomAt … W StartRd`: `site_atom` (generic: reads `libRd` of named
    kept bytes, writes `libWr` of named bytes in `W`, the stack in `W`), instances `start_atom` (`startR` kept,
    `startW` in `W`), `free_atom` (the freed block kept and in `W`: needs the box's block in `B` of size `≤ 24`, from the
    spawn), `tls_atom` (the `tls_index` kept). The memory call (ts 49) is `Site.atomAt_mem`.
  - **`Spawn`'s premise form** (Main asked): the drain's theorems take `hspL : Spawn … → lib st.pc` and
    `hsp : Spawn … → ¬ MemPc st.pc` as separate premises (`Site/Generic.lean`, `Site/MemCall.lean`), the pool's also
    `Spawn … → st.pc ≠ syscall` (`Pool/Off.lean`, `Pool/Site0Run.lean`); `DrainEnds` itself takes none (`Spawn` is a
    parameter of `arch`). `StartLibs` now has them in those forms: `spawnLib` (= `hspL`), `spawnMem` (= `hsp`),
    and `spawnOff` for the start's own entries (`StartPc`, `__tls_get_addr`, `free`). It has no `≠ syscall` clause
    (`StepAt`'s own `s.pc ≠ syscall` covers the start).
  - **The place in the running case** (9583fdf156, Main's request for `PoolOff3`'s `worker_off`): `StartSafeAt`'s
    running case is `RunsAt ∧ ∃ t', (r.s M).thr i = some t' ∧ StartPlace lib t'.st.pc`. `StartPlace`: a library place,
    a directive `j < c.length` of a function of `startCodes` (thread_start, lazy_init, the shim, the hooks, register,
    `SpawnHooks::drop`, the hooks' drop glue, `initialize`, `Once::call`, its closure), or of `Closure0Closure1Closure12`
    with `HeadPath j` (`j < 51` or `240 ≤ j ≤ 282`). `PoolOff3` told the form.
  - **The run-level pieces** (`Start/Run.lean`, 9583fdf156 and 4beac2f188): `StepP … Ok` (a `StepA` from a place
    `Ok`), `SPos` (`PosA` and `ReadOn Rd` from `n`), `run_upto_pc` (`run_upto` keeping the place), `spos_upto`
    (`pos_upto` with reads and places: `RunsOk` at `M` or the run's end at a fresh moment), `call_upto` (a
    state-changing library call taken alone with a larger `F₂`: after it at `m' + 1`, every byte of `K` and `F₂` on the
    view is as at `m`, from `KeepOn` over the wait, `QuietAt` of the call and `hno`, which is `StartHyp.not_own` for
    `StartKept`), `count_keep` (the count on the view is the thread's `v` plus the others' `o k` over a span whose
    steps of the thread keep the count's bytes; the count's own `lock` steps by `rmw_mem` with `cnt_inc`/`cnt_dec`),
    `place_lib`, `place_code`, `place_head`, `stepP_of`.
  - **What blocks the places of a segment's steps**: the frame walks give `Eventually (FAcc b n)` with no place per
    step. `PoolOff3`'s `Pool/WalkPc.lean` (on `a-pooloff` a65c775f11, not on main) has `walk_thenPc` with
    `step1AccPc` (each step at `k + j`, `j ∉ cuts`) but not `j < code.length`; it is at hand in `walk_okPc`'s succ case
    (`hds : code.drop i = d :: ds`), and `PoolOff3` will not change it: copy it to `Start/` with
    `NotCut k cuts a := ∃ j, a = k + j ∧ j ∉ cuts ∧ j < code.length` (Off.lean destructures its `step1AccPc` with a
    fixed pattern: do not edit it in place). Then `fwalk` as `fwalkPc` to `Eventually (FAccPc …)` and the segment lemmas
    on it. The loop head's walks (`Closure12`) need `HeadPath j` too, which `j ∉ cuts` does not give: add the loop's
    directives `51 ≤ j < 240` and `j > 282` to the head's cuts (no walk reaches them, so no leaf changes) or carry `ok`
    through `walk_okPc` generically.
  - **Done of that** (6c11d40edd): `Start/WalkPc.lean` is the copy, with `j < code.length` in `NotCut` and
    `step1AccPc` (in `Start`'s namespace, beside `Pool/WalkPc.lean`, now on main: merge the two when `Off.lean`'s
    patterns can take the extra conjunct). `Start/Run.lean`: `not_lib_pc`, `eventually_stepP_start` (a walk's run of
    kept bytes to `StepP` from the code's places). Next for the places: `fwalkPc` (as `Start/Frame.lean`'s `fwalk`, by
    `walk_thenPc`) and the segment lemmas on it; the loop head's `HeadPath` as said above.
  - `Pool/Off.lean` adapted to the new `StartSafeAt` (its two `rcases hso.2` take `⟨⟨hq, -⟩, -⟩`).
  - **Condition C1 (reviewer's 19th read, through Main):** `StartLibs` extends `LibContracts` (LibFix's change, merged at e30607aca2; not on
    this branch before) but keeps its own `off`, `B`, `K`. `start_safe` must UNPACK the `LibModel` premise at
    `L.errnoOff` (`StartSafe`'s) to get its contracts, never take a second `StartLibs` at a free `off`, or the errno
    gap reopens. Plan the assembly so.
  - **The places of the frame walks** (261b196e5e): `Start/Places.lean` (`startCodes`, `HeadPath`, `CodePc`);
    `FAcc b n` now carries `CodePc s.pc`, and `fwalk` proves it by `walk_okPc` (autoParams: `code ∈ startCodes` by
    `simp [startCodes]`, the start not a cut by `decide`), so every segment of `thread_start`, `lazy_init`, the hooks
    and the shim's loop has its places. The loop head keeps `FAccR`/`fwalkAcc` (no places): `HeadPath` is open. Still
    without places: `ShSegs`' `shHead_run` (`walk_thenAcc` directly), `OnceSegs` (`OAcc`, `CAcc`).
  - **LibFix merged** (e30607aca2): `StartLibs … off B K … extends LibContracts`; the read lemmas take `off`;
    `tls_atom` takes `hE` (the `errno` word `tb + off` in `W`), `start_atom`'s `startW (tb + off)`, `free_atom`'s
    `hne : ¬ AllocPc A (label! A.free)`. **Open consequence:** the `errno` word `(L.tls i).1 + L.errnoOff` is written by
    the TLS call and `StartCalls`' `pthread_setspecific`/`__cxa_thread_atexit_impl`; it is in `ThreadsOwn` but not in
    `StartWr`/`StartKept` (unless inside `L.tls i`) nor in `StartNoRead`'s `W`. Add it to those (statement:
    `StartWr` is in `StartSafe`, Main's word) before the calls are lifted.
  - **`StartEnd.ready` gives the loop's way-back registers** (c793c71dd3, `PoolOff4`'s request for `WRegs`): `rbx`
    (`syscall`), `rbp` (`__errno_location`), `df`, `w16` (`CURRENT`'s address at `sp - 376 + 16`), `w56` (`3 * num`
    at `sp - 376 + 56`); the row checks them (`readyB`). The row's `ErrnoCalls` key is renamed `LibModel`; `run.py
    complete` still reports the old key (its key reader was not rebuilt here).
  - **Left, in order:** the places of the walks (above); the composition `start_safe` from `spos_upto`, `call_upto`
    (each `StartCalls` call and `free`), `count_keep` and the single steps, as `drain_safe_rd`; `Start.once_mem`,
    `Start.once_buf` from it (promised to `ThreadPool13`/`ThreadPool14`, who hold them as a premise, `hwk` of
    `site0_rely`).
- **Worker `ThreadStart13`** (each changed module built alone, all `Start/*` together after each part):
  - **The `errno` word** (5d7c4d34de, Main's decision): `StartWr` and `StartNoRead` also cover
    `(L.tls i).1 + L.errnoOff` (4 bytes), so `StartRd` does too. The row's keys are unchanged (`StartWr` is inside
    `StartHyp.wr` and `forall#2`).
  - **The places of the remaining walks** (27c34c3c40; the head's single accesses in the commit after e844fe2621):
    - `Start/WalkPc.lean`'s `NotCut` takes a predicate `C` (`walk_okPc hp hC`, `hC : ∀ j, j ∉ cuts → C j`), so a walk
      that starts at a cut carries places too (`C := fun _ ↦ True`; `walk_thenPc` uses `C := (· ∉ cuts)`).
    - `Start/Frame.lean`: `walkOk` (any environment, any place predicate `Ok` from `C`'s directives), `fwalkOk`,
      `codePc_of`; `fwalk` is `fwalkOk` with `CodePc`.
    - The loop head: `Walks.lean`'s `hOff` (the loop's directives off `HeadPath`: 51 to 239, 283 to 285; the code has
      286, `loop_len`) is in `hCuts` and `cCuts`, and in the single accesses' cuts (`tls12`, `tls13`, `tls24`,
      `once31`, `got48`, `got49` cut at `(j + 1) :: hOff`; `inc27`, `dec39` unchanged, `Count.lean` uses them). No walk's
      leaves changed. `HeadPc`, `headPath_of`, `headPc_cons` in `Walks.lean`; `Segs.lean`'s `HAcc` carries `HeadPc`
      (`hwalkOn`, `hwalk`); `HeadAccess.lean`'s accesses carry it (`Access.lean`'s `acc_oneOk`, `w_oneOk`,
      `eventually_keepOk`).
    - `ShSegs`' `shHead_run`, `OnceSegs`' `OAcc` (`owalk`) and `CAcc` (`cWalk_run`) carry `CodePc`.
    - Still without places: `Count.lean`'s `lock` steps (27, 39, ts 9, 60: their `pc` is the step's start, add it
      where `rmw_mem` is used), `thread_start`'s and the hooks' single accesses (`Access.lean`'s `w_one`/`acc_one`/
      `reg_read` users: switch to `acc_oneOk` with the function's `CodePc`; the cut at `i + 1` does not hold `i`).
  - **Run-level pieces** (`Start/Run.lean`, 610cff8419, e844fe2621): `eventually_stepP_ok` (a walk whose steps carry
    `Ok₀` as `StepP` steps; a library place has no directive, so no step stands there), `frame_upto` (a frame walk in
    the thread's stack from an `SPos` reading within `StartRd`, by `spos_upto`), `kept_span` (bytes `R` keeps and the
    thread's steps keep stay on the view over a span), `spos_keep` (`spos_upto` whose steps keep `F₂ ⊇ F`: at the end
    the bytes of `K ∩ F₂` are as at the start), `frame_keep` (a frame walk carries `StartKept` outside its frame).
  - The row `C12_09Start` on the shared records (after `realrun` was rebuilt here): `run.py complete` ok, 77 keys
    (`LibModel` found); `check`: no `FAILS`; `+ ready` (with `rbx`, `rbp`, `df`, `w16`, `w56`) holds on `keccak`
    (worker 1) and `recursion` (workers 1 and 6); the row is `partly 1/3` (`plain` has one thread, `keccak`'s seventh
    worker not reached).
  - **Left, in order** (the composition `start_safe`, then `once_mem`/`once_buf`):
    1. the single accesses of `thread_start` and the hooks with places (as above), and `StepP` forms of
       `word_stepAt`/`ro_stepAt`/`view_stepAt` (the places from the access walks);
    2. per function, a run-level lemma from its entry `SPos` to its return/next call, chaining `frame_keep` (frame
       segments), the access steps (`spos_keep` with `F₂` the kept bytes they do not write), `got_lib`/`plt_tls` with
       `call_upto` for `StartCalls`/`free`, `rmw_mem` + `count_keep` for the count; the call sites' `SiteOk` from
       `StartStack`/`StartStackIn` and the frame's alignment;
    3. the loop head to `StartEnd.ready` (`OnceLock::initialize` 247 → `Once::call` → its closure), carrying the TLS
       words (`blockOf`), the record's words, `c + 2` and `DTORS ≠ 0`;
    4. `start_safe` (C1: its contracts from `StartSafe`'s `LibModel` at `L.errnoOff`; `StartLibs`' other fields,
       `DtorsLive`, `StartNoRead`, `hlib` as its premises), `#print axioms`; `once_mem`, `once_buf` from the moves of 3.
- **Worker `ThreadStart14`** (each changed module built, all `Start/*` together before each commit):
  - **Part 1, places** (f6109615d8): `Access.lean`'s `reg_read` and the one-step walks carry places (`acc_oneOk`,
    `w_oneOk`; `acc_one`, `w_one` dropped; `AccPc`, `codeOk`); thread_start's and the hooks' single accesses stand at
    `CodePc`. `Count.lean`: `rmw_stepA` (any `lock` read-modify-write of one word as a `StepA`), `one_inc27`.
    `Run.lean`: `ro_stepP`, `word_stepP` (the access lifts as start steps with places), `rmw_upto` (the count's
    `lock` step in the run: `step_upto` + `rmw_mem` + `count_keep`; gives `d` with `x + o m'` and the word after).
    The single steps of the count and `DTORS` are `StepP` by `stepP_of` at their pc.
  - **`StartSafe` from any place of the start** (f58ad823ef, plan owner's ruling): `StartCommon`, `StartAt` (one
    constructor per stage, the index growing), `StartMid := ∃ j, StartAt … j st d`; `StartSafe` takes `StartMid` on
    `view t0.st V` and `o n ≤ x0`. The kept bytes' facts are on the state's own memory `st.data.dmem` (the count on
    the view). `Safe.lean`: `EndBy`, `Advance` (stage `j` leads to a later stage, an end, or runs at `M`),
    `stages_safe`, `startSafeAt_of`: `start_safe` is left with each stage's `Advance`. Told `ThreadPool16` the shape.
  - **`StartStackApart`, DF at the entry** (802786d82c and the commit after it, Main's rulings; setup obligations,
    row-checked): `StartOff` (the start's bytes off the stack: TLS block, `errno` word, box, closure data, workers'
    array, record words, `ArcInner` 40 bytes, name, image, `DTORS`) lies outside `[sp - startDepth rt, sp + 8)`;
    `StartAt.entry.df`. `spos_keep`/`frame_keep` also give `Quiet` of the walk (every byte outside the frame).
  - **Stage 0 advances** (`Stage0.lean`): `adv_entry` (entry → `StartAt.at8`, thread_start directive 8, by
    `head_run` (now also RDI and DF), `frame_keep`, `count_keep`; transports `common_tr`, `box_tr`, `fresh_tr`,
    `record_tr` carry the kept facts off the frame). Premises it adds to `start_safe`'s list: `Placed
    ThreadStart.code k`, `hown` (the library owns no byte of the count: from `AllocCalls` and the `ArcInner` a live
    block).
  - **Open, in order** (Main's items since): (1) the rest of the stages, each one `Advance` like `adv_entry`: box8
    (`ro_stepP`, R15 `tp`), cnt9 (`rmw_upto` with `cnt_stepA`, count `2 + c`), `inc_run`, the TLS call at 14
    (`tls_at`/`plt_tls`, waits for the `__tls_get_addr@PLT` stub's ingestion: TlsCalls then at `__tls_get_addr`),
    … to `call68`, the shim, the hooks, the loop head, `initialize`, `Once::call`, its closure, `StartEnd.ready`;
    add a constructor to `StartAt` per stage and bump `startStages`; (2) Start's part of the `hlib` change
    (ThreadPool17's convention: `hlibP : ∀ c k j, Placed c k → j < c.length → ¬ lib (Host.addrOf (k + j))`,
    `Lift.eventually_stepAt/stepA` over `step1Acc ∧ ¬ lib s.pc`): adapt `Start/Lift.lean`, `Start/Run.lean`
    (`not_lib_pc`, `eventually_stepP_start/ok`), `Count.lean` (`not_lib_at`) after ThreadPool17's Lift commit;
    (3) the fatal end of `__cxa_thread_atexit_impl` (Main's item): `FatalStop lib st := st.pc = label! "abort" ∧
    lib (retOf st.data)` (lane B's ExtraPage writes the one definition; `lib` to be fixed by definition, e.g.
    `rt.Holds`), `FatalEnd` (draft sent to ExtraPage), `StartCallIn`'s atexit clause `LibCallAt … ∧ FatalEnd`,
    `lib`/`N` parameters of `StartCalls`/`LibContracts`/`LibModel`, the witness (N := True, a glibc return address),
    `StartEnd.fatal`; one statement diff with ExtraPage's text to Main before landing; tell ThreadPool17 the commit
    (Pool/Off treats `.fatal` as a stop); (4) `start_safe` (C1), `#print axioms`, then `Start.once_mem`,
    `Start.once_buf` (for ThreadPool16's successor).
- **Worker `ThreadStart15`** (each changed module built, all `Start/*` and `Pool/*` before each commit; none landed:
  main is frozen until lane B's callrule-land, then merge main and port to the full calling rule,
  `drafts/live/CALLRULE-PORT.md`):
  - **Stage 1 advances** (83583d0e75, Main's rulings, internal premises, row-checked): `StartBox.noWrap` (the box's
    24 bytes), `StartCountApart` (the count's 8 bytes at `tp` none of `StartKept`; a premise of `StartSafe`);
    `StartHandle` states the count's 8 bytes and the words at `tp + 16` mapped, not the whole 40 (a weaker premise: the
    weak count is neither kept nor read). `StartAt.at14` (stage 2, the call of `__tls_get_addr` at 14: RBX the box,
    R15 the handle, the count `2 + c`). `Stage1.lean`'s `adv_at8`: `box8_run`, `rmw_upto` with `cnt_stepA`/`cnt_inc`
    (the `ud2` at 99 excluded by `x0 + 3 < 2 ^ 63` and `countOn_le`), `inc_run`. `Stage0`'s transports carry `KO`
    (kept and off the stack), the count's mapping apart.
  - **`StageKit.lean`** (473cde7644): `word_upto`, `ro_upto`, `fr_upto` (a piece of a stage as a run that carries
    the count), `tFrame`. `cur_run`/`id_run` also give RAX and DF.
  - **The `hlib` change, Start's part** (b0bd491de7, on ThreadPool17's 4bf9e4b3b7): `LibOffProg lib` in place of
    "no directive at a library place"; the Start lifts take `step1AccP` runs (`got_call`/`plt_call` by
    `walk_thenP`); `eventually_stepP_ok`, `ro_stepP`, `word_stepP`, `frame_upto`, `frame_keep` take `hprog`
    (`CodePc.prog`); Lift's `_nocode` pair deleted.
  - **The fatal end** (7a73b345e0, f5b97c0649; statement diff `drafts/live/ATEXIT-END-threads.diff`, read by Main,
    with the plan owner and the reviewer; do not land before their word): Design's `FatalStop lib` (lane B's text,
    `lib` a parameter until the one rebuild makes it `Host.lib`), `FatalEnd`, `StartCallIn`'s atexit clause
    `LibCallAt … (EAX 0) ∧ FatalEnd` (no `N`: the thread model allows the end at every such call; the sequential
    `DtorNoMemory` names the refused `calloc`), `StartCalls`/`LibContracts`/`LibModel` take `lib`, `StartEnd lib`
    with `.fatal`, `DrainEnds`' abort set `ProcAbort lib` (`AbortStop` has no C `abort`). Witness: `fatal_mono`,
    `fatal_frame`, `fatal_agree`, `libModel_exists` for every `lib`. Pool/Off: `.fatal` is a stop (`abort` ∈
    `stopEntries`). Row: `run.py complete --rows C12_09Start` ok, 32 keys.
  - **The end theorem's obligations on its parameters** (beside `L`, tied by `ThreadsAt`, and `lib`, the library's
    places): open: `lib` must not hold a place of the program (std's `abort_internal`, asm 402869, whose return
    address would make Rust's abort a `FatalStop lib`, so a `ProcAbort`); it comes from `Host.lib` (lane B's one
    rebuild). `scripts/abort-scan.sh` checks that 402869 is the pin's only reference to `abort` (plan owner's
    ruling (b) on the reviewer's A1: no clause for `.Ltmp24692`, whose label is not ingested).
  - **Left, in order**: (1) stage 2 (`at14`): the TLS call at 14. `TlsCalls` is keyed at `"__tls_get_addr@PLT"`,
    the program's stub; Main's ruling: the stub (`jmp *GOT`) is a program instruction, the call keyed at glibc's
    `__tls_get_addr`, after lane B's ingestion (`plt-host`'s `PltJmp`); then 15 (`tls15_run`), `cur_run`, 18, `id_run`
    (85 with `StartWordsApart`, approved by Main: the stored thread-local, record and `DTORS` words apart from
    `box`/`dp`/workers/`tp + 16`/name/`StartImage` across blocks, internal and row-checked; apartness within one
    block PROVED from the offsets), 24 …, each stage an `Advance` with a `StartAt` constructor, `startStages` bumped;
    (2) `start_safe` (C1), `#print axioms`, `Start.once_mem`, `Start.once_buf`.
- **Worker `ThreadStart16`** (all `Start/*`, `Pool/*`, the row and `realrun` built before each commit; `all` not run):
  - **A1/P3 of the fatal end** (3de3fb28b4, plan owner's ruling (b)): `FatalStop`'s and `ProcAbort`'s docstrings say
    that `lib` must not hold a place of the program (std's `abort_internal`, asm 402869) and that it comes from
    `Host.lib`; `ProcAbort` reads the return slot off the stored state (the library's own call wrote it).
    `scripts/abort-scan.sh` (mutation-tested): 402869 is the pin's only reference to `abort`. `.Ltmp` labels are
    not ingested (`RustcIngest/Core.lean` drops them), so no clause names `.Ltmp24692`.
  - **Stage 3** (4c0d58ccd1): `StartAt.at15` (back from the TLS call, RAX the block) and `at85` (the id's store, `ID`
    still `0`); `at14` states RDI (`CURRENT`'s `tls_index`, from `inc_run`); `startStages` 5. `Stage3.lean`:
    `adv_at15` (15 → 85: `CURRENT` and `ID` of a new thread are `0`).
  - **`StartWordsApart`** (4c0d58ccd1, Main's conditions): `cells` (`startTlsCells`: SPAWN_HOOKS 16, WORKER_ID, IN_TASK,
    the image's cells; `WordsApart.lean`'s `cells_of_setup` discharges it from `ImageLink.cellsApart` with
    `setupImage.Sub I`), `std` (CURRENT and ID, in no image's cells: restricted pairwise), `blocks` (Pairwise over
    `startBlocks`: TLS words, record handle+Once, DTORS, errno word, ArcInner `tp` 40), `reads` (each stored region
    off box, dp, workers, name, `StartImage`). Within-block pairs proved: `rec_once_apart`, `count_words_apart`. The
    errno word's offset and the `@DTPOFF` offsets are the layout's (not constants): apart by the premise. Row: the
    four clauses hold on keccak (worker 1) and recursion (workers 1, 7); the errno word not checked (`L` free).
  - **Stage 2 given the TLS call** (28064d5995): `Stage2.lean`'s `adv_at14` takes `TlsCallRun` (the call as
    `TlsCalls` at glibc's `__tls_get_addr` will give it: a `StepP` run from the site to 15, writes the call's stack
    and the errno word, RAX the block plus the `tls_index`'s offset, kept bytes off the call's stack and the errno word
    unchanged). `factsOff_errno`; Stage0's transports generalized (`FactsOff`, `common_trX`, …). To discharge
    `TlsCallRun` after `PltJmp` lands: `PltJmp` has no access footprint (the stub's jmp must be a `StepA` reading the
    GOT slot within `StartRd`), the stub's place must be a `StartPlace`, and `__tls_get_addr`'s GOT slot must be in
    `StartImage` (not in `threadSyms` now).
  - **Merge** of fork main 6c1dcf93c8 (2c01b415da): LibContracts keeps `lib`, mem at `rt.loose`; Pool/Off's
    `startEnd_ends` has the fatal end. No calling-rule port was needed in `Start/*`.
  - **Stage 4 and `r.Fair`** (the commit after b5972fab73): `StartAt.at86` (`HooksTls`: SPAWN_HOOKS' two words),
    `startStages` 6; `Stage4.lean`'s `adv_at85` (the id's store), `factsOff_tls` (a TLS word off every other block's
    region), `id_apart`. `FactsOff` no longer has the TLS words (`common_trX`'s `htm`, `fresh_trX`'s `hXt`).
    `StartSafe` drops `r.Fair` (Main's ruling: no stage uses it), the row's `Fair.*` keys with it.
  - **Do not touch `StartHyp`**: ThreadPool20 changes `StartHyp.wr` (only over an `X` holding all or none of
    `DTORS`' 8 bytes) in a-threads3 after a-thstart lands; merge it. No Start callsite splits the word.
  - **Left, in order**: `DTORS`' load at 86 (`dtors_stepA`: a run-level
    `dtors_upto` like `rmw_upto`, the word read on the view; at29 must carry the key read, nonzero, held by `DTORS` at
    some moment, for `DtorsLive`), `key2_run`; then 29 (`pthread_setspecific`, `got_lib` + `start_cut` +
    `call_upto`), 30 `spec_run` (97 refused), 35 `cur35_run` (needs `std`), …, 90 `lazy_init`; then the shim, hooks,
    loop head, `initialize`, `Once::call`, `StartEnd.ready`; `start_safe`, `once_mem`, `once_buf`.
- **Worker `ThreadStart17`** (all `Start/*`, `Pool/*`, the row and `realrun` built before each commit; `all` not run):
  - **`StartCommon.dtors`, `StartCommon.gotNoWrap`** (Main's rulings: internal premises that the row checks at the
    entry, as `DTORS` and `gotNoWrap` in `startEntryB`). The first says `DTORS` is mapped. It is not kept, so every
    stage carries it: `common_tr` and `common_trX` take `hD`, `cnt_stepAt` gives the view the step found (its
    `SameOutside`), and `TlsCallRun`'s mapping clause covers `DTORS`. The second says the GOT slots of `threadSyms`
    do not wrap. It depends on addresses only, and at the setup it comes from the slots' alignment.
  - **Stage 5, `DTORS`' load** (7485cfc638, `Stage5.lean`): `dtors_mem` (the load in the run, by `can_step` with
    `R := Eq`: RDI is the word the view holds after it, and the view is unchanged), `dtors_upto` (the load as a run
    piece that carries the count, like `rmw_upto`), `adv_at86`. `StartAt.at87` (stage 6): `key`, a `WordAt` of the
    key on the view at that moment. Main's caution: use it only through `StartHyp.dtors` or `DtorsLive` (a `DTORS`
    that was `0` may be set by another thread afterwards).
  - **Stage 6, the key to `pthread_setspecific`** (569ea4f5ce, `Stage6.lean`, `adv_at87`): `key2_run` goes to 90
    (`StartAt.at90`, stage 7) or to 29. At 29: the call instruction (`got_callOk`: `got_call` with the places, by
    `walkOk`; `got_call` is now its instance), then the library's step (`lib_at` with `start_cut`,
    `startIn_setspecific` and `start_atom`) taken by `call_upto`, back to 30 (`StartAt.at30`, stage 8). The facts at
    30 are on the view the call returned to (`SPos.toView`). The key is live from the load on (`DtorsLive`, a premise
    for every `M'`: the call is taken with the library states `Lg' g := Lg g ∧ K g key`, `StartHyp.mono_lg`).
    `call_upto` takes `hgm` (the run's library states in `Lg` from `m` on) and gives its `Quiet` and a mapping clause
    (a byte of `F₂` that `R` keeps mapped and no library state owns stays mapped: `DTORS` by
    `StartHyp.not_own_mapped`). `lib_at`'s `hF` is now against the call's stack only (`callStk`), not the whole
    thread stack. Otherwise `F₂` could not hold the count or `DTORS`, because `L.stack i` is not known to be apart
    from them. `key2_run` and `spec_run` now give DF.
  - Premises added on the way to `start_safe`: `hstko` (the thread's stack, none of the library's, from
    `stk_not_own`), `hEo` (the `errno` word, none of the library's, from `OwnApart (ThreadsOwn L)`), and `hlive`
    (`DtorsLive` for every `M'`).
  - **Merge** of fork main 107db3c96c (StartHyp.wr DTORS-whole, EndStop): `eventually_stepP_ok` takes `DtorsWhole`
    (the call instruction's frame is apart from `DTORS`: `DtorsWhole.apart`). Row: `run.py complete` is ok, 34 keys.
  - **Left, in order**: (1) `adv_at30`: `spec_run` to 97 (`StartEnd.refused`: `Spawn.StartRefused` at
    `key::unix::fail`, check its form) or to 35, with a stage `at35`; (2) `cur35_run` (the `CURRENT` store, which needs
    `StartWordsApart.std`), 36 and the name and `memcpy`/`pthread_self`/`setname` calls (the same pattern as stage 6:
    `got_callOk` + `lib_at` + `call_upto` + `SPos.toView`; `memcpy` is `MemCalls`), the count's `lock decq` at 60
    (`rmw_upto`, `cnt_dec`), `free` at 66 (`free_cut`, `free_atom`), the call at 68; (3) the 90 path: `lazy_init`
    (its key from `pthread_key_create`'s post or from `DTORS` after a lost `lock cmpxchg`), `lazy_run`, the call at 93,
    `spec2_run`; (4) `StartEnd.ready` needs `DTORS ≠ 0` on the view. Carry it from stage 8 on as a view fact
    (`StartHyp.dtors` across the others, `Quiet` across the thread's own steps), as the count is carried; not done yet;
    (5) the shim, the hooks, the loop head, `initialize`, `Once::call`, `start_safe`, `#print axioms`, `once_mem`,
    `once_buf`.
- **Worker `ThreadStart18`** (all `Start/*`, `Pool/*`, the row and `realrun` built before each commit; `all` not run):
  - **Stage 8, `pthread_setspecific`'s result** (60cf44f9d0, `Stage7.lean`, `adv_at30`). When the call failed,
    `spec_run` goes to 97, the direct `callq key::unix::fail`. That call is a step (`plt_callOk`, walk `tsFail97`) to
    `key::unix::fail`'s label, where the start has ended: `endBy_of` with `StartEnd.refused`. On success `spec_run`
    goes to `StartAt.at35` (stage 9, `CURRENT`'s store, R15 `tp + 16`, RAX `CURRENT`'s address). `startStages` is 10.
    `plt_call` is now `plt_callOk` at the program's places.
  - **`DTORS ≠ 0` from stage 8 on** (Main's item 4): `at30` and `at35` have `dtors` on the view. `dtors_keep` (`Run.lean`)
    carries it, like `count_keep`, across the others (`StartHyp.dtors`) and across the thread's own steps. `fr_upto`,
    `word_upto` and `ro_upto` now also return "set before, set after". `adv_at87` proves it from the key read.
  - `StartCommon.gotNoWrap` is a setup obligation: `PoolSlots` gives it for `workerLibcSyms` and `OnceErrnoSlot` for
    `__errno_location`. No alignment fact gives it, so the old docstring was wrong and is fixed.
  - **The freed box** (the plan owner's point; the form agreed with `ThreadPool22` and approved by Main, internal
    premises discharged at the pool's setup). The start frees only the box, at 66. `dp` is freed at 72, after the
    call at 68 returns, which the pool's loop never does. `np` is never freed. So:
    - `StartKept` drops the box. `StartKeptB` is the old set, the bytes kept while the box is live. `StartRd` and
      `StartCountApart` are over `StartKeptB`, and every stage lemma takes `StartHyp … StartKeptB`.
    - `BoxLive sp st` reads only `pc` and RSP: `thread_start`'s entry, its directives ≤ 66 or 85–97, `lazy_init`'s
      directives, or a place off `CodePc` with RSP in `[sp - 160, sp)` (the library entries before the free, at
      `sp - 80` or `sp - 128`; those after it are at `sp - 368` or lower).
    - New `StartSafe` premises `BoxOn` (shaped like `CountOn`: the others keep the box while thread `i` is `BoxLive`)
      and `BoxNotLib` (no library state owns a byte of it then). The row lists both as not checked (36 keys).
      `Pool/Off.lean`'s `startOff_of_safe` takes them.
    - `Hyps.lean`: `boxRel box R` (R and the box kept), `StartHyp.box`, which gives `StartHyp` of `boxRel` over
      `StartKeptB` for the library states that own no byte of the box, and `StartKeptB.cases`.
  - **`Atom.lean`, Main's rulings (1) and (2)**. `step_upto2` is the step with two relies: it waits and reads atomically
    within `R` from `Lg`, and the step itself is within `R' ⊇ R` from `Lg'`. It asks for the rely and the library's
    states only while the thread has not stepped since `m`: `hk` at those moments, `hg` there, and `hg'` there and
    right after the first step. `atom_step` takes the step's own `R'`/`Lg'`. `step_upto_le`/`run_upto_le` take `hg`
    bounded by the window. `step_upto`/`run_upto` keep their old unbounded forms as corollaries, so their callers are
    unchanged.
  - **Open, the switch from `boxRel` back to `R`** (Main: instantiate the stage lemmas at `boxRel box R` over the span
    where the box is live, then switch at the first moment it is not). Truncating at `M₁`, the first moment that is not
    `BoxLive`, does not work as it stands. The stage lemmas ask for `Lg₁`, and hence `KeepOn (boxRel …)`, at every
    `k ≤ M₁`, `M₁` included, and at `M₁` the box may already be the library's. The way out is `step_upto2`'s guarded
    premises. While the thread stands at a `BoxLive` state, `BoxOn` gives `boxRel` and `BoxNotLib` gives `Lg₁`. Just
    after a step from a `BoxLive` state other than `free`'s entry, the box is still unowned. `BoxNotLib` now says so
    (Main approved it; its docstring names `thread_start`'s call at 66 as the only `free` of the box). Next, `Start`'s run
    lemmas (`run_upto_pc`, `spos_*`, `call_upto`, `rmw_upto`, `dtors_upto`, `StageKit`, the stages) take these guarded
    premises per step instead of `KeepOn`/`hg` over the whole window. Main asks for one wrapper, not copies.
    - The plan: give each `Start` run lemma's `KeepOn`/`hg` a moment guard `Inv`, "thread `i` stands at a state of
      `Inv` at `k`" (`Inv := BoxLive sp`). The old forms are the instances with `Inv := True`. Then instantiate the
      stages at `boxRel box R` and `Lg ∧ box unowned`, the guarded premises coming from `BoxOn`/`BoxNotLib`.
    - The cost: each stage's steps must then stand at `BoxLive` states. For a frame walk that needs the directive
      bound (≤ 66 or 85–97), and `FAcc` carries only `CodePc`. So the walks' `Ok` must carry the directive range
      (`walkOk` already takes any `Ok` from a predicate `C` on the directives).
    The two points below are the analysis that led here:
    1. Every run lemma takes `hg : ∀ k, Lg (r.s k).lib` unbounded (`Atom.step_upto` uses it at the step's post moment
       `m' + 1`). `Lg ∧ box unowned` does not hold after the free, so the stage lemmas cannot take it as they are. Fix:
       bound it, `∀ k, n₀ ≤ k → k ≤ M → …`, in `Atom.step_upto`/`run_upto` (not this branch's file) and in `Start`'s
       `run_upto_pc`, `spos_*`, `call_upto`, `rmw_upto`, `dtors_upto` and the stages. Then truncate each pre-free
       stage at `M₁`, the first moment `i` is not `BoxLive`. Only the free step at 66 leaves `BoxLive`: the call of
       `key::unix::fail` stays live, since its RSP is `sp - 80`.
    2. The free step itself reads the box, so its `AtomAt` needs the box kept (the `boxRel` side). Its post state's
       library may own the box, so its `StepAt` needs `R`, because `StartHyp.lib` fails for `boxRel` there. `StepA`
       takes one `R` for both. So the free needs a step lemma with `StepAt R` and `AtomAt (boxRel box R)`, the others
       keeping `boxRel` during the wait (`BoxOn`, as `i` is live there). That is a `Lift`/`Atom` change (Main to rule).
  - **Stage 9, as planned** (not started in Lean; the stage numbers must grow along the path): `adv_at35` stores
    `CURRENT` (`cur35_run` by `word_upto`, `factsOff_tls hwa` at `CURRENT`, `StartWordsApart.std` for the other
    thread-local words), reads the box at 36 (`box36_run`, `ro_upto`; R15 becomes `tp`), the name at 37 (`name37_run`;
    RSI `np`, from `StartHandle.name` at `tp + 24`) and `name_run` goes to `at40` (stage 10: RSI `np ≠ 0`) or to `at58`
    (stage 14). Then `at49` (11, `memcpy`), `at53` (12, `pthread_self`) and `at56` (13, `pthread_setname_np`). Every stage
    from 40 on carries `current : WordAt st.data.dmem (blockOf tb CURRENT) 8 (tp + 16).toNat` for `StartEnd.ready`.
  - **Left, in order:** the switch above; stage 9 on: `cur35_run` (`word_upto`, with
    `StartWordsApart.std`), `box36`, `nameRo37`, `name_run`, `lenRo40`, `copy_run`, `memcpy` at 49 (`MemCalls`),
    `pthread_self` at 53 and `pthread_setname_np` at 56 (like stage 6), `box58`/`box59`, the `lock decq` at 60
    (`rmw_upto`, `cnt_dec`; `rmw_upto` still has to return the `DTORS` carry), `free` at 66, the call at 68; the 90
    path (`lazy_init`, its walk to be added as `tsLazy90`, a direct call); then the shim, the hooks, the loop head,
    `initialize`, `Once::call`, `start_safe`, `#print axioms`, `once_mem`, `once_buf`. `StartEnd.ready` also needs the
    `CURRENT` word on the view, carried from 35 on (a new field for the stages after 35).
- **Worker `ThreadStart19`** (all `Start/*`, `Pool/*`, `Drain/*`, `Site/*`, `Atom`, `Between*`, the row and `realrun`
  built before each commit; `run.py complete --rows C12_09Start` ok, 36 keys; `all` not run):
  - **The guard** (`Start/Run.lean`): the rely and the library's states are asked for only while thread `i` stands at
    a state of `Inv` (`StandsAt`), and just after a step from one: `Guard r i F R Lg Inv n₀ a b` (`keep`, `now`,
    `next`; `onView`: `Inv` reads no memory). `Guard.of_all` is `KeepOn` with `Lg` everywhere (`Inv` true),
    `Guard.and` adds a library fact (the live key, stage 6), `Guard.mono`, `Guard.restart`. `StepP` carries the state's
    `Inv` (`StepP … Ok Inv`); `step_upto_g` is `Lift.step_upto2` with one rely under the guard, and `run_upto_pc`,
    `spos_upto`, `call_upto`, `spos_keep`, `frame_keep`, `kept_span`, `dtors_keep`, `rmw_upto`, `Stage5.dtors_upto`
    and `StageKit` take the guard in place of `KeepOn`/`hg`. `spos_keep`, `frame_keep`, `call_upto`, `rmw_upto`
    return `StandsAt` over their span (for `dtors_keep`). `frame_upto` and `eventually_stepP_start` had no caller and
    are gone. `InvOk lib sp Inv`: what the stages before the free ask of `Inv` (`thread_start`'s directives before the
    free, `TsBox`; a library entry other than `free`'s at RSP in `[sp - 160, sp)`); the stages take `hG`, `hI`.
  - **The walks carry the directive range**: `ThreadStart.tOff` (67–82, 98–135) and `tCutsB = tCuts ++ tOff`. The
    walks and single accesses before the free cut there too (`TAccB`, `AccB`, `TsBox`, `tsOk`, `tsOkB`, `tsBox_of`);
    the call-site walks of `thread_start` as well (`got_callOk`/`plt_callOk`/`got_call`/`plt_call`,
    `SiteCalls`' and `SiteLib`'s `got_then`/`plt_then`/`got_lib`/`plt_tls` take any cuts). Only the unreachable stops
    changed leaves: `inc_run`'s `ud2` now ends at its label 98, `cur_run`'s and `id_run`'s abort at its label 100.
  - **`BoxLive` 83–97** (was 85–97; Main's ruling, internal): the id's store goes 20 → label 83 → 84 (`leaq
    ID@DTPOFF(%rax), %rax`) → 85, so 84 is on the path before the free.
  - **`Atom.lean`**: `step_upto2`'s library premises start at `m`, not `n₀` (only the wait's moments are used).
  - **The switch** (`Start/Switch.lean`): `BoxInv sp` (`BoxLive` and not at `free`'s entry), `boxInv_ok`
    (`InvOk`), `LgBox`, `box_guard` (the stages' `Guard` for `boxRel box R`, `LgBox`, `BoxInv` from `KeepOn`, `hg`,
    `BoxOn`, `BoxNotLib`), and `free_upto`: `free`'s step by `Lift.step_upto2`, waiting within `boxRel` at `free`'s
    entry (`BoxLive`), the step within `R` from `Lg`, to a position within `R`, the kept bytes carried as `call_upto`.
  - **`Advance` per stage rely** (`Start/Safe.lean`): `Advance … Rs …` with `Rs : Nat → DataMem → DataMem → Prop`; the
    stage lemmas are stated for `fun _ ↦ R` and placed by `Advance.rel` (`SPos.mono`); `startSafeAt_of` takes
    `hR : ∀ j d, Rs j d d`. The composition: `Rs j = boxRel box R` up to the free's stage, `R` after it; the stages
    before the free at `hy.box` (`StartHyp.box`), `box_guard` and `boxInv_ok`.
  - **Stages 9 and 10** (`Start/Stage8.lean`): `adv_at35` (`CURRENT`'s store by `word_upto`, `cur_apart`; the box's
    load at 36 and the name's at 37 by `ro_upto`; `name_run`) to `at40` (stage 10, RSI the name `np ≠ 0`) or `at58`
    (stage 14); `adv_at40` (`len40_run`, `copy_run`) to `at49` (stage 11: RDI the frame's buffer `sp - 56`, RSI `np`,
    RDX `nameCopy nl`, `copyLen_eq`) or `at53` (stage 12). Every stage from 40 on has `current` (`CURRENT` holds
    `tp + 16`, on the state's memory: kept). `name_run` and `copy_run` now also give DF and RSI. `startStages` is 15.
  - **Left, in order:**
    1. stage 11, `memcpy` at 49: `got_callOk` (`tsMem49`, `Ok := TsBox`, `ThreadStart.tsOk`) then the memory call
       (`Site.stepAt_mem` on `MemCallIn` at the `CallEnd` state, `Site.atomAt_mem`) under the guard: the call's
       state is a library entry at RSP `sp - 80`, so `hI.call` gives `Inv` (`memcpy`'s label ≠ `free`'s, from
       `StartApart`); `MemCalls` leaves the library's state, so it can stay inside `spos_keep`; the copy writes the
       frame's buffer only. To `self_run` (50 → 53), `at53`;
    2. stage 12, `pthread_self` at 53, and stage 13, `pthread_setname_np` at 56: as stage 6 (`got_callOk`, `lib_at` with
       `start_cut` and `startIn_self`/`startIn_setname`, `start_atom`, `call_upto` with `Guard.and` if a library fact is
       needed; `hI.call` with a `StartLibs` label inequality like `spec_ne_free`); `setn_run`, `named_run` to `at58`;
    3. stage 14, `at58`: `box58`/`box59` (`ro_upto`), the `lock decq` at 60 (`rmw_upto` with `cnt_dec`; its
       `StandsAt` output gives `dtors_keep` across it), `drop_run` (62 is `drop_slow`, not reached: the count stays
       ≥ 1), `tsFree66`'s call instruction to `free`'s entry: a new stage `atFree` at `free`'s entry (RSP `sp - 80`,
       `BoxLive` but not `BoxInv`);
    4. `atFree`: `free_upto` (`Start/Switch.lean`) with `free_cut`/`stepAt_free`, `free_atom` (within `boxRel`, the box's
       block in `B`), to 67 within `R`; after it the stages use `StartHyp … StartKept` (not `StartKeptB`: the box is
       the allocator's), `Guard.of_all`, and `Advance.rel` with `Rs j = R`. `StageKit`'s lemmas are stated for
       `StartKeptB`; the stages after the free need them for `StartKept` (generalize `K`);
    5. `clos_run` (67 → 68), `call68`, then the 90 path (`lazy_init`: `LSegs` walks need `Ok` of `lazy_init`'s
       directives, all in `BoxLive`; their library calls at RSP `sp - 128`), `lazy_run`, the call at 93,
       `spec2_run`; the shim, the hooks, the loop head, `initialize`, `Once::call`, `start_safe`, `once_mem`,
       `once_buf`.
- **Worker `ThreadStart20`** (all `Start/*`, `Pool/*`, `Drain/*`, `Site/*`, `Atom`, `Lift`, `Between*`, the row and
  `realrun` built before each commit; `run.py complete --rows C12_09Start` ok; `all` not run):
  - **Every GOT slot the start reads, once** (Main's ruling, 0aeb3d54ec): `Statement.startRtSyms` (`syscall`, `memcpy`,
    `free`, `__cxa_thread_atexit_impl`, `__tls_get_addr`) beside `threadSyms`; `StartImage` holds both lists' slots
    (the list by function in its docstring), `StartCommon.rtGot` their words (replaces `sys`), `gotNoWrap` over both.
    The row checks the words (`startRtSymsR`, they hold on keccak and recursion) and the slots' not wrapping.
  - **Stages 11 to 14** (0aeb3d54ec): `at49`/`at53` carry the name buffer's `NUL` (`nul`, for `pthread_setname_np`'s
    `Pre`), new `at56` (stage 13) and `atFree` (stage 15, at `free`'s entry, RDI/RBX the box, R14 `dp`, R12 the
    vtable, the count `1 + c`); `startStages` 16. `Stage9.lean`: `tgot_upto` (a call instruction through the GOT),
    `tcall_upto` (the call to the view after its return; named frame writes `Wn`, return `Qp`), `facts_call`,
    `facts_frame`. `Stage11.lean` `adv_at49` (memcpy by `LibContracts.mem` at `rt.loose`: `Site.stepAt_mem`,
    `Site.atomAt_mem`; no fixed-bytes premise, Main), `Stage10.lean` `adv_at53`, `adv_at56`, `Stage12.lean`
    `adv_at58` (box loads, `lock decq` with `cnt_dec`, the call of `free`). `rmw_upto` takes `StartHyp` and carries
    `DTORS`; `copy_run`, `self_run`, `setn_run`, `named_run`, `drop_run` give the frame bytes and DF.
  - **For the free** (Main's rulings, in the commit after 0aeb3d54ec): `StartBoxApart box dp p np nl` (a `StartSafe`
    premise: the box apart from `dp` 56, the workers' array, the name, `StartImage`; the stored words and the stack
    are already `StartWordsApart.reads`/`StartStackApart`), row-checked (`boxApartB`); `Hyps.BoxBlock` (internal
    premise of `start_safe`, `LiveHeld`'s shape: the box is `B`'s live block of 24 at `BoxLive` moments). `Lift`:
    `can_step_buf2` (the library's state after the step in its own set `Lg₂`, `R'` ⊇ the step's rely ignoring its
    bytes; `can_step_buf` is the instance); `Atom.step_upto3` (the step within `R₀` between the wait's `R` and the
    end's `R'`, `Lg'` asked only where the thread steps from; `step_upto2` is the instance).
  - **Left, in order:** (1) the free stage: `StartAt.at67` (stage 16: no `boxW`, R14 `dp`, R12 the vtable, count
    `1 + c`), `adv_atFree` stated for any `Rs` with `Rs 15 = boxRel box R`, `Rs 16 = R`: `step_upto3` with
    `R := boxRel`, `R₀ := boxRel` (the step from `Lg' := Lg ∧ B · box 24`, `stepAt_free`: `Pre` from `boxW` kept by
    `boxRel` and `BoxBlock`; `AllocCalls.1` fixes the size 24, `AllocCalls.2.1` the box unowned), `R' := R`,
    `Lg₂ := Lg`, `hRo₂ := StartHyp.lib`; `F₂ := F ∨ ¬ (scratchRet ∨ box)`; the facts after it on the view
    (`SPos.toView`), kept by `StartKept ∩ F₂` with `StartBoxApart`; `free_upto` (Switch) can then be restated on
    `step_upto3` or dropped; (2) `clos_run`, `call68`; the stages after the free need the `SiteLib`/`StageKit`
    lemmas for `StartKept` (generalize `K`, `hKs : stack ⊆ K`, `K ⊆ StartKeptB`); (3) the 90 path (`lazy_init`,
    `lazy_run`, the call at 93 by `tcall_upto` with `tsSpec93`, `spec2_run`) with the guard's `lazy_init` case;
    (4) the shim, the hooks, the loop head, `initialize`, `Once::call`, `start_safe`, `#print axioms`, `once_mem`,
    `once_buf`. After lane B's land42 (the PLT stub as one step reading its GOT slot), merge main and move the TLS
    call at 14 off `TlsCallRun` (the stub's place a `StartPlace`); on a modify/delete conflict of
    `RealRun/Rows.lean`, `git rm --cached` it.
- **Worker `ThreadStart21`** (all `Start/*`, `Pool/*`, `Drain/*`, `Site/*`, `Atom`, `Lift`, `Between*`, `Instance`,
  the row and `realrun` built before each commit; `run.py complete --rows C12_09Start` ok, 37 keys; `all` not run):
  - **`run.py check --rows C12_09Start`** on the records: no FAILS; `StartBoxApart` holds on keccak (worker 1) and
    recursion (workers 1 and 7).
  - **The free, stage 15** (b306023a5c, `Stage13.lean` `adv_atFree`, for any `Rs` with `Rs 15 = boxRel box R`,
    `Rs 16 = R`): `free_upto` (Switch) restated on `Atom.step_upto3` with `BoxBlock` (the step from `Lg ∧ B · box 24`,
    `stepAt_free`, its end within `R`); it returns `StandsAt … BoxLive` up to the step. `StartAt.at67` (stage 16,
    `startStages` 17) carries `StartClosure` (the closure's words of `StartBox`) in place of the box. `FactsOff` lost its
    `box` field (`box_trX` takes `hXb`: `errno_box`, `tls_box`); `factsOff_box` from `StartBoxApart`/`StartWordsApart`.
  - **Any kept set** (9ab0b8f432): `Start/Lift.lean`'s `KeptIn L i … Kp` (`KeptIn.b` = `StartKeptB`, `KeptIn.a` =
    `StartKept`); `frame_stepAt`, `frameRo_*`, `got/plt_then*`, SiteLib's lemmas, `frame_keep`, `word_upto`, `ro_upto`,
    `fr_upto` take `StartHyp … Kp` and a last argument `hKi` that defaults to `KeptIn.b`. The stages after the free pass
    `(hKi := KeptIn.a)` with `hy : StartHyp … StartKept …`.
  - **The TLS call at glibc's entry** (0722030a01, trusted: `drafts/live/TLS-ENTRY.diff`, reviewer's 28th read OK):
    `TlsCall`, `TlsCalls`, `tls_own`, `tls_two`, `LibApart`, `StartApart` name `"__tls_get_addr"`. `Start/TlsCall.lean`:
    `stub_stepA` (land42's `P03.plt_step` as a `StepA`) and `plt_tls` (call instruction + stub + `TlsCalls`, a run of
    `StepP`; it needs `hStub`/`hLib`: `Ok` and `Inv` at the stub and at the library's entry). NOTE: importing
    `ProverAsm.P03.Stub` makes `inRange_ofNat` ambiguous (`ProverAsm.Runtime.inRange_ofNat`, ClaimIn): a file importing
    `TlsCall` must write `LibcWitness.inRange_ofNat`.
  - **The stub a place of the start** (080fd978ca, local, Main's rulings): `Places.tlsStubCode` (= `P03.stubCode`,
    `tlsStub_eq`) in `startCodes`, so `StartPlace`'s shape is unchanged; `BoxLive`'s last case holds at the stub too;
    `StartCommon.roMapped` (the `tls_index`es' 16 bytes, the start vtable's 32, mapped, not wrapping; row-checked).
  - **Merges**: fork main 7f8a43135f (land42, pushed) and ea6180480e (9547b93e36, NOT pushed: main's `Pool/Table.lean`
    lacks `StartBoxApart` until the pool line's joint landing; Main says when, then merge main again, build, push).
    Do not merge a-threads3 (Main).
  - **Left, in order:**
    1. `adv_at14` off `TlsCallRun`: a `tplt_upto` like `tgot_upto` (the call instruction by `plt_callOk` with
       `tsTls14`, then `stub_stepA` at `Placed tlsStubCode ks`, by `spos_keep`) to a `CallEnd … (label "__tls_get_addr")`
       state, then `call_upto` with `tls_at`/`tls_atom` (as `tcall_upto`: best refactor `tcall_upto` into a part from
       the `CallEnd` state, shared by both). `InvOk` needs a `stub` field (the stub's state, RSP in `[sp - 160, sp)`, is
       `Inv`; `boxInv_ok`: `BoxLive`'s `.inr` case and `pc ≠ free` by `LibOffProg` at the placed stub). `hidx` from
       `common.roMapped` kept by `hy.keep` (StartImage); `Placed tlsStubCode ks` becomes a `start_safe` premise
       (discharged by the certificate, P03's `plt_recorded`). Then drop `TlsCallRun`.
    2. `clos_run` (67 → 68) with `KeptIn.a`, `call68_run` (`roMapped.2`, `ThreadImage`), the shim (`shHead_run` reads
       `StartClosure`'s 56 bytes, in `StartKept`).
    3. The 90 path (`lazy_init`, `lazy_run`, the call at 93 by `tcall_upto` with `tsSpec93`, `spec2_run`).
    4. The hooks (their TLS call at 13 by the same `tplt_upto`), the loop head (TLS at 11), `initialize`, `Once::call`,
       `start_safe`, `#print axioms`, `once_mem`, `once_buf`.
- **Worker `ThreadStart22`** (all `Start/*`, `Pool/*`, `Drain/*`, `Site/*`, `Atom`, `Lift`, `Between*`, `Instance`,
  `RealRun.IdleOf`, `Shim.C12.OnceWaitTarget`, the row and `RealRun.C12_09StartOf` built before the commit; `all` not
  run):
  - **Merged fork main 247bd4f156** (the joint landing; `fix-place-index` changed nothing) and pushed the local commits
    with it.
  - **The TLS call at 14 off `TlsCallRun`** (`Start/Stage14.lean`): `TlsCallRun` is gone. `adv_at14` is `tplt_upto`
    (the call instruction and the stub as one run on the frame: `TlsCall.plt_stub`, carried by `frun_upto`) to
    `__tls_get_addr`'s entry, then `lcall_upto` with `tls_at`/`tls_atom` (RAX from the `tls_index` kept off the frame).
    New premises of `adv_at14`: `hlib`, `hL : StartLibs`, `hFW`, `hI`, `hstko`, `hEo` (as stage 6), and
    `hstub : Placed tlsStubCode ks`, which `start_safe` takes as an internal premise (the certificate's
    `plt_recorded`). `plt_tls` is replaced by `plt_stub` (the library's step is taken alone: it writes `errno`).
  - `Stage9.lean`: `tgot_upto` = `got_callOk` by `frun_upto` (any run on the frame: count carried, `DTORS` set at the
    start gives set at the end, as an implication since stage 2 has no `DTORS` fact); `tcall_upto` = `tgot_upto` then
    `lcall_upto` (the library's step from the callee's entry; `Wn` in the stack or the `errno` word). The hooks' and the
    loop head's TLS calls (13, 11) can use `plt_stub` and `lcall_upto`'s shape.
  - `tls_at`'s `hF` is now "F off the call's stack" (was "off the thread's stack"), as `lib_at`'s.
  - `InvOk.stub`: the placed stub with RSP in `[sp - 160, sp)` is a state of `Inv` (`boxInv_ok`: `BoxLive`'s last case,
    not `free`'s by `stub_prog`). `Run.lean`: `stub_label`, `stub_prog`, `stub_place`.
  - **The row**: `boxApartB` now also checks that neither the box nor the regions wrap (`boxApartR`, `boxOthersR`);
    `RealRun/C12_09StartOf.lean` `boxApart_of` shows the check gives `StartBoxApart`, so the row's `StartBoxApart` is
    `holds` (both workers).
  - **Stage 16 → 17** (second commit, `Start/Stage15.lean` `adv_at67`): `clos_run` (now with DF) by `fr_upto`
    (`KeptIn.a`, guard `Inv := True`), then `call68_image` (now a run of `CodePc` steps whose post keeps the frame
    mapped) by `frun_upto` (now for any frame `b`/`len` and any kept set `Kp`), to `StartAt.atShim` (stage 17, the shim
    placed at `ks`, RSP `sp - 80`, RDI `dp`; `startStages` 18). `adv_at67` takes `Placed Closure0Closure1Shim.code ks`
    (internal premise of `start_safe`, as the stub's). `Stage9.lean`: `factsC_call`/`factsC_frame` (the facts but the
    box; `facts_call`/`facts_frame` add it).
  - **The closure's data mapped** (Main: internal premises): `StartBox` and `StartClosure` gain `dpMapped : Mapped d
    dp 56` and `dpNoWrap : NoWrap dp 56`; the row checks both at the entry (`StartBox.dpMapped`, `StartBox.dpNoWrap`).
    `shHead_run` now also gives DF.
  - **Left, in order:** (2) the shim: `adv_atShim` with `shHead_run` (fb = `sp - 248`, 16-aligned since
    `(sp - 80) % 16 = 8`; reads `dp`'s 56 bytes, `StartKept`, `dpMapped`/`dpNoWrap`), by `frun_upto` with the
    frame `(sp - 248, 176)`; `shHead_run` must first also give the copied words at `fb + 64` (the vector's capacity
    and length `0`, the hooks `0`, and at `fb + 96`/`fb + 104` the pool and `num`, which `shLoop_run` loads), as leaf
    facts of the walk; then a stage at the hooks' call (23); (3) the 90 path (`lazy_init`, `lazy_run`, the call at 93
    by `tcall_upto` with `tsSpec93`, `spec2_run`); (4) the hooks (TLS at 13: `plt_stub` and a `lcall_upto` for their
    frame), the loop head (TLS at 11), `initialize`, `Once::call`, `start_safe` (premises `Placed tlsStubCode ks`,
    `Placed Closure0Closure1Shim.code ks`), `#print axioms`, `once_mem`, `once_buf`.
- **Worker `ThreadStart23`** (the gate list built before each commit: all `Start/*`, `Pool/*`, `Drain/*`, `Site/*`,
  `Atom`, `Lift`, `Between*`, `Instance`, `RealRun.IdleOf`, `RealRun.C12_09StartOf`, `Shim.C12.OnceWaitTarget`, the row,
  `realrun`; `run.py complete --rows C12_09Start` ok, 37 keys; `check`: no FAILS; `all` not run):
  - **The shim to the hooks' call** (3b46556958): `shHead_run` states the copy (the seven words at `fb + 64 + 8 w` are
    the closure's at `dp + 8 w`); `Stage16.lean` `adv_atShim` (stage 17 → new `StartAt.atHooks`, stage 18, at the
    shim's 23: frame `sp - 248`, RDI the copy, `StartClosure` of the copy, `closure_copy`). `StageKit`: `stkFrame` (any
    frame below `sp`; `tFrame` its instance) and `carry_upto` (the count/`DTORS` carry that `word_upto`, `ro_upto`,
    `fr_upto` and `frun_upto` had copied).
  - **Main's rulings for the 90 path**: `KeysHeld` (`Hyps.lean`, internal premise of `start_safe` beside `DtorsLive`: a
    key thread i's own step made live stays live across the others' moves); std's `DTORS + 8` (LazyKey's destructor
    word, read at `lazy_init` 5 and 14) is in `StartImage` (kept), `StartCommon.dtorsFn` (mapped; row key `dtorsFn`,
    holds). ThreadPool29 told.
  - **Lemmas for the 90 path** (0312fe335b, 0eb6225404): `Run.call_upto_w` (a library call whose contract asks a fact of
    the library's state only where it starts, by `Lift.step_upto3`: `pthread_key_delete`'s live key; `call_upto` is
    its instance and takes `hRo`); `Stage9.got_upto`, `lcall_upto`, `siteOk_of` for any frame before the free
    (`tgot_upto` an instance; `lcall_upto` takes the frame `b nF oF` and the depth `e` below `sp`, `e ≤ 152`,
    `e % 16 = 8`); `Stage2.callStk_regE`; `Places.LzPc`, `InvOk.lazy`; `LSegs`' runs stand at `LzPc` (`LAcc`) and carry
    `LKeep` (R14, R15, DF, the saved RBX/RBP and the return address at `fb + 24..48`), the messages' addresses at 47
    and 55 (`noKeysMsg`, `zeroKeyMsg`), `lret_run` (42), `lend_run` (47, 55, 60 to `write_fmt`/`key::unix::fail`:
    `Spawn.StartRefused`); `Frame.leaf_bytes_kept`. `StartAt.at94` (stage 8 beside `at30`: back from the
    `pthread_setspecific` at 93); `adv_at30` handles both; `spec_run` covers 30 and 94.
  - **Left for the 90 path (`adv_at90`, stage 7 → 8 `at94` or an end), in order:**
    1. `DTORS + 8`'s loads (5, 14): the walks `dtors5`, `dtors14` now start from `LazyInit.lFn` (the word alone, an
       alias of `DTORS - 8`; the leaf reads `load 0 0 8` into RSI). Left: their run lemma (as `reg_read`, the region
       at `addrOf dtorsKeyLabel + 8`) and `ro_upto` (`KeptIn.b`, the word in `StartImage`).
    2. `cas30` in the run: a `cas_stepA` (from every view, one-piece read of `DTORS`, write `DTORS` ⊆ `StartWr`) and a
       `cas_upto` like `rmw_upto` (the lock drains; installed: `DTORS` holds the key on the view after; lost: RAX the
       view's word, not `0`), `DTORS` set after either way (`dtors_keep` needs it for `at94.dtors`).
    3. key liveness across thread i's own steps: a program step keeps `Sys.lib` (arch `step`'s second disjunct passes
       `P g`; no lemma yet), `startKeep`/`LiveKept` keep other keys at `pthread_key_create`; the others by `KeysHeld`.
    4. `pthread_key_delete` (22, 33) by a `lcall_upto` variant over `call_upto_w` (`Lw := (K · key)`).
    5. the call at 90 (walk `tsLazy90`, checked: `.call lazy_init 91`; `LazyKeyLazyInit.code[0]?` is its label),
       `lazy_init` at `fb = sp - 120` (calls at RSP `sp - 120`, `e = 120`; `got_upto` with `lzMake8`… frame
       `sp - 128`, 56), `lret_run`, `lazy_run`, `tcall_upto` at 93 (key live by `DtorsLive` from the `lock cmpxchg`'s
       moment), to `at94`.
  - Then item 3 of the assignment: the hooks (stage 18 on: the call at the shim's 23, `hkHead` … their TLS call at 13,
    `register` at 91, `SpawnHooks::drop` at 23, the drop glue at 72, the return; each hooks segment must also carry
    the return address at `fb + 104` as `LKeep` does), the loop head, `initialize`, `Once::call`, `start_safe`,
    `#print axioms`, `once_mem`, `once_buf`.
- **Worker `ThreadStart24`** (the gate list, `/tmp/ts24-gate.txt` on Lucy = ThreadStart23's plus `Start.LzAccess` and
  `Start.LzCalls`, built before each commit; `realrun` rebuilt; `run.py complete --rows C12_09Start` ok; `check`: no
  FAILS; `all` not run). All of it is groundwork for `adv_at90`, which is still not written:
  - **Lift** (af16639959, told the pool line, ThreadPool30 merges it): `Lift.step_lib_nolib` (a step from no place of
    the C library keeps `Sys.lib`: `arch`'s second disjunct passes its `g`) and `Lift.step_lib_post` (a library call's
    step meets a guarantee `Q` of its contract on the run's states: `Q S.lib S'.lib l`, `l` the thread's new state,
    whose memory is the view after it off the library's bytes).
  - `Start/LzAccess.lean`: `fn_run` (the loads of `DTORS + 8` at 5 and 14, into RSI; `ro_upto_st` on them with the
    word in `StartImage`'s last clause, `ko_img (.inr (.inr (.inr (.inr (.inr h)))))`, NoWrap from `DTORS`' 8-alignment).
    `CallSites`: `tsLazy90` (`cPlt 88 8`, `.call` of `lazy_init`'s label at 91), `callLeaf_lazy90`; `lazy_init`'s
    entry from its placement: `hpl_l.label (j := 0) rfl` (`Placed.label`).
  - `Count`: `one_cas30`, `cas_stepA`, `cas_mem`; `LazyCas.cas30` now reads and writes `DTORS` alone. `Run.cas_upto`:
    the install in the run (buffer empty before and after; installed: the view's `DTORS` = RDI, ZF, registers kept;
    lost: the view unchanged, RAX the view's word, so `DTORS` was set); also `(r.s (m'+1)).lib = (r.s m').lib` and the
    thread's states over the wait. Still to add to it if needed: `R` from the view at `m` to the view at `m'` (the
    wait), for carrying the frame across the cas (or take the facts from the view at `m` after `SPos.toView`).
  - `Run.call_upto_w` also gives `Lift.IS r i m'` and, for a guarantee `Q g g' st` of the call's contract from every
    library state (`∀ g d, Lg g → Lw g → R … d → Call.call tb g (view s d) (Q g)`), `Q (r.s m').lib (r.s (m'+1)).lib l`
    with `view l V = view s' V` and `l`'s memory the view off the library's bytes. `Stage9.lcall_upto_w` carries it
    (and `Lw`, `hw`, the states over the wait); `lcall_upto` is its instance. `StageKit.ro_upto_st`, `fr_upto_st`,
    `Stage9.frun_upto_st`, `got_upto_st` give the states `Inv` over the piece (the old names are their instances).
  - **Key liveness** (`Run.lean`): `Guard.prog` (the guard at `Inv ∧ ¬ lib pc`: pass it with
    `hinv := fun s h ↦ ⟨hI.lazy s h, hlib.not_lib (LzPc.code h).prog⟩` to the walks, so their `StandsAt` says no library
    place), `nolib_keep` (then each of the thread's steps there keeps `Sys.lib`), `keys_span` (a key `v` made live by
    the thread's step at `j`, not live before, live up to `a`, stays live up to `b` when the thread's own steps from `a`
    keep it; the others' moves by `KeysHeld`). For the calls: `LzCalls.create_post` (every live key kept; on success the
    out word holds a key live after and not before), `delete_post` (every live key but the deleted one kept), both as
    `lcall_upto_w`'s `Q`; `create_step`, `delete_step` are `lcall_upto_w`'s `hstep` (`delete_step` with
    `Lw := K · (keyOf s1)`).
  - **Main's ruling, `StackGotApart`** (`Hyps.lean`, internal premise of `start_safe`): `pthread_key_create`'s contract
    asks `GotApart` of the out word; nothing in the start gave the stack apart from `runtimeSyms`' GOT slots. The row
    checks it (`+ StackGotApart`, `stackGotApartB`): holds on keccak and recursion. `create_step` takes `GotApart` of
    the out word; derive it from `StackGotApart` (the out word at `fb + 16`/`fb + 12` is in the stack region).
  - `LzCalls.factsOff_lz`: the stage's facts are off `errno` and `DTORS` (`StartWordsApart.reads`/`blocks`), for
    `common_trX`/`box_trX`/`record_trX` at the end (`at94`) with `X := errno ∨ DTORS`: carry, through the lazy pieces,
    "every `KO` byte off `errno` and `DTORS` as at 90", the stack, `tp` and `DTORS` mapped.
  - **`adv_at90`, the plan** (new `Start/Stage17.lean`, importing `LzCalls`; premises as `adv_at87`'s plus
    `Placed LazyKeyLazyInit.code kl`, `KeysHeld r i K n M`, `StackGotApart rt sp`, `∀ M', DtorsLive r i K n M'`):
    1. 90: `plt_callOk hpl tsLazy90 callLeaf_lazy90` by `fr_upto` (frame `sp - 80`, 88) to `lazy_init`'s entry, the
       return address `k + 91` at `sp - 80`; `LEntry kl (sp - 120)`.
    2. `lhead_saved` (0 → 5) by `fr_upto_st` with `Guard.prog` (frame `sp - 120`, 48: `stkFrame (o := 120)`); `fn_run`
       5 by `ro_upto_st`; `make_run` (6 → 8).
    3. 8: `got_upto_st` (`lzMake8`, frame `sp - 128`, 56, `oF = 8`), `lcall_upto_w` (`e = 120`, `Wn` the out word
       `fb + 16`, `create_step`, `Q := create_post`; `hIS`, the moment `c1`); `made_run` 9 → 47 (`lend_run`, the
       message's print: `StartEnd.refused (.inr ⟨_, .inl rfl⟩)`), 30 (the first key nonzero), or 14 (it is `0`).
    4. 14: `fn_run`, `make2_run`, 17: create again (`c2`), `made2_run` → 47 or 22 (delete key `0`: `delete_step`,
       `hw` by `keys_span` from `c1` with `nolib_keep` over the walks and `create_post`'s `∀ v, K g v → K g' v` at
       `c2`), `del_run` → 60 (`lend_run`, `key::unix::fail`), 55, or 30 (the second key nonzero; live by `keys_span`
       from `c2`, `delete_post` at the delete with the key ≠ 0).
    5. 30: `cas_upto` (`cas_stepA`), `swap_run` → 42 (installed) or 33: delete the own key (live by `keys_span` from
       its create; the cas is a program step: `cas_upto`'s lib equality), `del2_run` → 60 or 42.
    6. 42: `lret_run` to `k + 91` (the word at `fb + 40` kept: `LKeep` over the walks, the calls' `hstk3` off the call's
       stack and `Wn`); `lazy_run` 91 → 93; 93: `tcall_upto` (`tsSpec93`) with the key live by `DtorsLive` from the
       cas's moment (installed: `DTORS` = the key on the view; lost: the view's word, nonzero), to `StartAt.at94` as
       `adv_at87` builds `at30`.
- **Worker `ThreadStart25`** (the gate list = ThreadStart24's plus `Start.LzRun` and `Start.Stage17`, built before
  each commit; `run.py complete --rows C12_09Start` ok, 37 keys; no statement changed, `realrun` not rebuilt; `all`
  not run):
  - **`adv_at90`** (`Start/Stage17.lean`, stage 7 → `at94` or the refused end): the call at 90 (`plt_callOk`,
    `tsLazy90`) by `fr_upto`, `lz_run`, `lazy_run` (now also DF), `tgot_upto` + `lcall_upto` at 93 as `adv_at87`'s 29,
    the key live by `lz_run`'s result, to `StartAt.at94`. Premises beyond `adv_at87`'s: `∀ M', DtorsLive`,
    `KeysHeld r i K n M`, `StackGotApart rt sp`, `DTORS` 8-aligned, `Placed LazyKeyLazyInit.code kl`.
  - **`Start/LzRun.lean`**: `lazy_init` in the run. `LzFacts` (at90's memory facts, R14, R15, DF; `tr`, `same`,
    `frame`), `LzFrame` (saved RBX/RBP and the return word at `fb + 24..48`), `KeysKept` (the thread's own steps keep
    a key: `of_lib`, `of_wait`, `snoc`, `trans`, `le`), `made_live` (by `keys_span`). Pieces: `lz_walk` (a frame walk
    at `Guard.prog`'s states: every key kept), `lz_fn` (5, 14), `lz_call` (`got_upto_st` + `lcall_upto_w` at frame
    `sp - 128`, `e = 120`), `lz_create` (8, 17: `StackGotApart` gives `GotApart` by `gotApart_sub`), `lz_delete`
    (22, 33: the key live by `made_live`), `lz_cas` (30: `cas_upto`, `DtorsLive` gives the installed or the other
    thread's key live from then on), `lz_ret` (42 → 91), `lz_end` (47, 55, 60: `StartEnd.refused`), `lz_30`
    (30 → 91), `lz_run` (entry → 91).
  - Changed: `cas_upto` also gives `R` from the view at `m` to the view at `m'` (the wait); `call_upto_w`,
    `lcall_upto_w` also give "no step of thread `i` before `m'`"; `lret_run` also gives the frame mapped;
    `Frame.wordOf_lt4`.
  - **Pushed**: d48987a74a (`adv_at90`, landed on main feb99ea1e0), a8c4300f6b (`KeptIn.img`; `got_upto_st` takes
    `hKi`; `lcall_upto_k` = `lcall_upto_w` for any kept set and guard state), 05c7b83a5e (merge of fork main
    feb99ea1e0; `fix-place-index` changed nothing; gate list built green; `Pool.SiteC` is gone from main, drop it
    from the gate list). `run.py complete` after the merge printed a missing `RealRun.Rows.W2RowsMore` build:
    rebuild `realrun` before the next row check.
  - **The hooks stage** (finished by worker `ThreadStart26`, see below): `StartAt.atHkReg` (stage 19, at
    `register`'s call 91; `startStages` 20; its `ret` is the `loadInt` form of the shim's 24 at `sp - 256`);
    `CallSites.shHooks23`/`callLeaf_hooks23`; `HkSegs`: `HkRetKept`, `hkHead_run` also gives DF, the return word and
    RDI, `hkRead_run`/`hkGetAddr_run`/`hkState_run`'s 91 case DF and the return word; `Hooks.hkState`/`hkTls` and
    `HkAccess` narrowed to `SPAWN_HOOKS`' 9 bytes (the start's `startTlsWords` region); `lcall_upto_k` takes any
    count `v`; `LzRun.dtors_box` renamed `box_dtors` (Stage13 has `dtors_box`). New `Start/Stage18.lean`
    (`adv_atHooks`, `facts_callA`, `FactsOff.or`, `closure_tr`, `ret_tr`, `callEnd_kept`).
- **Worker `ThreadStart26`** (the gate list = ThreadStart25's plus `Start.Stage18`, `Start.HkCallees`,
  `Start.Stage20`, `Start.Stage21`, `Start.Stage22`: `/tmp/ts26-gate3.txt` on Lucy; built green before each commit;
  `realrun` and the row rebuilt; `run.py complete --rows C12_09Start` ok, 37 keys; `all` not run):
  - Pushed: 01b627c6b6 (`Stage18`: `adv_atHooks`, stage 18 → 19), 715b093c63 (`Stage20`: `adv_atHk92`, stage 20 →
    21, the hooks from `register`'s return to the shim's 24; `HkCallees`: `sd_run` (`SpawnHooks::drop` of no hooks,
    whole), `drop0_run` (`drop_glue` of an empty slice, whole); `HkF` and its `frame`/`same`/`cell`), f3e541afa8
    (`Stage21`: `adv_atSh24`, stage 21 → 22, the shim to the loop head's TLS call at 11, `frO_upto`; `Stage22`:
    `adv_atHd11`, stage 22 → 23, the loop head's TLS call back at 12, RAX the block; `factsD_frame`,
    `factsD_callA`), then `StageKit`: `wordO_upto`, `roO_upto_st` (any places `Ok₀` of the program that are places
    of the start; `word_upto`, `ro_upto_st` are them at `CodePc`). `startStages` 24; new `StartAt` constructors
    `atHk92` (20), `atSh24` (21), `atHd11` (22), `atHd12` (23). `hdTls11` now cuts at `12 :: hOff` (its places
    `HeadPc`).
  - Note: `not_callStk`'s `n` must be given (`(n := …)`) when its range argument comes last. A stage proof past ~15
    pieces times out (200000 heartbeats): split it (`hk_dropped` carries `adv_atHk92`'s part after the drop).
  - Coming: agent `LibModel` rewrites `StartLibs`/`lib`'s premises (`HostLib.off`); build nothing new on
    `LibOffProg`'s present form; after it lands, merge main and adapt. Every premise of `start_safe` must be shown
    true at P.02's host or at the record before proofs rest on it.
  - **Left**: stage 19 (`register`: the direct call at 91, `Register.head/tail` walks (`register_call`, 56 bytes
    below the call's RSP), then `__cxa_thread_atexit_impl` through the GOT by `StartCalls`; its contract has
    `FatalEnd`, so the library call's `P` must hold at a `FatalStop` too: a variant of `lcall_upto_k` whose end is
    `LibBack` or `EndBy` with `StartEnd.fatal` is needed; back at the hooks' 92 = `StartAt.atHk92`); stage 23 on
    (`atHd12`: `tls12`/`tls13` by `wordO_upto` at `HeadPc`, a `tls_apart` for `WORKER_ID`/`IN_TASK` like
    `hooks_apart`, carry `WORKER_ID = num` and `IN_TASK = 1`; `sArr` reads the frame and the pool's words (a mixed
    walk as `Stage16`'s `frun_upto` + `eventually_stepP_ok`); `tls24`, `inc27` (the count to `2 + c`), `once31`,
    the cold path to `initialize` at 247, `Once::call`, the closure, `dec39`, `got48/49`, the end at 51
    (`StartEnd.ready`)); `start_safe`, `#print axioms`, `once_mem`, `once_buf` (owed to the pool line).
- **Worker `ThreadStart27`** (the gate list = ThreadStart26's plus `Start.HeadWalks`, `Start.HeadKit`,
  `Start.HeadSegs`, `Start.HeadCalls`, `Start.Stage23`; merged fork main at MemModel's `Step.wake`). Statement
  changes (approved by Main): `StartEnd.ready.w56` is `3 * num % 2 ^ 64`; `StartHandle.nz : tp ≠ 0`; `StartRecord`
  has `poolNoWrap` (16 bytes at `p + 576`) and `noWrap` (12 bytes at the record), each proved from the setup's
  block `NoWrap` by `StartRecord.poolNoWrap_of` / `noWrap_of`; row keys `tpNonzero`, `poolNoWrap`, `recordNoWrap`.
  `Count.rmw_stepA`'s post also gives the word mapped. Stage 23 (`atHd12` → `EndBy`/`StartEnd.ready`, no new
  `StartAt` constructor) is being split into pieces in `Stage23.lean`: `hd_arr` (12 → 24, green: the two TLS
  stores, the bounds check by `mix_upto`, R13 the record, the frame's 56). Next pieces: `hd_cur` (24 → 31; a draft
  is in `/tmp/s23b.lean` on pfv-a, unbuilt: `tls24` by `wordO_upto`, `sCur_run'` and `sInc_run'` by `frO_upto`,
  `inc27` by `rmw_stepA`/`rmw_upto`/`cnt_inc`, the count to `2 + o`); then 31 → 250 (`once31` by `wordO_upto`,
  `sOnce3_run`, `hInit247_run`); 250 → 251 (`hdInit250` by `plt_callOk`, `initialize`: `iHead3_run`, `iCall16`,
  `Once::call`: `oGot_run`, `oCall76_run` (slot `sl` generalized), the closure, `oRet95_run`, `iRet_run`,
  `iRet18_run`); 251 → 51 (`cOnceRet_run`, `cBack0_run`, GOT loads 48/49, `sGot_run'`), then `adv_atHd12` building
  `StartEnd.ready`. Kit: `HeadKit.LhF` (the loop head's carried facts) with `LhF.off`, `wa_off`, `mix_upto`;
  lessons: whnf timeouts at a declaration come from `Kraken.label?` evaluated in a defeq of `(l, n).1`-style
  projections or `addrOf … + c` with metavariables: state helpers with label variables (`tls_in`, `tls_map`,
  `tls_dtors'`) and generalize addresses (`sl`). Stage 19 and the library-facing parts wait for LibModel's
  successor commit (HOLD).
- **Worker `ThreadStart28`** (gate list = ThreadStart27's plus `Start.Stage23Init`, `Start.Stage23Adv`). Statement
  change (approved by Main): `StartCommon.vtNoWrap` (the handle closure's vtable slot at `handleVtableLabel + 32`
  does not wrap; `Once::call`'s call at 76 reads it), row key `vtNoWrap`; the pool's setup has it (`Setup.lean`).
  **Stage 23 is proved**: `adv_atHd12` (`Stage23Adv.lean`) takes `StartAt.atHd12` to `EndBy` (`StartEnd.ready` at 51,
  on the view by `StartHyp.keep`), by `hd_arr` (12 → 24), `hd_cur` (24 → 31), `hd_once` (31 → 250, `Stage23.lean`),
  `hd_init` (250 → 251: `init_in`, `once_body`, `init_out`, `Stage23Init.lean`) and `hd_back` (251 → 51). Its
  premises beyond stage 22's: `o n ≤ x0`, `x0 + 3 < 2 ^ 63` and the placements of `initialize`, `Once::call` and
  the closure (`ki`, `ko`, `kc`). The frames below the loop head's (`sp - 376`): the call's return at `sp - 384`,
  `initialize`'s 48 bytes at `sp - 424`, `Once::call`'s 112 at `sp - 536`, the closure's 16 at `sp - 552`; the
  kit (`stk_off`, `stk_in`, `stk_apart` on `sp - a` addresses, `sr_upto` = `mix_upto` on the stack and the record's
  words) is at the top of `Stage23Init.lean`. `OnceSegs`' walks now also give DF and the return address word
  (`frW … 104`) kept, `cWalk_run` its regions mapped, `oCall76_run` `Once::call`'s frame kept. Left: stage 19,
  `start_safe` (composing the stages, `startSafeAt_of`), `once_mem`, `once_buf` (HOLD for the library commit).
- **Worker `ThreadStart29`** (gate list `/tmp/ts29-gate.txt` on Lucy = ThreadStart28's plus `LibExamples`,
  `Start.RegWalks`, `Start.RegSegs`, `Start.AtexitCall`, `Start.Stage19`, `Start.Theorem`; built green before each
  commit; `realrun` rebuilt after the trusted change; `run.py complete --rows C12_09Start` ok, 38 keys):
  - a50c050eeb: merged fork main (the library model: `TextOk`, `SpawnOk` a premise of `StartSafe`; the start built
    unchanged; `fix-place-index` changed nothing); `lcall_upto_kf` (`lcall_upto_k` for a step that may end at `Fat`).
  - 8efdf9e0cc (trusted, plan owner's yes, 33rd read OK, landed by Main): `FatalEnd` covers only fatal ends whose
    library state keeps every byte `g` owns; witness `fatal_exists` (the clause is not empty). Reviewer's optional
    wording for a later commit: "gives none of its bytes back to the program".
  - 78ef25afc0: `RegWalks` (`hkReg91`, `rgRun`), `RegSegs` (`rg_run`, the fallback excluded by
    `CxaThreadAtexitLinked`), `LibCall.stepAt_libF`, `AtexitCall` (`CallFatal`, `lib_atF`).
  - 61a1a39d40: **stage 19** (`adv_atHkReg`: 91 → `register` → `__cxa_thread_atexit_impl` → 92, or
    `StartEnd.fatal`), **`start_safe`** and **`startSafe_of : … → StartSafe …`** (`Start/Theorem.lean`, `startRs`,
    `reach_run`); `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`. `SpawnOk` is not used.
    `PREMISES-SHOWN.md` (Lucy, drafts/live) has the rows of `start_safe`'s internal premises.
  - **Left**: (1) the re-basing for the pool (ThreadPool39/40): move `Run.after` (Pool/Carry.lean on a-threads3,
    `s n := r.s (w + n)`, `who n := r.who (w + n)`, word for word, same name `ProverAsm.Threads.Run.after`) into a
    Start module, and prove `StartSafeAt r i n F … (b + M)` with `n ≤ b` and no `StartEnd` of `i` at a moment in
    `[n, b)` ⇒ `StartSafeAt (r.after b) i 0 F … M` (Quiet and `AtomOn` restrict: `AtomStep r i n (b+k)` gives
    `AtomStep (r.after b) i 0 k` for `n ≤ b`; an end at `n' ≥ b` shifts to `n' - b`). Pool wraps it into `StartIn`
    (`x0 + 5`) and shifts `RefusedOff` (a Pool definition). (2) `once_mem`/`once_buf` (form agreed with
    ThreadPool39: on memory, at every move of worker `i` at `k` in its start up to its `StartEnd`, its own `Step` or
    a `Flush` of its buffer: the `Once` word `0` stays `0` with `threadOf` unchanged; a move making it `0` leaves
    `threadOf = tp`; while the word is `0` in memory, `i`'s buffer names neither word; under `StartSafe`'s premises).
    Plan: the stage lemmas keep only the outer `F` (`SPos`'s `Quiet`); `StartWr` holds the record words, so no `F`
    can hold them. Give stages 0..22 and stage 23 before `Once::call`'s `lock cmpxchg` an `hFW` on `StartWr` without
    the record words (`StartWrN`), run them at `F ∨ RecW`, and then the three record writes (the cmpxchg to RUNNING,
    the closure's handle store, the `xchg` to COMPLETE, both locked steps draining the buffer) by hand.
- **Worker `ThreadStart30`** (gate list `/tmp/ts30-gate.txt` on Lucy = ts29's plus `Start.After`; built green before
  each commit; `realrun` rebuilt; `run.py complete --rows C12_09Start` ok, 39 keys):
  - 23aa1c0ea5: `Start/After.lean`: `Run.after` moved word for word from Pool (the pool line deleted its copy,
    a-threads3 f64e0b4aae, and shifts `Kb`: `Kb j (b + m)`), `startSafeAt_after` (`StartSafeAt` on `r` at `b + M`,
    entered at `n ≤ b`, no `StartEnd` in `[n, b)` ⇒ on `r.after b` from `0` at `M`), `quiet_after`, `atomOn_after`.
  - 6a53d9f1d7 (trusted docstring): `FatalEnd`'s reviewer wording.
  - 15c5e6c98c, the cut (trusted, plan owner's yes; read 34 with its S1: `Lg` only up to `M`, so `hown`, `Guard.of_all`,
    `box_guard`, `free_upto` take bounds; `drafts/live/STARTSAFE-CUT.diff`): `FatalEnd rt C lib B K W g st P`
    fences `g'` (owns every byte `g` owns, `LiveKept B K`); `StartSafe` at `n = 0`, its window before the first stop of
    any thread (`NoStop (EndStop lib)`, `Ends`' form) and the start's end; `startSafe_of`'s hrun `∃ B K, LibContracts ∧`
    the five facts in that window, `DtorsLive r i K 0 M` bounded (the old `∀ M'` was unsatisfiable: known-faults row
    C12.09 "premises over the whole future"); `startSafeAt_carry`, `startSafeAt_upto`; `fatal_exists` (g' = g) and
    `fatal_fresh` (a fresh block owned by g'); Witness's `libCallAt_ret` renamed `libCallAt_retW`. Pool's
    `startOff_of_safe`, `startIn_of_safe` take a temporary `hstop : ∀ j, NoStop …` (ThreadPool41 replaces it).
  - **Left, in Main's order**: (2) `LibOffInstr` (WindowExample's finding: `LibOffProg` is false beside
    `lib (label! "syscall")`, the library's sections being placed code): `∀ c k j i, Placed c k → c[j]? = some (.instr i)
    → ¬ lib (addrOf (k + j))`, proved from `TextOk.off` (an instruction has positive size, so at a library entry it
    would be data); `ProgPc` then asks an instruction, and its builders (`progPc_of`, `CodePc.prog`, `HeadPc.prog`,
    `stub_prog`, the kits' `hprog` from `Ok₀` at every index, labels included) need the instruction fact. A thread does
    stand at a label's index (a jump's target), at the address of the next instruction (a label has size 0), so the
    fact to carry is "the index reaches an instruction through labels only" (per code, by `decide`; check first that the
    start's codes hold no other zero- or positive-size directive such as an alignment, else restrict `Ok₀`). Pattern
    for the size: `Cfg.placed_infix hp hj`, `Kraken.Layout.size`, `Host.layout.instrSize_pos` (`Start/Count.lean`'s
    `not_lib_at`, `Start/LazyCas.lean`). Done in b6d4d3d10d: `LibOffInstr` (WalkLib) and `Start.libOffInstr_of`
    (from `TextOk`); the users still take `LibOffProg`. A cheaper switch than re-proving `ProgPc`: any instruction
    `.instr i` at host index `k'` is placed code by itself (`Placed [.instr i] k'`: `labelFirst` is `True` off labels),
    so a state whose step decodes an instruction at its pc is off `lib` by `LibOffInstr` directly; check whether the
    kits' `hprog` can be replaced by that at the step (`step1Acc`'s decoded directive). Pool's users switch after the
    merge (ThreadPool41). Pool's `startIn_of_safe`
    still takes an unbounded `hstop` (its `StartIn` quantifies every `m`). (1) the split: the start's own
    steps keep DTORS' key and the box block live (`LiveKept` of each call), proved in stages 0-17 (the invariant
    threaded through `Advance`), so `DtorsLive`/`BoxBlock` speak only of the others' moves; then example (a)
    (EXAMPLES-TWO-THREADS.tsv: a second worker at its start, thread 0 in the site's wait `QuietWait`, `wait_upto'` and
    `waitPos_foot` of `Pool/Site0Run.lean`, witness library `libModel_exists`), then SETUP-OWED.md,
    `once_mem`/`once_buf`, PREMISES-SHOWN's rows.
- **Worker `ThreadStart31`** (gate list `/tmp/ts31-gate.txt` on Lucy = ts30's plus `Start.TextOff`):
  - 5dea7cfda1: **`LibOffProg` gone from the start.** `Start/TextOff.lean`: `step_lib_stays` (a step at a place of
    the library leaves the state as it is: zero-size directives or data there, by `TextOk.off`), `Eventually.offText`
    (drop those steps: every `hprog : ∀ pc, Ok₀ pc → ProgPc pc` of the kits is gone, and `CodePc.prog`, `HeadPc.prog`,
    `stub_prog`), `not_lib_code` (`RunCode c`: no data, last an instruction, `decide +kernel`), `not_lib_codePc`
    (needs `RegTail`: `register` is cut at `.LRegister_2`), `not_lib_lz`, `not_lib_stub`. `start_safe`/`startSafe_of`
    take `TextOk` from `hC.text`, and one new premise `hkrT` (the image's directive after `register`'s code is an
    instruction; Main: prove it at the recorded host in `RecFacts`' form, else owed: `drafts/live/SETUP-OWED.md`).
    `rmw_mem` takes `LibOffInstr` (Pool passes `H.hlib.instr`). Pool/Site/Drain still take `LibOffProg` (the next
    pool worker switches them: `OffHyp.hlib` to `TextOk`, `ProgPc` uses by `offText`/`not_lib_code`).
  - Merged fork main 1269e6d6e4 (a-thstart 63b6d453a3 landed there; `fix-place-index` changed nothing).
  - 618a88cb1a: `libCalls_all_exist`/`libModel_exists` end with `(∀ g, C.ok g) ∧ ∀ g q, C.own g q ↔ g.O q`
    (WindowExample2's request: `WLib.empty` is a state in order owning nothing). 6e607e73f5: a-winex's
    `Threads/DrainEndsEx.lean` (e633e2089e) cherry-picked, its destructuring `⟨C, hLM, -, hOA, -, -⟩` (WindowExample2
    makes the same edit). fef2ab8d12: `OneHostClash.lib_stays`/`data_stuck` were a copy of `Start.step_lib_stays`:
    gone, `mallocSpec_empty` uses the start's. Gate list for these: `/tmp/ts31-gate2.txt` (ts31's plus `OneHostClash`,
    `DrainEndsEx`).
  - The split's one risk is checked (Main's order): every contract the start's calls use keeps `B` and `K`
    (`MemCalls`, `TlsCalls`: library state unchanged; `ErrnoCallIn`, `FutexWakeIn`/`FutexWaitIn`: `g' = g`;
    `StartCallIn`: `LiveKept`, `pthread_key_delete` but `keyOf m`; `AllocCallIn`: every key, every block but the one
    freed or reallocated). No trusted change.
  - 9eb67c30cd: `Threads/Examples/StartEx.lean` (gate list `/tmp/ts31-gate3.txt`): `exR`/`exR_hyp` (the rely below,
    proved a `StartHyp`), `startS`/`start_global_of` (the two-thread state in `exL`, `StartSafe`'s first four
    premises). Next for (a1): the entry memory `d` with `StartMid` at `StartAt.entry` and the worker's facts
    (`StartStackIn`, `StartTlsIn`, the apart facts: choose `sp`, `box`, `tp`, `dp`, `np` in `exL`'s free space), closed
    at the recorded host; then the run premises over thread 0's wait.
  - (a1) notes: a rely for `StartHyp` at the example: `R d d' :=` kept bytes equal, a nonzero `DTORS` stays nonzero,
    `DTORS` and the count stay mapped; `wr` holds as the thread's writes `X ⊆ StartWr` agree on `X` and `DtorsWhole X`;
    `lib` needs `Lg g → ∀ q, StartKept q ∨ DTORS q ∨ count q → ¬ C.own g q`, true of every `g` the example reaches if
    `Lg g := g = WLib.empty` along a window where thread 0 only waits (futex calls keep `g`). The entry memory at the
    recorded host: `ProverAsm/P03/Loaded.lean` (`fileLoadedAt`, `fixed_seg`: the loaded file's words from the
    recording), or `ProverAsm/Contract/Prove/ImageHere.lean`'s `threadImage` from `ImageHere`. `OneHostClash.clash`
    does not hit (a1): `StartSafe` asks no one-thread contract (`MallocSpec`).
  - **Order (Main)**: (a1) `StartSafe`'s premises together, T = 2, thread 0 in drain's wait loop, the worker at
    `thread_start`'s entry; its row `partly` (startSafe_of's `DtorsLive`/`BoxBlock` over the worker's own moves not
    shown); then the split; then (a2) `startSafe_of`'s premises at the same state (row `yes`).
  - **(a1) plan.** Pattern: `Threads/DrainEndsEx.lean` + `ProverAsm/P03/DrainEndsEx.lean` (a-winex, b4a2e85c76; not in
    a-thstart: merging a-winex brings a-threads3's pool work, so wait for it on main or copy `exL`/`exS`/
    `threadsAt_noSpawn`): a host-free theorem over `RecFacts`-like facts, closed at the recorded host in
    `ProverAsmP03`. The premises: `ThreadsAt`, `LibModel` (`libModel_exists`), `OwnApart`, `SpawnOk` as DrainEndsEx;
    the worker's: `StartStackIn`, `StartTlsIn`, the four apart facts, `StartMid` at `StartAt.entry` (memory with
    `StartCommon`: `ThreadImage` (Bridge `Statement/Runtime/Pool.lean`), the GOT slots of `startRtSyms`, the TLS
    indexes, the vtables, the stack and TLS mapped, `StartHandle`, the workers' word, `DTORS` mapped; `StartBox`,
    `FreshTls`, `StartRecord` with `Once` = 3, the count word `1 + c`); a memory for those exists in
    `ProverAsm/Runtime/LibcWitness/Two.lean` (`m.dmem`: `image2 : ThreadImage`, `once2`, the pool's words, worker 1
    pending; its host is `LibcWitness.host`, not the recorded one: either close a1 there, if `LibApart`/`TextOk`
    hold of it, or put the words on `exS`'s memory). The run premises (`KeepOn`, `CountOn`, `BoxOn`, `BoxNotLib`,
    `Lg`, `NoStop`) over a window where thread 0 waits: `wait_upto'`, `waitPos_foot` (`Pool/Site0Run.lean`); the
    entry word must still be open, else the wait ends at once (ThreadPool41).
  - **The split, plan and size.** Today `DtorsLive`/`BoxBlock` are over every move; the setup can only give the
    others'. Thread a library-state invariant through the run kit (Main's choice; not `Lift.StepAt`, which Pool
    shares): (1) premises `DtorsOthers`/`BoxOthers` (the others' moves keep "a nonzero `DTORS` word is a live key"
    and "the box is in `B`"), the base at 0 from `StartMid`'s moment; (2) `SPos` (or the stage's `StartAt`) carries
    the invariant at `m`, and each kit lemma (`spos_keep`, `step_upto_g`, `runsOk_of`, `frame_keep`, `lcall_upto_k`,
    `lcall_upto_kf`, `free_upto`, `cas_upto`, `rmw_upto`, `got_upto_st`, `plt_stub`, `fr_upto_st`, `wordO_upto`,
    `roO_upto_st`, `frO_upto`, `sr_upto`, the head kit) gives it at `m'`: an instruction step keeps the library's
    state; a library call keeps it by its contract's post (`LiveKept` in `StartCalls`; check that `TlsCalls`,
    `ErrnoCalls`, `MemCalls`, `AllocCalls` posts keep `B`/`K`: if one does not say, that is a trusted change, ask);
    `free` (stage 15) drops the box, after which `BoxBlock` is not asked; `pthread_key_delete` (22, 33) drops only
    `keyOf m`, not `DTORS`' key (`LiveKept … (· = keyOf m)`); (3) `start_safe` derives `DtorsLive`/`BoxBlock` from (1)
    and (2). Size: the kit and stages 0-17 are ~7300 lines with 87 kit calls; ~15 kit lemmas and ~10 call kinds
    change: 3-5 worker sessions.
- **Worker `ThreadStart32`** (gate list `/tmp/ts32-gate3.txt` on Lucy = ts31-gate3 + `ProverAsm.P03.StartHost` +
  `Examples.WaitRun`; P02Cert/P03Rec generated in a-thstart by `scripts/p03record/build.sh --generate-only`):
  - 350c1edb35: **hkrT was false at every `mkX64HostExt` host** (`flattenProg` puts a `.word` filler after every
    section; KNOWN-FAULTS-A). `RegTail lib` is now "register's end at no place of the library" (`not_lib_end`);
    `ProverAsm/P03/StartHost.lean`: `startHost_recorded`, every premise of `start_safe` on code, labels and library
    places at the recorded host (placements, `regEnd_recorded`, `cxa_recorded`, `dtors_align_recorded`).
    `drafts/live/HOST-PREMISES.md` (section start_safe; WindowExample's rewrite had dropped it once).
  - cb866be0d4: `Examples/WaitRun.lean` (`wait_run`: thread 0 waiting for ever at any `QuietWait` site, a `Run`),
    `Examples/MemOf.lean` (a-winex's).
  - **TLS repair (plan owner: APPROVED, form (b); trusted; NOT committed, in the worktree)**: at the recorded host
    every @DTPOFF is negative: `tb` is the END of the program's TLS block (`drafts/live/TLS-LAYOUT.md`: block
    [tb-160, tb), errno tb-264, rseq tb-352; the byte map, padding 89..95). Done in the worktree, gate list + Pool
    FeetL/ReplFeet/SiteFeet GREEN: `PoolLayout.tb` (= `(tls).1 + size`), field `rseqOff`, `L.tp` dropped, `Rseq L i`,
    `PoolLayout.regions`, `LayoutApart`, `TlsIn` (every label ending `@DTPOFF`: its bytes up to `tb` in `L.tls i`),
    `ThreadsAt` = old two clauses + `LayoutApart L ∧ TlsIn L`; every `(L.tls i).1` meaning the block pointer is
    `(L.tb i)` (perl, 36 files); `RealRun/IdleOf.lean` (`tls i := (s.tbs i, 0)`); `exL` real (160, -264, -352),
    `exL_apart`, `exL_tlsIn (DtpoffIn 160)`, `threadsAt_noSpawn` takes both. Trusted diff:
    `drafts/live/TLS-REPAIR-TRUSTED.diff` (Main sends it to the reader; lands with the recorded example).
    **Left**: `ProverAsm/P03/TlsLayout.lean` (in ProverAsmP03's globs) builds but for `dtp_ok`: `decide +kernel`
    does not reduce `String.endsWith` (well-founded). Replace the check by a kernel-reducible one (e.g.
    `"@DTPOFF".toList <:+ l.toList` via `List.IsSuffix`, proving `l.endsWith "@DTPOFF" = true →` it, or state `TlsIn`
    with the list suffix after the reader's yes); then `threads_two_recorded` (the two-thread example with the real
    size) closes. Landed theorems that had ThreadsAt and StartTlsIn together (degenerate at the recorded host before
    the repair): `Start.start_safe`, `Start.startSafe_of`, `Pool.startOff_of_safe` (and `StartSafe`'s statement).
  - `Examples/ReplWait.lean` (untracked, fails): replicate's wait as `WaitRun`'s site; fixes: `omit [Host]` on
    `repl_runCode`, its `decide +kernel` hits maxRecDepth (set it, or check `RunCode` on the wait's 19 directives
    only), `replM_ret` (`Nat.mod_eq_of_lt` form `% 256 ^ 8`), `Ctx.Ok` has 6 fields, `get64_set64` lemma names.
  - (a1) next: ReplWait, the worker's entry memory (`StartMid` at entry, with `fillW`), the run premises over
    `wait_run`'s run, the P03 closure; row stays 'no, in work' until then.
- **Worker `ThreadStart33`** (gate list `/tmp/ts33-gate.txt` on Lucy = ts32-gate3 without P03 + Pool `FeetL`,
  `ReplFeet`, `SiteFeet`; with `realrun`, `ProverAsm.P03.StartHost`, `ProverAsm.P03.TlsLayout`; on fork main
  161a22098d, P02Cert/P03Rec regenerated): the TLS repair landed in ONE commit with the 35th read's R1-R4
  (`THREADS-review.md`):
  - R1 (P1): `NewThr L i q` is `∃ r ∈ L.regions i, InRange r.1 r.2 q`: the new thread's block, `errno` word (which
    `pthread_create` zeroes in the creator's call), `rseq` area, stack and record.
  - R2: `TlsIn` keeps `String.endsWith`; `Start.startTlsIn_of` bridges it by core's
    `String.endsWith_eq_endsWith_toSlice`, `Slice.endsWith_string_iff`, `copy_toSlice` (list suffix). A kernel scan
    of every label for the suffix timed out (about 0.1 s a label): `dtpoffIn_recorded` now reads the certificate's
    names check instead (`names_of_check` with `library_names`: every `@DTPOFF` label has `TlsBinding`, in the
    block of 160 bytes of `linked_file`; `tls_off_le`).
  - R3: `StartSafe`'s premise `StartTlsIn L i t0.tb` is now the label fact `StartTlsFit` (each start word: its label
    resolves to `a`, its width ≤ `(0 - a).toNat`); `start_safe` derives `StartTlsIn` from `ThreadsAt`'s `TlsIn`
    (`startTlsIn_of`); `startTlsFit_recorded` (P03/TlsLayout) proves it at the recorded host; row C12_09Start:
    `byTheorem`, and `ThreadsAt.LayoutApart`, `ThreadsAt.TlsIn` added (41 keys).
  - R4: `PoolLayout.regions` has the record `(L.record i, threadBytes)` as a fifth kind, so `LayoutApart` puts the
    records apart; `exL_apart` covers it.
  - Use parameters (above): a worker's `L.stack` is its usable stack, below its static TLS and TCB.
  - `threads_two_recorded`: `DrainEnds`' premises with two threads in `exL` (real sizes) at the recorded host.
  - `Examples/ReplWait.lean` builds (second commit): replicate's wait as `WaitRun`'s site (`repl_offLib`,
    `repl_quietAt`, `repl_enter`; `replM_ret` needs no bound on `sp`).
  - (a1) done: `startS z w d g` takes thread 0 `z` (`start_global_of` with `hz`, `hzst`); `ReplWait.replThr k p`
    (`replSt` at RSP `exSp0`, block `exL.tb 0`) with `replThr_stack` is that `z`, in `repl_enter`'s invariant.
  - (a1) next, the plan: the worker's entry memory by `fillW` (`StartMid`: `StartBox`, `FreshTls`,
    `ThreadImage`, the start's words) at concrete `box`, `tp`, `dp`, `wp`, `np` apart from `exL`'s regions and the
    pool's entry word (`StartKept` holds `p + poolWorkers`, not the entry word, so thread 0's close keeps `exR`);
    `wait_run` from it; then over its run: `KeepOn`/`CountOn`/`BoxOn` (only thread 0 moves, writing the entry
    word), `BoxNotLib` (`WLib.empty` owns nothing), no stop and no `StartEnd` (the worker stays at
    `thread_start`'s entry; thread 0 in the wait), `Lg := fun g ↦ g = WLib.empty ThS`, `F := fun _ ↦ False`,
    `x0 = 1`, `StartTlsFit`/`DTORS` from P03. Row in EXAMPLES-TWO-THREADS.tsv stays 'no, in work'.
  - Left after (a1): the split, (a2), example (b), `once_mem`/`once_buf`.
- **Worker `ThreadStart34`** (gate list `/tmp/ts33-gate.txt` on Lucy + the new modules below; no merge of fork main
  since 161a22098d, which holds 93d721b39c): **example (a1) closed** at the recorded host.
  - `Examples/MemList.lean`: `memOf ws` (a memory from a list of words `(a, v, n)`, the first winning), `WsApart`,
    `memOf_get_in`, `memOf_word`, `memOf_word_tail`, `memOf_head_word`, `memOf_isSome`; numbers of regions
    (`inRange_nat`, `inR`, `apart_nat`, `wsApart_of_nat`, `sep`, `noWrap_of_in`).
  - `Examples/StartLabels.lean`: the example's label facts as ONE boolean `a1Check f` over the labels' numbers `f`
    (image words below `0x40000000` and apart, `DTORS` apart from `StartImage`, the TLS cells apart, `thread_start`
    at none of `stopLs`, the three `tls_index`es at ONE address: the recorded linker made one index, so the example
    holds one such word); `at_of_low`, `apart_of_B`, `ne_of_B`, `eq_of_B`, `cell_of_B`; `endStop_pc`, `startEnd_pc`.
  - `Examples/StartEntry.lean`: the worker's objects (`exBox`, `exDp`, `exNp`, `exTp` = `exL.record 1`, RSP
    `exSp1` = `0x6001FFF8`) and the memory `exD` (pool words: entry `1`, exited `0`, workers' array, length `2`; the
    record's `Once` `3`; box; closure data; handle count `2`; stack; TLS block zeros but `SPAWN_HOOKS`' state byte;
    `imgWs`: GOT slots, vtables, `tls_index`, `DTORS` `0`). `Examples/StartFacts.lean`: `wThr`, `exD_startAt`
    (`StartAt.entry`, so `StartMid`, `o = 1`), `ex_stackIn`, `ex_stackApart`, `ex_countApart`, `ex_boxApart`,
    `ex_wordsApart` (budget `≤ 0x8000`). NB: everything host-dependent is under `[Host]`, not `[Kraken.Labels]`
    (`startTlsIn_of` is stated with `[Host]`: a mismatch timed out in `whnf`).
  - `Examples/StartA1.lean` `start_a1`: from `start_global_of` and `wait_run` over `ReplWait` (thread 0 alone moves),
    every premise of `StartSafe` is fed to it (`StartSafe … → StartSafeAt r 1 0 …` for every `M`): `exLg` (empty
    library state), `exRr` (`exR` on `StartKept`), `F` empty, `x0 = 1`; `KeepOn`/`CountOn`/`BoxOn` because memory
    changes only at the entry word (`exR_same`, `kept_off`), `BoxNotLib` as `WLib.empty` owns nothing, `NoStop` and
    no `StartEnd` by places (`repl_pc`, `hk0`; the worker's RSP for `ready`).
  - `ProverAsm/P03/StartA1.lean` (in ProverAsmP03's globs): `a1Check_recorded`, `repl_recorded` (replicate's wait
    directives 109-127 at none of `stopLs`), `start_a1_recorded`. Row C12.09: `partly`.
  - Next: the split (plan above, ThreadStart33's entry), then (a2) at the same state (`startSafe_of`'s `DtorsLive`,
    `BoxBlock`), then example (b) C12.15 and `once_mem`/`once_buf`.
- **Worker `ThreadStart35`, the split** (committed by `ThreadStart36`: the gate list `/tmp/ts35-nop03.txt` green with
  `--dev` and normally, `ProverAsm.P03.StartHost`, `TlsLayout`, `StartA1` green, `realrun` up to date,
  `run.py complete --rows C12_09Start` ok, 41 keys; PREMISES-SHOWN/SETUP-OWED rows on Lucy updated): the split is
  written end to end. Stages 0–15 are `AdvanceL` (hyps `hIB hdo hbo` last; Stage0/Stage1 take
  `hIB` after `hI`); `tcall_upto` carries `StageLib` (`hkeep` from `call_keeps`); lz pieces output `StandsAt Inv`
  and `OwnOn`; `lz_cas`/`lz_30`/`lz_run` take `StageLib 7` and return `StageLib 8` and `KeyOn` (`MadeHeld` or
  `DTORS`' key by `DtorsKey`; `KeyOn.span`); `free_upto` takes `BoxOthers` and `B` at its entry; create/delete
  posts return `LiveKept`. Theorem.lean is cut over (`DtorsOthers`/`BoxOthers` in `start_safe` and `startSafe_of`'s
  hrun, `StartAt.boxLive`); `DtorsLive`, `BoxBlock` and the old `stages_safe`/`startSafeAt_of` are deleted (the `L`
  versions renamed to them). Every Start module up to Theorem dev-builds (`--dev`, kernel off) and `check` is clean
  on the stages. Left: the gate list dev then normally (ask Main before P03), realrun (hrun changed) and
  `run.py complete --rows C12_09Start`, commit, push; PREMISES-SHOWN/SETUP-OWED rows (Lucy) for
  `DtorsOthers`/`BoxOthers`; then (a2), example (b).
- **Worker `ThreadStart35`** (the split; gate list `/tmp/ts34-gate.txt` on Lucy, `/tmp/ts35-nop03.txt` the same
  without its 3 P03 modules): 6a15c10422 (green, pushed) is **the split's kit**, no statement change:
  - The new premises (Hyps.lean), which replace `DtorsLive`/`BoxBlock` at the cutover: `DtorsOthers r i F K n M`
    (`DtorsKey` at `n`; a move that is not `i`'s step keeps `DtorsKey` and a nonzero `DTORS` word) and
    `BoxOthers r i F sp box B n M` (at `n` where `BoxLive`, `B` holds the box; others' moves, `i` standing at `BoxLive`,
    keep it), both under `CountOn`'s `Quiet` guard. `DtorsKey r i K n k`: a nonzero `DTORS` word `v` on `i`'s view is
    live (`K`, `v % 2^32`) and not `MadeHeld` (a key `i`'s step made live since `n` and held since): that clause makes
    `lazy_init`'s deletes (22: key 0; 33: its own key, after losing the race) keep `DTORS`' key.
  - Own steps (Run.lean): `DKept r i a b` (i's steps keep `DTORS`' 8 bytes on its view), `OwnStep`/`OwnOn` (DKept,
    keys but `MadeHeld` ones, the box's block), `OwnOn.of_pure`, `ownStep_of_kept` (a call's `LiveKept … D`),
    `dkept_of` (from a kit's `Quiet F₂` with `DTORS ⊆ F₂` and its `StandsAt`), `dtorsKey_span`, `box_span`.
  - Stages (Safe.lean): `StageLib r i n K B box j m := (j ≤ 7 → DtorsKey …) ∧ (j ≤ 15 → B … box 24)`; `AdvanceL`
    (`Advance` taking `StageLib j m`, giving `StageLib j' m'`); `Advance.toL` (stages ≥ 15 lift for free),
    `AdvanceL.rel`, `stagesL_safe`, `startSafeAt_ofL` (needs `StageLib j n` at the entry: from `DtorsOthers.1` and
    `BoxOthers.1`, plus a lemma still to write: every `StartAt j` with `j ≤ 15` is `BoxLive`), `StageLib.span`,
    `ownOn_pure` (steps off the library: guard `hG.prog`, `hinv` giving `¬ lib` by `TsBox.not_lib`/`not_lib_lz`),
    `ownOn_call` (a call taken alone: wait, then one step with `LiveKept`).
  - Kit outputs: the full variants `wordO_upto_st`, `word_upto_st`, `roO_upto_st`, `ro_upto_st`, `fr_upto_st`,
    `frun_upto_st`, `got_upto_st`, `lcall_upto_kf/k/w` (after `StandsAt`), `rmw_upto` give `DKept` over their span;
    the short variants are their projections (post-free stages unchanged).
  - **In the worktree, not committed**: Stage0 (`adv_entry`) and Stage1 (`adv_at8`) converted to `AdvanceL` (extra
    hypotheses `hIB : ∀ s, Inv s → BoxLive sp s`, `hdo`, `hbo`; their kit calls under `hG.prog`), both check clean.
    Theorem.lean still calls them as `Advance`: it breaks until the cutover.
  - **Left, in order**: stages 2-14 to `AdvanceL` the same way (stage 2 = Stage14.lean's TLS call: use `lcall_upto_w`
    with `Q := fun g g' _ ↦ g' = g`, from `TlsCalls`: the call's post is `P g`, the state unchanged; the Q obligation
    from the StepAt's `Call.call … (fun _ _ ↦ True)` and `TlsCalls`' iff; tcall/lcall in stages 11-14 with
    `startKeep`'s `LiveKept`; `tplt_upto`/`tgot_upto`/`tcall_upto` need `_st` variants with StandsAt, DKept and the
    Q clause); stage 6 (consumer: the key read at 87 live from `DtorsKey` at the load moment; carry it to the call by
    `DtorsOthers` and the own steps, `call_upto_w` with `Lw := K · key` instead of `Guard.and`); stage 7 (lz: DtorsKey
    to the CAS; the lost case: the winner `w` has `¬ MadeHeld`, so the delete at 33 keeps it; the won case by
    `made_live`; `lz_run`'s "live up to M" becomes "live up to the use" with the own steps' `KeysKept`); stage 15
    (`free_upto`'s `hblk` → `B` at the entry moment by `StageLib`, the wait by `BoxOthers`); Theorem.lean cutover
    (`start_safe`/`startSafe_of` take `DtorsOthers`/`BoxOthers`, all `AdvanceL`, `startSafeAt_ofL`), delete
    `DtorsLive`, `BoxBlock`, `stages_safe`, `startSafeAt_of`; PREMISES-SHOWN rows; then (a2).
- **Worker `ThreadStart36`, status at its end**:
  - The split: committed and pushed, a-thstart 6574c13594 (gate list green `--dev` and normally, P03 StartHost/TlsLayout/
    StartA1 green, `run.py complete --rows C12_09Start` ok, 41 keys). PREMISES-SHOWN/SETUP-OWED rows on Lucy updated.
  - **Finding (plan owner's correction (A))**: at the recorded host the old `HostImage` (every directive of
    `Host.exe`) covers `[0, 2^64 - 8)`: `flattenProg`'s `.word` fillers span every gap, and `Xs` has label-only
    sections at vaddr 0 (`@TLSLD`) and at the `@DTPOFF` offsets. So the witness library can hold no live block,
    `AllocCalls`' `Img` is false there, `Mine` is all memory. `drafts/live/HOSTIMAGE-USERS.md` lists the other readers.
  - **Host.secs** (Bridge `Host` field with its law; `flatSecRanges`, `flatSecsOk_range`, `flatSecRanges_law` in
    ElfWitness): committed ALONE on rebuild2, prover-fv/worker/a/rebuild2-secs = 78b64a8c3e (parent 9d1c61301e,
    worktree `a-hostsecs` on pfv-a); RebuildSix/RebuildHandFive told.
  - **Left for the second commit on rebuild2-secs** (diff to Main first): `HostImage` from `Host.secs` (in the
    a-hostsecs worktree, uncommitted; copy `/tmp/ts36-design.patch` on pfv-a); the recorded-host lemma that its secs
    are the file's sections (OPEN QUESTION for Main: mkX64HostExt's sections are the certificate's pieces: functions,
    tables, GOT slots, `Xs`'s `.nops` paddings and stubs, the library's one-byte placeholders (H2), not the ELF
    section headers; `.data`/`.bss` are no directives, so the law forbids them as sections: "exactly the file's
    sections" needs the law or the pieces changed); the 1 GB malloc block and Mine-not-all lemmas at the recorded
    host; H3 (`.tdata`/`.tbss`); a RealRun layout row (recorded live blocks off HostImage).
  - **(a2), committed by `ThreadStart37`** (gate list `/tmp/ts35-nop03.txt` + `Examples.StartA2` green with `--dev`
    and normally, `ProverAsm.P03.StartA1` green): `Start.libContracts_exists` (LibContracts at `WLib.B`, `WLib.K`); `start_global_of` at
    any library state, giving `LibContracts`; the box moved to `0x300000000000` (`StartEntry`/`StartFacts`:
    `hiRs_low`, `ws_low` with the TLS block's either side); `StartA1`: `exG` (the box a live block if `BoxOffImg`,
    no key, no owned byte), `exLg := (· = exG)`, `ex_run` (the run and all its facts) and `start_a1` from it;
    `P03/StartA1` restated at `exS0 k`; new `Examples/StartA2.lean`: `a2Check` (runtime GOT slots low), `got_low`,
    `ex_gotApart`, `start_a2` (DtorsOthers, KeysHeld, StackGotApart, BoxOthers, StartNoRead on the run, and
    `StartSafeAt` by `start_safe`, no premise left), host-free with `BoxOffImg`. To do after the rebuild lands in
    a-thstart: `BoxOffImg` at the recorded host from the new `HostImage` (the box must sit in a real gap; with the
    old one the image-top lemmas `/tmp/ts36-ImageTop.lean` bound only the last section's end), `a2Check_recorded`
    (decide), `ProverAsm/P03/StartA2.lean`, normal builds (P03: ask Main), row C12.09 'yes'. The plan owner's new
    rule: each example's library is NOT empty (`exG` holds the box).
  - Example (b) C12.15 and `once_mem`/`once_buf`: not started.
- **Worker `ThreadStart37`**:
  - (a2) committed, a-thstart 1e641c8af2 (gate list + StartA2 `--dev` and normal, P03 StartA1 green).
  - rebuild2-secs = 1158a2a53a (pushed; RebuildSix merges it): 5ce7ee792b `HostImage` from `Host.secs` (filter of
    sections that start at an entry of `Host.library`, in HostImage, since a classical filter in mkX64HostExt's `secs`
    would make it noncomputable for RealRun), `AllocCalls`' third conjunct (no live block has a byte of the image:
    `LIB-BLOCKS-OFF-IMAGE`), `img_not_own`/`block_not_img`/`handed_img`, Witness, TCB-runtime.md (also
    `ELF-BIND-NOW`); 1158a2a53a repairs Start/AtexitCall, LibExamples, DrainEndsEx, OneHostClash on rebuild2.
    AltLib2 fixes Pool/Live.lean:145 (the conjunct's `.2.1` projection) in its FS commit on top.
  - **Uncommitted in a-hostsecs**: `ProverAsm/P03/HostImage.lean` (recorded-host lemmas: pieces 2322 / 50253 bytes /
    apart / below 0x1a6da8, `pieces_alloc` (each in an allocated section but the @TLSLD [0,16)), `pieces_tdata`,
    `secs_perm`, `secs_count`, `hostImage_iff`, `statics_image`, `block_off`, `mine_sub`, `bind_now`) and its glob in
    lakefile.toml ProverAsmP03. Never built: rebuild2's P02Cert/P03 chain is red (StopsHost.lean:111, generated
    Objects.lean AddrExpr, P03/Stub). P02Cert/P03Rec were generated there (gen.py, generate.py after a pfv build of the
    generator's imports; running build.sh directly fails on read-only .ilean). P03/{Stub,End,Model,Refuted} in the
    worktree are copies from rebuild2-rc e493e2291e, not mine: revert them before committing. 611611 tells when the
    chain builds; then build +ProverAsm.P03.HostImage, commit it with the glob, tell RebuildSix.
  - Facts found: .data/.bss statics ARE pieces of Xs (each its label + .nops); [0,16) TLSLD piece; no .tdata piece;
    the file has DT_FLAGS BIND_NOW and DT_FLAGS_1 NOW|PIE.
  - Example (b) C12.15, first part: `Runtime/Witness/Joint/OnceWaitTwo.lean` `waits_two` (joint host, pool-of-two
    memory of `Field.lean`, the word RUNNING `1` at 0x20002000 set by the thread in the closure; all premises of
    `onceWaiterWaits` at the second thread's entry, and its futex wait). Left: `onceWaiterResumes`' premises at a return
    of that wait (needs `ErrnoLocationSpec (wrt 64)` on hostS: `LibcWitness/Pinned/Entropy.errno_spec`, and the return
    state u from `WaitReady`), `dlogOnceAcquire`'s (TABLE on the joint layout), then `once_mem`/`once_buf`.
- **Worker `ThreadStart38`** (second entry):
  - Example (b) C12.15, second part, a-thstart b0a7a15741: `OnceWaitTwo.resumes_two` (the second thread's execution
    from its entry reaches the wait; the first makes the word COMPLETE, the wait returns at `wakeRet`; all premises of
    `onceWaiterResumes` there, `__errno_location` by `errno_spec` on the joint host; it returns), `entryOk_word`.
    **Open**: `dlogOnceAcquire`'s premises. It needs a state that holds `babyTable` (opaque `GPow.dense (2^17-1)`):
    `TableBuilt` in 5 live blocks of `wrt 64`'s heap (HeapInv's header walk), and a `Conf` whose word is RUNNING with
    one open call. Main's route, still to be estimated before starting: write the table's value into the blocks by a
    definition, so that the content clauses hold by unfolding. Only the size bounds need proofs (index.len ≤ 2^17 by
    induction on `tAt`, so slots ≤ 2^19; coarse from strides = 2048; `GPow.Inv.index_size`/`coarse_size` are only
    ≤ 2^32, too weak for the heap below 0x1fffffe0).
  - once_mem/once_buf groundwork, a-thstart 940ae31519: `StartWrO` (`Start/Hyps.lean`: StartWr without the record's
    12 bytes, the TLS words named rather than the whole block). Stages 0–22, Lz, hd_arr/hd_cur/hd_back take
    `hFW` over it, and the word kits and `mix_upto` are generic in `Wr₀ ⊆ StartWr`. So these stages can run with
    F' = F ∪ RecW (their Quiet F' keeps the record on i's view and buffers no entry naming it). Main's shape (1),
    approved; 1 line per stage.
  - **Left for once_mem, in order**:
    (1) `rec_off`: StartWrO ∩ RecW = ∅ (stack by StartStackApart, the TLS words/DTORS/errno/tp by
    `StartWordsApart.blocks`, the box by `.reads`; `rec_dtors`, `rec_tp` exist);
    (2) `once31_run` read-only, like `got_run` (`envR`, `acc_oneOk`, a `decide` of the ro run), then `hd_once` on
    `roO_upto` with StartWrO, so all of Stage23 up to 250 is on the F' side;
    (3) a composition `stages_upto` (as `stages_safe`, stopping at stage 23) plus hd_arr/hd_cur/hd_once with F', up
    to `OnceLock::initialize`'s call (250), with Guard/CountOn/KeepOn/BoxOn for F' by monotonicity;
    (4) from 250 to `ready` by hand: `_q` variants of `sr_upto`/`fr_upto`/`frO_upto`/`mix_upto` that also give the
    walk's `Quiet (F ∨ ¬Wr)`; the Once body's `lock cmpxchgl` (3→1) and `xchgl` (→0, buffer empty: `execD`); the
    closure's plain store of `tp` into the handle word (buffered);
    (5) the buffer invariant across Flush moves (no entry names the Once word; an entry naming the handle holds tp),
    needing i's buffer at 0 to name no record byte (at a thread's entry it is empty: a spawn-side premise). Then
    `once_mem` (the Woken clauses for index `num` on any other thread's view, at i's moves) and `once_buf`. Others'
    writes: `KeepOn` keeps StartKept (the record is in it) on i's view; that is enough, because the Once word never
    sits in i's buffer, and after the xchgl the handle is not in it either.
  - Step 3 (HostImage at the recorded host): per Main 2 Jan, redo it on a fresh worktree of
    `prover-fv/worker/a/rebuild2-gen`'s tip (3859584185, the generator fixed), once RebuildGen says P03Rec/Library
    is green. HostImage.lean imports it. The old worktree is `a-hostimg` (rebuild2-rc 2b7dda3d21, plus HostImage.lean
    and its glob from a-hostsecs, not the foreign P03 copies). P02Cert/P03Rec are generated there by
    `scripts/p03record/build.sh --generate-only` (log `~/prover-fv/logs/a-hostimg-gen.log`). Build +ProverAsm.P03.HostImage
    only after RebuildSix confirms P03/Stub and Runtime/Threads are green there, and after Main says go. Push as the new
    branch `prover-fv/worker/a/hostimg-rec`, and tell agent://611611/RebuildSix to merge it.
- **Worker `ThreadStart39`** (a-thstart, on fe5ab5ec90; built normally, no sorry, no new warning):
  - Steps (1)–(4) of the list above, and most of (5), are done:
    (1) `Stage23.rec_off`. It needs a new premise, `hrs`: the record lies off the thread's stack. No existing
    premise gives it.
    (2) `once31_run` is read-only (`Walks.sym_walk once31` has ro region 0). `hd_once` takes `hFW` over `StartWrO`
    and no longer takes `hca`.
    (3) `Theorem.stages_adv` (stages 0–22 for any F off `StartWrO`) and `Safe.stages_upto` (the stages below J
    advance → RunsOk, EndBy, or a position at a stage ≥ J).
    (4) `Start/OnceWalksR.lean` and `Start/OnceSegsR.lean` hold Once::call's walks, cut at the `lock cmpxchgl` (30)
    and the `xchgl` (78), plus the one-step lemmas `cx_step` and `xg_step`. `iHead3R_run` and `Stage23Init.srW_upto`
    (a walk within any `Wr₀ ⊆ StartWr` off F) are new; `init_in` and `init_out` take `hFWO` over StartWrO.
    (5) `Start/OnceMem.lean` holds the helpers and the trace. Helpers: `lock_upto` (a drained step, with the
    `Keeps (F₂ ∧ ¬own)` of its StepAt and the wait's rely), `stepP_one`, `flush_xchg_at`, `dtors_step`, `count_lock`,
    `view_kept`, `pre_span`/`post_span`. The trace: `RecPre` (the Once word not 0 on memory), `RecPost` (0 on memory,
    the handle tp, i's buffer naming no record byte), and `OnceTrace n M` (pre up to some x, post after it).
    `Start/OncePath.lean` `once_phased`: `once_body` in three runs, with F₁ ⊇ F ∪ RecW from n, then F ∪ once
    re-anchored after the cmpxchgl, then F₁ re-anchored after the xchgl. It gives `OnceTrace n M`, or the thread at
    initialize's 17 with once_body's facts, the trace up to the xchgl and the record after it (Quiet F n c, BufIn c,
    and the view at c has once 0 and handle tp).
  - **Left, in order**:
    (a) Restate once_phased's conclusion with `c = x + 1`. Extract `trace_pre` (RunsOk within F₁ from n →
    OnceTrace) and `trace_post` (the c-facts plus Quiet F₁ c M → OnceTrace with x := c - 1), and use them in
    doneA/doneC.
    (b) `init_phased`: hd_init's body with F₁, with `init_in` → `once_phased` → `init_out` (anchor c), and the same
    hso/f3 facts.
    (c) `trace23`: adv_atHd12 with F₁ (Guard from `Guard.of_all (KeepOn.anti hF1 hk) hLg`), with init_phased in
    place of hd_init and hd_back anchored at c. Its conclusion is OnceTrace n M ∨ (m5 ≤ M ∧ OnceTrace n m5 ∧ the
    EndBy shape at m5). Post on [c, m5] comes from post_span with hd_back's Quiet F₁.
    (d) `once_trace`: start_safe's preamble with F' = F ∨ RecW (`hFWO'` by rec_off; the .anti lemmas in OnceMem),
    `stages_adv`, then stages_upto with J = 23 or trace23. RunsOk/EndBy before 23 gives RecPre on [n, M] by
    pre_span: the Once word is 3 at the start. Stage 0 has it on the view.
    (e) `once_mem` and `once_buf` from OnceTrace. Premises: start_safe's, plus hrs, hb0 (i's buffer at n names no
    RecW byte) and hend (no StartEnd before M, so that the end at m5 forces m5 = M).
    `once_body`/`hd_init` duplicate once_phased/init_phased. Remove them once start_safe can take hrs and hb0.
- **Worker `ThreadStart40`** (a-thstart; gate `/tmp/ts40-gate.txt` on Lucy = ts35's list + StartA2, OnceWaitTwo and
  the six Once modules, green `--dev` and normally; axioms of `once_mem`/`once_buf`: propext, choice, Quot.sound):
  `once_mem` and `once_buf` are proved, steps (a)–(e) above.
  - `OnceMem.lean`: `RecOffStack L i wp num` (the named premise `hrs`, setup-owed, row in `drafts/live/SETUP-OWED.md`;
    no landed clause gives it: `LayoutApart` leaves out the workers' array, `StartStackApart` covers the start's
    `startDepth` bytes only; its giver is `Handed` of the setup's `malloc` plus `OwnApart (ThreadsOwn L)`),
    `trace_pre`, `trace_post`, and `step_new`/`flush_thr`/`buf_new` (a thread none at `k`, a thread at `k + 1`, has
    an empty buffer: so `hb0` is proved, not assumed).
  - `OncePath.once_phased`: conclusion `n < c ∧ c ≤ m' ∧ m ≤ m'`; doneA/doneC by `trace_pre`/`trace_post`.
  - `OnceStage.lean`: `init_phased` (hd_init on once_phased, init_out anchored at `c`), `trace23` (adv_atHd12 with
    `F₁`, hd_back anchored at `c`; the trace to `M`, or the end at `m5` with the trace to `m5`).
  - `OnceTrace.lean`: `StartAt.record`; `once_trace` (start_safe's premises + `hrs` + `hb0`; `F ∨ RecW` through
    `stages_adv`, `stages_upto` to 23, then `trace23`); `OnceWin` (the window: each `k ≤ M` before which the thread
    stood at no `StartEnd`; no premise `hend`); `onceWin_of`; `once_mem` (start_safe's premises + `hrs` + `n` the
    thread's first moment: `0 < n`, none at `n - 1`) gives `OnceWin`; `once_buf` (from `OnceWin`: word `0` on memory
    at `k` → the buffer names no record byte).
  - Left: `once_body`/`hd_init` still duplicate the new versions (`start_safe` uses them; it does not take `hrs`).
    The pool line's `Woken` from `OnceWin` is not done.
  - `dlogOnceAcquire`'s example (C12.15): not started. The plan owner's route, after the rebuild: `TableBuilt` from
    the landed producer `Hints/Init/Seq.table_init_spec` (`TableInitSpec`, a `SpecOrAbort`) run on a witness host
    whose malloc answers every request. At rebuild2-gen 04ab44b920 `AllocAbort` carries `Host.refuses`, a field of
    `Host`; MallocSpec's null arm gives `Host.refuses`, so a witness host with `refuses := False` (its malloc proved
    never to answer `0`) makes the abort arm absurd (`h.2.2`), with no change to `TableInitSpec`. Still to find or
    prove for that host's runtime: `(seqCfg rt).Ok` and `ClosureIn` (no lemma known); `OnceCallSpec` from
    `OnceWalk.onceCall_spec` (`LibcWitness/Pinned/WithPool`). `postCallback` (`OncePhase … 1`) is then that memory
    with the word set to `1` (`Conf` is plain data: `mem`, `gh`, `next`, `thr`). The symbolic route (the table
    written by a definition, `babyTable`'s sizes by `GPow.dense_spec` + `Index.WF.len_le` + `Tight`) was stopped.
  - P03/HostImage (step 3 of the ThreadStart38 list): not started; waits for RebuildGen's word that P03Rec/Library is
    green on rebuild2-gen.
- **Worker `ThreadStart41`**:
  - a-thstart d6062fde61 `Start/OnceWoken.lean`: `woken_win` (worker `i`'s part of `Woken` on memory in its start's
    window, from `OnceWin` with `num = i`), `RecAgree`/`WokenAt` and transfers, `view_get_of_bufIn`, and
    `hwk_of_starts` (the STOPPED window route's `site0_rely` hwk; it needs thread 0's buffer off every record and, per
    move and worker, `RecKept` or `StartCovers`: not built, the pool goes by the invariant route).
  - `once_body`/`hd_init` stay: `once_phased`/`init_phased` need `hrs`, `hb0` and the `Once` word `3` at `n`, which
    `start_safe` (from any `StartMid`) does not have.
  - The invariant route's start slot (plan owner's ruling: the start in PREFIX form, by joint induction on time;
    agreed with `PoolInv11`): prover-fv/worker/a/a-startslot f6944d89e9 `Inv/ClassifyStart.lean` on a-poolinv
    3dbe7897cd: `Start.start_move` (start_safe up to `k + 1`, the others' keeps before `k` only), `Inv.bufIn_own_step`,
    `Inv.start_entries`, `Inv.start_next`. PoolInv11 merges it and wires `StartSlot` (`Kp` relational with the birth
    `n`, `Kl` the library's facts up to `k + 1`, `step` giving the new state `l`, `Ev .start`'s middle conjunct
    `Off ∨ Agree`). Open: `born` (Rn's empty buffer by `Start.buf_new`, here in OnceMem, not on a-poolinv's base),
    `Kp`/`Kl` from the invariant's clauses, C's premises (`hph`, `hend`, `wk` kept) in the x86 `Cls`, and the example
    (two workers starting at once).
  - P03/HostImage: prover-fv/worker/a/hostimg-rec e8aa25323b on rebuild2-gen f8276fef56 (green normally; the never-built
    draft's counts were wrong: 3665 pieces / 1320896 bytes; `bind_now` now the certificate's parse fact), plus the
    trusted wording (Design/X64 HostImage docstring, TCB ELF-BIND-NOW row; Main's go). rebuild2-n's next owner merges
    rebuild2-gen then hostimg-rec and builds `ProverAsmP03` by name.
- **Worker `ThreadStart42`** (the start slot, agreed with `PoolInv11`; a-startslot on a-poolinv):
  - `Start/BufNew.lean` (`step_new`, `buf_new`): byte-identical here (a-thstart `64a0d889bc`, OnceMem imports it and
    dropped its copy and `flush_thr`, which is `Lift.flush_thr`) and on a-startslot, so both merge clean.
  - a-startslot `0204104862` (merged by PoolInv11 as a-poolinv `1168fbeb80`): `Inv/ClassifyStart.lean` birth case:
    `step_born`/`born_spawn` (a thread's first moment is `who k`'s `Step.spawn`), `born_entry` (x86 `SpawnOk`: RDX,
    RDI = RCX, block and stack, view = memory), `born_bufIn`.
  - a-startslot `52713f2e83` + merge of `1168fbeb80`: `start_arrive`/`arrive_endStop` (`.start` is GHOST, as a claim is;
    x86 `Cls` needs one field, (c1): at Closure0Closure1Closure12's directive 51, `ph = idle`, `rem = R13`, `wk`; the
    arrival is idle with rem 0, or an end of the process; the fatal end moves to `t.st` under the named premise that
    the return word agrees with the view); `start_entries` on any byte set `O` (F-union: own ∪ box24 ∪ tp8, agreed);
    `start_next` removed. `Examples/StartTwo.lean` (`two_start`): thread 0 spawns two workers in two steps (a
    `pthread_create` meeting `SpawnOk`, the library's state holding both boxes); by `step_born` + `SpawnOk` each has an
    empty buffer, reads memory, runs at `thread_start`'s entry (BoxLive) with its box in RDI. Host-free; no premise.
  - Agreed with PoolInv11 (who wires them into InvW/`StartSlot`): one ghost start record `sg i` and one clause `St`
    (kept bytes off the library and others' buffers; box off everything while live, a block of `B`; the count word
    `v + o`; DTORS unbuffered, its key live; the start's keys live; `Call.ok`) and a slot field `keep` giving
    `start_safe`'s five keeps per other move at `k' < k`; `Kl` from `St` up to `k + 1`. Owed in PoolInv11's
    `Classified` pass, as named premises: (d1) every phase's move names only Trk ∪ own ∪ pv ∪ the library's, never
    `C.ro`; (d2) `x64Own`'s array disjunct cut to each worker's own record (not `ThreadRo`, which is trusted);
    (d4) DTORS set only from 0 by a locked step, no other's key deleted; the count only decremented, never buffered.
  - Open: the slot's wiring (PoolInv11); a two-worker example whose workers MOVE in their starts needs the wired
    invariant (the keeps of each other's moves), so `two_start` stops at their births.
- The real-run check is the row `C12_09Start` (`RealRun/Rows/C12_09Start.lean`, worker `ThreadStart5`): `StartBox`,
  `FreshTls`, `ThreadImage` and the two words hold at `thread_start`'s entry of the first and the seventh worker, and
  `StartEnd.ready`'s facts at their first generation load (`+ ready`), on `recursion` (eight threads: the seventh to
  start is worker 6 on the shared records) and `keccak` (the first); `plain` has one thread. The thread model's
  premises are `not checked`.

## Between two dispatches (lane A, worker `BetweenJobs`; branch `prover-fv/worker/a/a-between`)

**Trusted text** (`Design/X64.lean`, `Design/Run.lean`; reviewed, commits `16cf3eb490`, `699396580b`, `d9be10bc2a`,
`697f2ece0c`):
- `IdleBytes L q` (was `PoolIdle L d q`): the generation, `Pool::entry`, the workers' array, and of each WORKER
  (`0 < i`) its record (`PoolLayout.record`), thread-locals, `errno` word and stack.
- `Keep` turned round: `KeepMine L H r n k` protects `Mine L H'`, thread 0's bytes (its stack, thread-locals, `errno`,
  the image, the heap blocks it holds), less its `rseq` area (`Rseq`, at `PoolLayout.tp 0`), `IdleBytes` and
  `L.statics`. `H'` = `Held r H n (k - n)`: `H` at the end, then `heldStep` at each of thread 0's own allocator calls.
  It is stated on what a mover's step DOES (keeps `Mine` on its view, buffers no entry naming it), not on its spans.
- `Ends` takes `Keep : Run A → Nat → Nat → Prop`; `DrainEnds` takes `H`.
- `TCB-runtime.md`'s rseq paragraph; `scripts/rseq-scan.sh` (run it after a change to the pin).

**Proved** (`Between.lean`, `BetweenRun.lean`):
- `lateFree_idle`, `Late.idle`: the sequential `LateFree` lies in `IdleBytes ∪ L.statics` for the runtime's layout.
- `between_jobs`: from `Between r L H n` (fairness; `KeepMine` up to the next opening; the pool opens only by thread 0's
  store; the library owns no byte of `Mine`) and thread 0 at `n` where a `RunsMine` run starts, thread 0 really reaches
  its end at some `k` before the next opening, holding `Held r H n (k - n)`, its real view agreeing on `Mine`.
  `between_jobs_idle` adds what the pool's invariant gives of the idle bytes at the same `k`.
- `not_stepMine_idle_read`: a load of the generation (an idle byte) is no `StepMine` step.

**Obligations, by name:**
- Of the end theorem: `L` (statics, thread-local and stack sizes, records, thread pointers, `errno` offset) is a
  definition from the setup's real layout, never chosen by the prover; `L.statics` covers every static a late worker
  writes (`startStatics`).
- Of the pool's setup theorem in the thread model: `Between.keep` after the setup (workers start late then too), with
  `H` its post's list WITHOUT the spawn's blocks (handed to `pthread_create`; `heldStep` does not drop them).
- `Between.closed` from the pool's invariant (`PoolAt`), `Between.own` from `AllocCalls` and `OwnApart`.

**Left: the bridge from the 71 sites' sequential proofs to `RunsMine`** (estimate 3k to 5k lines):
- a generic lemma: a sequential `step1Acc Rd Wr` segment with `Rd ⊆ Mine L H` and `Wr` apart from `IdleW L` is a run
  of `StepMine` steps (about 150 lines);
- for each library contract the prover calls (`malloc`, `calloc`, `realloc`, `posix_memalign`, `free`, `memcpy`,
  `memmove`, `memset`, `bcmp`, `__tls_get_addr`, `__errno_location`): the `ProverAsm` contract at an `RtState` view
  gives `StepMine`'s library clause with the post of the call's own end (about 10 × 100 lines);
- the invariant that ties the sequential `σ.live` (the caller's live blocks) to `Held` along the run (about 500);
- for each site, its reads in `Mine` and its writes off `IdleW` from `SharedApart` / `WorkerMem` (20 to 50 lines
  each, 71 sites; generator-friendly).
- The positive example (a fair run with `T = 2`, a late worker writing its record while thread 0 mallocs, writes and
  frees; all of `Between`'s premises) on the library witness (`Start/Witness.lean`).

**Beside `RunsMine`, a separate obligation `Thread0Writes`** (POOL-INV, Main's ruling; sequential, open, named):
thread 0's writes outside a dispatch lie within `Mine L H`, the pool words it owns and the runtime's bytes. `StepMine`
does not give it: it says the step writes and buffers no `IdleW` byte, and a box, closure or name copy handed to
`pthread_create`, or an image word of `StartImage`, is neither idle nor held. It is what keeps a late worker's
`StartKept` from thread 0 (with its layout half, `StartKept i` apart from `Mine L H`, an obligation on `L` and `H`).
