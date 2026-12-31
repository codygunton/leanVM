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

Afterwards: the Frame/ReadFrame fold (one parametric simulation of `Elf/X64/Frame.lean` and `Threads/ReadFrame.lean`).

## Next, in Main's order

1. **The rest of `DrainEnds` for `drain`.**
   - **`Atomic`:** each instruction of `drain`'s code accesses each shared word once. The counter's accesses are single aligned 8-byte loads or `lock xadd`, and the job's words are read-only.
   - **`Keep` and the safety clause, from tiling:** each task runs once, by the counter's `lock xadd`. The claims start at the `xadd`'s old value, and each new claim starts at or above the previous end (`loop` in `Drain/Run.lean` has this).
   - Belonging to the site rather than to `drain`: all joined workers have left before the wait ends. State what `drain` alone gives.
2. **Fold `Elf/X64/Frame.lean` and `Threads/ReadFrame.lean`** into one parametric simulation. This is required before landing, and one full rebuild is fine.

**Where to start:**
- `Drain/Run.lean` (`Hyp`, `Rely`, `Inv`, `Back`, `loop`, `drain_steps`, `drain_ends`) and `Lift.lean` (`run_lift`).
- `drain_ends` gives thread `i` reaching the return; it proves neither `Atomic`, nor `Keep`, nor safety.
- `Hyp.claim` is a premise that the job's proofs must discharge.
- The kept set is the job's words, not Pool[136,640): this must be reported to the coordinator.
