# Threads: where it stands (handoff)

The branch is `prover-fv/worker/a/a-threads`. The design page is `docs/ai/prover-fv/drafts/live/THREADS.md`, outside the repository. Option A, store buffers in the model, is chosen; `THREADS-TSO.md` gives the reasons.

## Done

**The trusted text, with buffers:** `Design/{Run,X64,Check}.lean`, commit `ab84fd997d63`, built.
- Run: views, `exec`/`execD`, `Flush`, and `Run.Fair` = `threads` + `drains`.
- x86-64: entries from `stepS` write spans; `Atomic`; `DrainEnds` on thread 0's view; `Keep`.
- Checks: `sb_both_old`, `silent_lands`, `entries_bytes`, `dekker_sc`, `dekker_tso`, and the old toy checks.

**1a:** `ReadFrame.lean` (`step1Acc_agree`, `AllAcc.post`).

**1c:**
- `Drain/Walks.lean`: the walks. The Pool's only region is the job's 24 bytes; the counter's accesses are cut out.
- `Drain/Steps.lean` (`b523bbaa79a3`): `head_run`, `load_run`, `first_run`, `claim_run`, `back_run`, `next_run`, `claim2_run`, `leave_run`. Each is in `Acc` = `step1Acc (Kd x job) (InRange (frame x) 88)`.
- `Drain/Counter.lean` (`df27f2736d2f`): `load20`, `load57`, `load93`, `xadd48`, `xadd84`, each one machine step from any memory.

## Broken

`Lift.lean` (1b) no longer builds. It is still written for the interleaving: `Sys` with no buffers, `Step.exec`, and a `Run.Fair` that is now a structure.

## Next: 1b on the view

1. **x86 step entries.** The model needs `view ⊕ entries = the step's end memory`. Proving that from the write spans needs a frame lemma on `stepS` paths, which does not exist: `AccFrame` is for `AllAcc`. The plan is to change `arch`'s step to `∀ cs, Changed nt m m' ws cs → P (st, entriesOf nt ws m' ++ cs)`.
   - `cs` are the bytes the step changed OUTSIDE its write spans (none, on Kraken's semantics), and the equation `foldl apply m (entriesOf … ++ cs) = m'` is part of `Changed`.
   - In `stepAt_of_acc`, build `cs` from an enumeration of `Wr`, which is the frame's 88 bytes for `drain`.
   - Tell Main: this changes the trusted text.
2. **`StepAt R s P`:**
   - `¬ lib`, and not at `sfence`;
   - for every `d` with `R s.mem d`: `stepS (view s d)`, whose ends are `∃ m₁`, P, R and the registers' equality, and `∃ cs, Changed`.
   - A step at `FlushAt` (a locked instruction) needs an empty buffer: `can_step` waits for `drains`, induction on the buffer's length while the thread is blocked.
3. **`At R t d s`**, with `d` the thread's VIEW. The rely `hkeep` covers every transition that is not thread `i`'s own `Step`, its own flushes included: an own head flush leaves the view unchanged, by `foldl`.
4. **`run_lift`:** as before, plus the drain wait. Then the composition (1c part 3): `K` = the frame, the job's words, `TOPOLOGY` and the slot; the counter's monotone rely; the claims as premises in `StepAt` form.

Afterwards: `formal/LIMITATIONS.md` and `TCB-runtime.md` still describe `Disciplined` and the x86-TSO prose. Bring them in line with `X64.lean`'s header.
