# The pool's invariant route (Inv/): where it stands

Branch `prover-fv/worker/a/a-poolinv`. Top and shape (statements only): `Top.lean`, `Shape.lean`; x86's hardest
classification cases: `Classify.lean`; the toy instance: `Abs/Machine.lean`.

## Done (`Gen/`, no sorry; axioms propext, Classical.choice, Quot.sound)

The invariant on the run's own states of ANY `Arch` read through `Gen.Rd` (`Laws`), its steps classified
(`Gen.Classified`, `Gen.Ev` per protocol phase `Gen.Ph`), a site of T threads and n tasks (`Gen.Site`, `Site.Ok`),
the claims' sequential facts as `Gen.Claims` (`Prog c`, `Post c`).

- `Inv.lean`: `Inv` = threads at phases + `Pre` (before the publication) or `Pub` (ghost claim map, ghost joins `jc`,
  cap ≤ 3 per worker, counter room, `drawn`) + `OwnBuf` (each free worker's buffer on its own bytes, `Cls.own` of
  its thread pointer).
- The own-bytes clause (Main's ruling): `Cls.own tb`, the bytes a free worker with thread pointer `tb` may write
  (its own and the pool's idle ones), and `Classified.own`: a free worker's buffered step adds entries on those only.
- `Keep.lean`, `inv_move`: every flush and every step but thread 0's from `out` keeps `Inv` (`own_sd`, `step_tb`).
- `Out.lean`: `inv_upto` (the invariant along a run up to thread 0's first arrival at `out`); `inv_out`/`pub_out`
  (at `out`: `Legal`, thread 0's buffer off the tracked bytes, `exited` = joins, every claim's `Post` on thread 0's
  view); `inv_start` (`Legal` + thread 0 before its first store → `Inv`, `V` its view); `legal_step` (from `Legal` a
  worker's move keeps `Legal` and every tracked byte); `legal_next` (a second call composes: `Legal` for `P` is
  `Legal` for the next site `P'` of the same pool whose claims' bytes are `Apart` from `Cls.own`);
  `refused_writes_output`. `Legal` speaks of the workers only (thread 0's buffer is the caller's between calls).
- `Win.lean` (WINDOW's general half): `inv_reachPre` (the invariant at every state reached before a stop or thread
  0's arrival at `out`); `PoolOk` (Legal with the workers at their phases), `inv_poolOk` (at `out`), `pool_move`,
  `pool_run` (kept after `out` by workers' moves and by other threads' moves leaving the generation and the entry
  word: thread 0 under `Disc`), `pool_safe` (free workers step), `pool_keep` (no worker's buffer holds a byte of
  `Mine`).
- `Live.lean`, `LiveOut.lean` (WINDOW's `live`, general): `fair_steps`/`steps_again` (a fair run moves a running
  thread), `Modes` (only free workers sleep), `ctr_move` (the counter does not fall after the publication), `reach`
  (a goal by a lexicographic measure), `rho0_step` (thread 0's measure), `reach_wait`, `rhoW_step`, `free_stay`,
  `worker_frees`, `all_free`, and `live_out`: in a fair run from a state of the invariant thread 0 reaches `out` or a
  thread stops, for an instance with `Dec` (a measure falling at moves that stay at a phase), only free workers
  sleeping, and progress at the invariant's states.
- The statement (Main's approval): `Inv/Shape.lean` `WinConcl` restated (safe/upto cut at the first arrival at
  `out`; `after`: the others' AtomicAt/LibOffAt, the workers' safety, KeepMine, `Gen.PoolOk`; ClosedPool gone;
  SiteIn hands on `PoolOk`). `Inv/Top.lean`: SiteData carries `cls`/`site`; `x64Rd`, `x64Own`, `x64Own_mine` (a
  lemma: no layout premise needed); `X64Inst` (the x86 instance's obligations) and `legal0` in SitePrem.

## Open

1. The X64 instance (`X64Inst`'s fields for the real sites): `Laws` for `X64.Ent.apply`/`Ent.Pass`; a concrete
   `Gen.Cls` (phases by pc and state) and `Gen.Site` from the layout and the claims; `Classified` (~20 cases beyond
   the five in `Classify.lean`); `freeSafe`, `dec`, `sleep`; `Claims` from `SitePrem.claimsRun`/`ClaimTrace` (not
   yet a field: `live_out`/`inv_upto` take it); progress at the invariant's states.
2. WINDOW itself (stated, not proved): what is left beyond the general half is x86's: `upto`'s and `after`'s
   AtomicAt/LibOffAt (per-step facts of the instance, with the invariant's frame), KeepMine's step clause, `atOut`'s
   `I`/`Waited`/`Post` from `pub_out` and the claims, `avoid`. DRAINENDS-CUT has no user yet.
3. BETWEEN (thread 0's between-dispatch stretches): waiting on BetweenFrame2's measurement; nothing built on it.
4. Premises at the recorded host (ProverAsm/P03, avoidLib by decide); the two-thread example on the repaired TLS.

## Measured

`Gen/`: 4,331 lines (3,031 after the own-bytes clause, 2,836 before it); `Win.lean` 192, `Live.lean` 391,
`LiveOut.lean` 718.
