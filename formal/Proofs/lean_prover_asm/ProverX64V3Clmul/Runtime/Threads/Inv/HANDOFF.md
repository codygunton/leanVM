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

## Open

1. The X64 instance: `Laws` for `X64.Ent.apply`/`Ent.Pass`; `Classified` for `X64.arch` (~20 cases beyond the five
   in `Classify.lean`); `Claims` from `SitePrem.claimsRun`/`ClaimTrace`; `Site.Ok` from the layout (room, T, G0).
2. WINDOW from these: `safe` (progress), `upto` (Atomic/LibOff: facts of x86 steps, not of the invariant), `live`
   (Run.Fair), `after` with Cody's answer (trap (b): RUN takes `afterRet_at`; the end carries `Legal`).
3. BETWEEN (thread 0's between-dispatch stretches): waiting on BetweenFrame2's measurement; nothing built on it.
4. Premises at the recorded host (ProverAsm/P03, avoidLib by decide); the two-thread example on the repaired TLS.

## Measured

`Gen/`: 3,031 lines after the own-bytes clause (2,836 before it).
