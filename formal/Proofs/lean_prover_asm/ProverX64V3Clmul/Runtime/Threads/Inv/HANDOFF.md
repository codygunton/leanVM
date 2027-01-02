# The pool's invariant route (Inv/): where it stands

Branch `prover-fv/worker/a/a-poolinv`. Top and shape (statements only): `Top.lean`, `Shape.lean`; x86's hardest
classification cases: `Classify.lean`; the toy instance: `Abs/Machine.lean`.

## Done (`Gen/`, no sorry; axioms propext, Classical.choice, Quot.sound)

The invariant on the run's own states of ANY `Arch` read through `Gen.Rd` (`Laws`), its steps classified
(`Gen.Classified`, `Gen.Ev` per protocol phase `Gen.Ph`), a site of T threads and n tasks (`Gen.Site`, `Site.Ok`),
the claims' sequential facts as `Gen.Claims` (`Prog c`, `Post c`).

- `Inv.lean`: `Inv` = threads at phases + `Pre` (before the publication) or `Pub` (ghost claim map, ghost joins `jc`,
  cap ≤ 3 per worker, counter room, `drawn`).
- `Keep.lean`, `inv_move`: every flush and every step but thread 0's from `out` keeps `Inv`.
- `Out.lean`: `inv_upto` (the invariant along a run up to thread 0's first arrival at `out`); `pub_out` (at `out`:
  `Legal`, `exited` = joins, the entry word closed, every claim's `Post` on thread 0's view); `inv_start` (`Legal` +
  thread 0 before its first store → `Inv`, `V` its view); `legal_step` (from `Legal` a worker's move keeps `Legal`
  and every tracked byte); `refused_writes_output`.

## Open

1. `Legal` is relative to one site's tracked bytes (`Off P.Trk` of the buffers). Composing a second call (Cody:
   the end state IS the next start premise) needs the workers' buffered bytes off EVERY site's tracked bytes: the
   classification must say what a free worker writes (its own bytes), not only "no tracked byte". Decide: add
   `Own` to `Gen.Cls`/`Ev`'s free phases, or a layout premise.
2. The X64 instance: `Laws` for `X64.Ent.apply`/`Ent.Pass`; `Classified` for `X64.arch` (~20 cases beyond the five
   in `Classify.lean`); `Claims` from `SitePrem.claimsRun`/`ClaimTrace`; `Site.Ok` from the layout (room, T, G0).
3. WINDOW from these: `safe` (progress), `upto` (Atomic/LibOff: facts of x86 steps, not of the invariant), `live`
   (Run.Fair), `after` with Cody's answer (trap (b): RUN takes `afterRet_at`; the end carries `Legal`).
4. Trap (a) (BETWEEN's RunsMine): waiting on BetweenPrice.
5. Premises at the recorded host (ProverAsm/P03, avoidLib by decide); the two-thread example on the repaired TLS.

## Measured

`Gen/`: 2,836 lines (limit 2,000 for stage 1: over, reported).
