# The pool's invariant route (Inv/): where it stands

Branch `prover-fv/worker/a/a-poolinv`. Top and shape (statements only): `Top.lean`, `Shape.lean`; x86's hardest
classification cases: `Classify.lean`; the toy instance: `Abs/Machine.lean`; WINDOW from the invariant: `Upto.lean`,
`Window.lean`.

## Done (no sorry; axioms propext, Classical.choice, Quot.sound)

`Gen/` (any `Arch` read through `Gen.Rd`, `Laws`; steps classified, `Gen.Classified`; site `Gen.Site`, `Site.Ok`;
claims' sequential facts `Gen.Claims`):

- `Inv.lean`: `Inv` = threads at phases + `Pre` or `Pub` + `OwnBuf` + `Priv` (the threads' private bytes
  `Cls.pv tb`: distinct pointers, no buffer on another thread's private byte, TD on its own). `tbOf S i`.
- `Keep.lean`: `inv_move` (every flush, every step but thread 0's from `out`); `priv_sd`, `priv_flush`.
- `Out.lean`: `inv_upto`, `inv_out`/`pub_out`, `inv_start` (now also asks `Priv`), `legal_step`, `legal_next`.
- `Win.lean`: `inv_reachPre`, `PoolOk`, `inv_poolOk`, `pool_move`, `pool_run`, `pool_safe`, `pool_keep`.
- `Live.lean`, `LiveOut.lean`: `live_out`.
- `Frame.lean`: `Touch`, `ev_trk`, `step_keep`, `flush_keep`: at an invariant state another thread's step or any
  flush leaves a thread's view of its private bytes and, in claim `c`, of `Xc c`.
- `Claims.frame` is over `Xc c` AND the claimer's `pv tb` (`Prog c tb`): a claim may use its stack; `start` gives
  `Prog` of the view after the claim's first step.

x86 side:

- `Top.lean`: `x64Pv` (a thread's TLS block, errno word, stack in `L`), `X64Inst.pv`.
- `Upto.lean`: `Fr`, `fr_move`, `fr_window`, `st_window`, `AtomFacts`, `atomicAt_upto`; `LibFacts`, `step_lib`,
  `lg_run`, `libOffAt_upto`.
- `Window.lean`: `WinInst`; `win_inv`, `win_safe`, `win_upto`, `win_atOut`, `win_avoid`, `win_live`: WinConcl's
  `safe`, `upto`, `atOut`, `avoid`, `live` from `X64Inst` + `WinInst`.

## Open

1. WinConcl's `after` (not proved). Its `NoOwn Call (Mine L (Held ..)) ..` conjunct is dropped (Main's ruling): RUN
   discharges it from BetweenStep's stretch (RunsMine's heldStep), as its docstring says. Left: others'
   AtomicAt/LibOffAt after `out`, workers' safety (`Gen.pool_safe`), KeepMine (`Gen.pool_keep` + the mover's step:
   needs `Classified` to cover a free worker's step on memory too: entries on `own tb` or the entry word), `PoolOk`
   (`Gen.pool_run`, bounded to `k`). All need the library to own no byte of the generation and `Pool::entry` after
   each of thread 0's steps (Disc's `Quiet` exempts bytes the library owns after): the pool's block live across
   thread 0's calls after `out` is BETWEEN's ground too (Pool/Live `block_run` asks that no thread frees it).
   `Call.ok` along the run: `SpawnOk` now says a spawn keeps it (trusted, read and approved), so `Window.spawn_ok` with
   `Pool.ok_run` proves it from `Call.ok` at S0 (Pool/Live clashes with Pool/Mapped's `moves_lib` on import) (a premise, owed at S0). The pool's bytes not the library's: to be
   derived from AllocCalls/PoolLive, not assumed. What rests on live blocks relies on NO SPAWN AFTER THE POOL'S
   SETUP (named in `SpawnOk`'s docstring; `SpawnOk` has no `LiveKept`): name it wherever the route uses it.
2. Every field below is one step from an invariant state (or a state fact at S0); none may stay a premise.
3. Stage 4: recorded-host premises; the two-thread example.

## The instance's fields (X64Inst, WinInst): status

Hardest first (pick): `WinInst.claims` and `WinInst.safe` at the claim phases: they tie the claims' sequential
confined runs (`SitePrem.claimsRun`, `SeqOffLib.Claims`, `ClaimTrace`) to the invariant's per-step `Prog c tb` with
the frame over `Xc c ∪ pv tb`, and fix what the concrete `Gen.Cls` must record of a claim's state; the ~20
`Classified.ev` cases follow that choice.

| field | status |
| --- | --- |
| X64Inst.laws | owed by: `Ent.apply`/`Ent.Pass` vs `x64Rd` (site-free) |
| X64Inst.own, pv | owed by: the concrete `Gen.Cls` (definitional) |
| X64Inst.T, words | owed by: the concrete `Gen.Site` from the layout |
| X64Inst.ok | owed by: `Site.Ok` from the layout and the claims' bytes |
| X64Inst.cls (ev, own, now, spawn, wr, nowPv, td) | owed by: the per-instruction cases (Classify.lean has 5) |
| X64Inst.out, freeSafe, dec, sleep | owed by: the concrete Cls, the walks, the loops' bounds |
| WinInst.claims | owed by: `claimsRun`/`ClaimTrace` (hardest, first) |
| WinInst.inv0, modes0 | owed by: `legal0`, `arrive`, `buf0`, `fenced`, the layout at S0 |
| WinInst.atom (reads, wr, others) | owed by: the claims' footprints (`RunStepOff`), the walks |
| WinInst.libf, lg0 | owed by: `Call.ok` along moves at phases, OwnApart, AllocCalls |
| WinInst.safe | owed by: the walks and the claims' safety (hardest, second) |
| WinInst.outPh, atOut, avoid | owed by: the concrete Cls, `hsite`, `avoid*` |
| spawns keep `Call.ok` (Pool/Live `ok_run`'s `hsp`) | proved: `Window.spawn_ok` (from `SpawnOk`'s new clause) |
| `Call.ok` at S0 | owed by: the library's state at the site's S0 |

## Next: `WinInst.claims` (design, not started in Lean)

- The claims' sequential facts are `SitePrem.claimsRun`'s `SeqOffLib.Claims`: from `ClaimPre` at `⟨m, job.entry⟩`,
  `Eventually (RunStepOff lib Host.exe rt.loose Rd Wr) End` with `Rd = R ∨ W c ∨ scratchRet m S`, `Wr = W c ∨
  scratchRet m S`. Their END is of the whole memory (`SameOutside (eff c m.dmem) m'.dmem (scratch m S)`), so
  `Prog` cannot be "a state of that run": other threads change bytes outside the claim's footprint meanwhile.
- Take the frame-stable form the window route already builds: `eventually_runStepIn` (Site/MemCall) with
  `Lift.eventually_rel` turns the run into `Eventually (StepA lib Call Spawn tb F W Rd Rel Lg) Q` for a rely `Rel`
  (`Site.site_claim` does it with drain's `relyC`). With `Rel := agreement on Rd ∪ Wr` (the claim's bytes `Xc c`,
  here `P.rd := R` and `P.wr c := W c`, and the claimer's stack, inside `x64Pv`), set
  `Prog c tb l m := ∃ s, At Rel ⟨l, tb, .run⟩ m s ∧ Eventually (StepA ..) Q s`: `Claims.frame` is `At.move`;
  `step` is `StepAt`'s `EndIn`; `done` is `Q` at the return, with `Post c` the claim's effect on `W c` only.
- Two gaps to close first: (1) `StepA` asks the library's state in a set `Lg` at each call; `Gen.Claims.step`
  quantifies over every library state. Either `Gen.Claims` takes `Lg` and `Gen.Inv` is used only with
  `S.lib ∈ Lg` (threaded from `LibFacts`' `lg_run`), or `Prog`'s calls are by `MemCalls` contracts that hold from
  every state (check `MemCalls`). (2) `P.rd` must hold every byte the claims read that no thread writes (the GOT
  slots `GotSeen` reads): `P.rd := R ∨ Got`.
- `WinInst.safe` at the claim phases then comes from `StepA`'s step existence (`can_step_buf2` in Atom.lean's
  `step_upto3` shows the pattern).

## Measured

`Inv/`: 6,028 lines; `Gen/` 4,689 (`Frame.lean` 199), `Upto.lean` 233, `Window.lean` 138.
