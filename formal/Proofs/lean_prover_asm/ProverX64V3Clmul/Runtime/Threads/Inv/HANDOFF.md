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
  `safe`, `upto`, `atOut`, `avoid`, `live` from `X64Inst` + `WinInst`; `spawn_ok`, `ok_along` (`Call.ok` along every
  run from `Call.ok` at its start: Pool/Live's `moves_lib` renamed `moves_keep`, so Pool/Live imports beside
  Pool/Mapped).
- `After.lean`: **WINDOW proved from the invariant**: `window_of` (WinConcl from `X64Inst`, `WinInst`, `ThreadsAt`,
  `SpawnOk`), its `after` by `win_after`: `AftSt` (pool legal, threads `0..T-1`, library owning no byte of `IdleW`,
  thread 0's buffer off gen/ent, no buffer on another's private byte, workers' TD) at the arrival at `out`
  (`aft_start`, from the invariant and `lgIdle`) and kept by each move while thread 0 keeps `Disc` (`aft_step0`:
  `Quiet` + F'; `aft_stepW`: classified, `keepIdle`; `aft_flush`); workers' atomicity across `out` (`pv_window`:
  `fr_window` then `aft_frame`; readers: `AtomFacts.others`, thread 0 by R'); KeepMine by `keep_step`
  (`Classified.own`, `ownE`). Also `win_keepRo`: BETWEEN's `keepE` (KeepOn of `IdleRo`: gen, entry word, `ThreadRo`)
  under `Disc n k`. No spawn after `out` is DERIVED there (threads `0..T-1` all present, `ThreadsAt` allows no other).
- `Shape.lean`: `Disc` has two more one-step conjuncts for thread 0 (Main's approval, the plan owner's split):
  `OwnKeptAt` (F': the library takes no byte of `IdleW`) and `ReadsOffAt` (R': reads off `WorkerW`, W1, and the
  library's bytes; it may read gen/entry, W2, and its own fields of the pool's block, 536..560, which are in no
  forbidden set). BETWEEN discharges them from `StepMine`.

- `Gen.Claims` takes `Lc`, the library's states in which the claims' calls hold (Main's ruling): `start`, `step`,
  `done` from `Lc g`; `keep` (each move at a phase keeps `Lc`); `Gen.lc_move`; `inv_move` takes `Lc S.lib`;
  `inv_upto`, `inv_reachPre`, `live_out` carry it. On x86 `Lc := Lg` (`WinInst`); `LibFacts` lost `move` (now
  `Claims.keep`), `lg_run` is gone (`win_invL`), `libOffAt_of`.
- `ClaimRun.lean`: `moves_end` (a move of a thread standing at a `StepAt` is an end of it, the view after it that
  end's memory: the Moves-level core of `Lift.can_step_grp`); `ClaimProg` (a claim's state: `At` a state of an
  `Eventually (StepA ..)` run within a rely); `prog_frame`, `prog_step`, `prog_done`; **`claims_of`**: `Gen.Claims`
  with `Prog := ClaimProg` from one-step instance facts (`htr`, `hrel`, `hpf`, `hkeep`, `hstart`, `hnq`, `hend`,
  `hpost`).

## Open

1. Every field below is one step from an invariant state (or a state fact at S0); none may stay a premise.
2. `WinInst.claims` = `claims_of`'s hypotheses for the concrete instance. Choose `Rel c tb` := agreement on
   `Xc c ∪ x64Pv tb` plus `Rd` (the GOT slots `GotSeen` reads: `P.rd := R ∨ Got`), `Fc`, `Wc c`, `Rdc` as
   `Site.site_claim` does with `relyC`, `Qc` the claim's end (`RetOf .. ∨ stop`). Left:
   - `hstart`: the got→claim move is the trampoline's call at `job.entry` from `ClaimPre`
     (`Site.claimPre` from the drain walk), then `eventually_runStepIn` + `Lift.eventually_rel` on `claimsRun`;
   - `hnq`, `hend`: the concrete `Gen.Cls` puts a thread in claim `c` exactly while its claim's run has not
     returned (the return address's place leaves the phase). Define `Cls.ph` accordingly (with `X64Inst.own`, `pv`);
   - `hpost`: `RetOf (SameOutside (eff c) ..)` at the end gives `PostC c` of every view agreeing on `Xc c`;
   - `hkeep`: `Lg := Call.ok ∧ NoOwn (IdleW L) ∧ ..` kept by the moves at phases (`ok_keep`, `alloc_keeps`).
   Then `WinInst.safe` at the claim phases from `StepA`'s existence (`Lift.can_step_buf2`, pattern of `step_upto3`).
3. The ~20 easy `Classified` cases (Classify.lean has 5), `ownE`; the other fields; stage 4 (recorded-host
   premises, the two-thread example).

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
| WinInst.claims | reduced: `ClaimRun.claims_of` (proved) from `hstart`, `hnq`, `hend`, `hpost`, `hrel`, `hkeep` (owed, see Open 2) |
| WinInst.inv0, modes0 | owed by: `legal0`, `arrive`, `buf0`, `fenced`, the layout at S0 |
| WinInst.atom (reads, wr, others) | owed by: the claims' footprints (`RunStepOff`), the walks |
| WinInst.libf, lg0 | owed by: `Call.ok` along moves at phases, OwnApart, AllocCalls |
| WinInst.lgIdle | owed by: the concrete `Lg` (definitional: ok and NoOwn of `IdleW`) |
| WinInst.keepIdle | owed by: a free worker's calls (`alloc_keeps`, the pool's blocks live, futex and start calls) |
| WinInst.freeOff | owed by: the free phases' walks, `OwnApart`, NoOwn `IdleW`, `AllocCalls` (image) |
| WinInst.ro | owed by: the layout (`ThreadRo` off the pool's block); `x64Own`'s statics must leave out `ThreadRo` (the GOT slots of `threadSyms` if `L.statics` holds them): narrow `x64Own` then |
| Classified.ownE | owed by: the free phases' per-instruction cases (the join's `lock cmpxchg` on the entry word, futex calls) |
| `ThreadsAt`, `SpawnOk` | Window's own premises (used by `window_of`) |
| WinInst.safe | owed by: the walks and the claims' safety (hardest, second) |
| WinInst.outPh, atOut, avoid | owed by: the concrete Cls, `hsite`, `avoid*` |
| spawns keep `Call.ok` (Pool/Live `ok_run`'s `hsp`) | proved: `Window.spawn_ok` (from `SpawnOk`'s new clause) |
| `Call.ok` along the run | proved: `Window.ok_along` (from `Call.ok` at S0, via `lgIdle` at `lg0`) |
| WinConcl.after, the whole of WinConcl | proved: `After.win_after`, `After.window_of` |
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

`Inv/`: about 6,900 lines; `Gen/` about 4,720, `Upto.lean` about 210, `Window.lean` 176, `After.lean` 677,
`ClaimRun.lean` 134.
