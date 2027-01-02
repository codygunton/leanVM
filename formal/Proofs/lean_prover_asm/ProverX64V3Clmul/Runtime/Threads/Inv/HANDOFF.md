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
2. **Ghost claims (landed)**: `Gen.InvW S ls ms ps jc`: `ms i` the thread's actual state, `ls i` its protocol state
   (during a claim: the call state at `got c`, read as `(ps i).pre`), `ps i` its phase, `jc` the claims taken.
   A claim starts at the move from `got c` to no phase (`Gen.Claims.start`), its states are at no phase or at `take`
   (`noPh`), each move not back at `take` is a `CStep` keeping `Prog` (`step`), back at `take` gives `Keep C k s` and
   `Post c` (`done`); the claimer is settled there (`Gen.inv_settle`). `Prog c tb k s m` is per thread, `k` the call.
   Upto's frame `Fr C P tb p` = private bytes, and the claim's when the ghost phase `p` is one (`fr_window` chains
   the witnesses along the window, `Gen.inv_move_w`).
3. **The claims' form, approved (Main), not yet in Lean: `ClaimGo`** replaces `SeqOffLib.Claims`/`RunStepOff` in
   `SitePrem.claimsRun`, `claimsFenced` (`ClaimTrace`), `avoidClaims`. The old form is FALSE for every claim that
   calls `__tls_get_addr`, the allocator or `__cxa_thread_atexit_impl` (RunStepOff has no step there), so SitePrem
   was hollow for most sites. Design:
   - steps in a segment `ClaimStep lib exe rt Rd Wr st post := (¬ lib st.pc ∧ step1In ..) ∨ LeafCallIn rt Rd Wr ..
     (mem calls, calloc) ∨ OnceCallIn exe rt Rd Wr ..` (`Once::call` as one step, for TrampOk/Once sites);
   - segment ends = the Bridge's `SegEnd` (Machine.lean) verbatim, footprint `AllocRd S R W m bs`/`AllocWr S W m bs`
     of the held blocks `bs`: cut, atomic (AtomicAt on a shared word, `Sh`, `oR`, `oW`, `held` as SiteData fields per
     claim), `FreeIn`, `ReallocIn`, `RtCallIn` (tls, dtor with `LibAbort → stop`, posix_memalign, malloc, calloc),
     Once begin/end/done/wait. The continuation is `∃ bs', Held .. bs fr st st' bs' ∧ ClaimGo k bs' on' st'`
     (`Held`: bs' is bs minus the freed bytes plus `NewBlock`s). So sites 1 (racy atomic), 36 (Once cells), 47/48/50
     (TrampOk) fit WITHOUT changing the form again.
   - `ClaimGo lib rt S tb R W m oR oW held Sh stop End : Nat → List block → Option OnceRun → MachineState → Prop`
     as AllocGo (0: Eventually ClaimStep to `stop ∨ on = none ∧ End bs`; k+1: to `stop ∨ SegEnd .. G`).
     SiteData gets `N`, `End c m bs st`, `Sh`, `oR`, `oW`, `held`. `ClaimTrace`: consecutive states related by
     `∀ post, (ClaimStep .. ⊤ ⊤ ∨ RtCallIn .. ⊤ ⊤ ∨ FreeIn ∨ ReallocIn ∨ OnceBeginIn ∨ OnceDoneIn) s post → post s'`;
     `avoidClaims` as `∀ tr, ClaimTrace .. tr → ∀ s ∈ tr, s.pc ∉ A`.
   - Conversions (owed): ClaimRunIn (0 segments), ClaimRunTls (TlsGo), ClaimRunAlloc/ClaimRunSlots (AllocGo, with
     `LibOffInstr lib` for the ¬lib of instruction steps: `step1In` at a library place has no instruction),
     LocalJob rows (their AllocGo walks), and, OWED for later, sites 1 (grind_safe), 36 (ClaimRunOnce: OnceGo →
     SegEnd's Once cases), 47, 48, 50 (TrampOk), with SegEnd's atomic/Once cases in ClaimProg.
   - `ClaimProg c tb k l m := ∃ bs n on s, At (Rel c tb bs) ⟨l,tb,run⟩ m s ∧ ClaimGo-rest n bs on s`, `Qc k` from
     the call `k`'s RetOf. Needs a FOURTH ghost in `InvW`: `hs i` the held blocks, exclusive, off every other
     thread's writes, not the library's (AllocCalls' live blocks); `Fr` and `Claims.frame` over `Xc c ∪ pv tb ∪ hs`.
     Then the Lift side: `StepAt` for `RtCallIn`/`FreeIn`/`ReallocIn` from the library's contracts (as
     `stepAt_mem` for MemCalls).
   - Step (1) of Main's ask (confirm in Lean that the old claimsRun fails on one tls job) not done: by reading,
     at `__tls_get_addr@PLT` RunStepOff's step1In jumps into the library, where no RunStepOff step exists.
4. `claims_of` (ClaimRun.lean) is restated for the ghost fields (hstart, hcs, hsp, hwt, hph, hnq, hend, hpost) over
   the OLD ClaimProg; redo it over ClaimGo (3).
5. The ~20 easy `Classified` cases (Classify.lean has 5), `ownE`; the other fields; stage 4 (recorded-host
   premises; examples: Legal at `out` with two threads, AftSt; one claim example per kind: tls (RoundMsg or
   MleEvalPar), allocator (FillStrips or Tramp.Run), destructor (GatheredRun seg 1)).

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
| X64Inst.out, freeSafe, sleep; WinInst.dec (Dec and DecC), avoidC | owed by: the concrete Cls, the walks, the loops' bounds |
| WinInst.claims | reduced: `ClaimRun.claims_of` (proved, old ClaimProg) from its one-step hypotheses; to redo over ClaimGo (Open 3, 4) |
| WinInst.inv0, modes0 | owed by: `legal0`, `arrive`, `buf0`, `fenced`, the layout at S0 |
| WinInst.atom (reads, wr, others; creads, cwr, cothers in a claim) | owed by: the claims' footprints (ClaimGo), the walks |
| WinInst.libf (off, coff in a claim), lg0 | owed by: `Call.ok` along moves at phases, OwnApart, AllocCalls |
| WinInst.lgIdle | owed by: the concrete `Lg` (definitional: ok and NoOwn of `IdleW`) |
| WinInst.keepIdle | owed by: a free worker's calls (`alloc_keeps`, the pool's blocks live, futex and start calls) |
| WinInst.freeOff | owed by: the free phases' walks, `OwnApart`, NoOwn `IdleW`, `AllocCalls` (image) |
| WinInst.ro | owed by: the layout (`ThreadRo` off the pool's block); `x64Own`'s statics now leave out `ThreadRo` |
| Classified.ownE | owed by: the free phases' per-instruction cases (the join's `lock cmpxchg` on the entry word, futex calls) |
| `ThreadsAt`, `SpawnOk` | Window's own premises (used by `window_of`) |
| WinInst.safe | owed by: the walks and the claims' safety (hardest, second) |
| WinInst.outPh, atOut, avoid | owed by: the concrete Cls, `hsite`, `avoid*` |
| spawns keep `Call.ok` (Pool/Live `ok_run`'s `hsp`) | proved: `Window.spawn_ok` (from `SpawnOk`'s new clause) |
| `Call.ok` along the run | proved: `Window.ok_along` (from `Call.ok` at S0, via `lgIdle` at `lg0`) |
| WinConcl.after, the whole of WinConcl | proved: `After.win_after`, `After.window_of` |
| `Call.ok` at S0 | owed by: the library's state at the site's S0 |

## Measured

`Inv/`: 7,550 lines (ghost claims landed); `Upto.lean` about 290, `ClaimRun.lean` about 140.
