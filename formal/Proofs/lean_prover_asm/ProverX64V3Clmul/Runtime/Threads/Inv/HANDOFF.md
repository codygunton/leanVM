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
  `Quiet` + F'; `aft_stepW`: classified, `HeldCls.lo`; `aft_flush`); workers' atomicity across `out` (`pv_window`:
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
3. **`ClaimGo` landed (192d37fba8, `ClaimGo.lean`)**, in the form Main approved last: segment ends `ClaimCall` =
   `AllocCall`'s (cut, tls, malloc, calloc, memalign, free, realloc: `HeapCall` + `CallBack`, NO runtime state) +
   `dtor` + `atomic` (SegEnd's case verbatim) + `onceBegin/End/Done/Wait` (SegEnd's four Once cases verbatim), the
   open `Once` run ClaimGo's index. NOT SegEnd's `RtCallIn`/`FreeIn`/`ReallocIn`: they ask `RtPre rt S σ m` (the
   runtime's state in the claim's memory), which no claim's sequential proof has and the thread model does not use.
   Proved: `runStepOff_none`, `eventually_off_lib` (why the old form was hollow), `claimGo_of_in`, `claimGo_of_tls`
   (read set `R ∨ Num ∨ J`), `claimGo_of_allocGo` (ClaimRunAlloc, ClaimRunSlots, rows' AllocGo walks), all via
   `TextOk` (`step_lib_stays`). SitePrem: `claimsRun` over `ClaimsGo`, `claimsFenced`/`avoidClaims` over the new
   `ClaimTrace`, `hT : TextOk lib` (hlibI dropped). SiteData: `N End CR CW Pre oR oW held Sh`. OWED: conversions for
   sites 1, 36, 47, 48, 50 and the NTT rows with `dtor` (GatheredRun seg 1: its walk is not AllocGo); the three
   examples; a SitePrem field relating `End` to `eff`/`Post` (hpost).
   The text below is the earlier plan, kept for the reasoning; where it says SegEnd's call forms, read ClaimCall.
   **Earlier plan: `ClaimGo`** replaces `SeqOffLib.Claims`/`RunStepOff` in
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
4. (Done: the old-form `claims_of` is gone; `claimsB_of` is the one reduction, Open 4b.)
4a. **The held-bytes ghost `Hb` (landed).** `Gen` parameter `Lo : G → BitVec 64 → Prop` (the library's bytes; x86
   `Call.own`); `InvW .. Hb Lo ..` adds `HeldOk` (`Inv.lean`): held sets apart; off `Trk`, every `pv`, every `own` and
   the new `Cls.ro` (the read-only bytes any thread may read); off `Lo S.lib`; no other buffer names one; each
   thread's groups `TD` on its held bytes and the library's; `run` (a thread not running is at a futex wait).
   - `Held.lean`: `held_flush`, `run_step`, `held_phase` (`HeldCls`), `held_claim` (`HStep`), `HeldOk.hok`,
     `phase_names`, `claim_names`; `Keep.lean` `others_free_apart` (for AltLib2: a move of thread `i ≠ k` gives back to
     the library no byte `k` holds).
   - `Claims.step` returns `CStep`, `Lc g'`, the next phase (none or `take`) and, when the held bytes are `HOk`
     before, `H'` with `Prog .. H'` and `HStep`. `HStep` asks a newly held byte to come from a non-direct step that
     is not a futex wake and `gives` every entry of it; G2's `gives` (698f68883a) holds back every entry of another
     thread, so no streaming gap is left and `claimsFreeFenced` is dropped (the plan owner's G2).
   - The three gaps: (1) `step_shape_lib` returns `Step.exec`'s guard and the library's state; (2) a claimer is never
     woken (`HeldOk.run` + `Claims.wait`), in `inv_cstep`; (3) closed by G2.
   - Upper layers: `Frame` (`step_keep`/`flush_keep` give `Agree (Hb j)`), `Upto` (`Fr` has the held bytes;
     `AtomFacts` now bound a step's reads by `Trk ∨ pv ∨ own ∨ ro` at a phase and `∨ H` in a claim, so no thread reads
     another's held block), `Window`/`After` (`X64Inst.held : HeldCls`), `ClaimRun.claims_of` (old form: runs that take
     no block, `hhs`).
   - `Gen.others_keep_live` (Keep.lean, landed): another thread's move keeps every live block `Bk g q n` of which
     thread `k` holds the first byte live, with its size; on the NEW instance field `Gen.LiveCls A C Prog Lc Bk`
     (Site.lean: a move at a phase keeps every live block; a claimer's move keeps those whose first byte it does not
     hold). On x86 (`Bk :=` AllocCalls' `B`, `Lc := Lg`) it is owed by `AllocCallIn`'s `others` and the other calls'
     `LiveKept`; not in `X64Inst`/`WinInst` yet. AltLib3 told.
   - `inv_start` asks two S0 facts more: `TD` on the library's bytes in each group, and `run`.
4b. **Step 2 (in progress, 75393f9518 and after).** Landed:
   - `ClaimGo`'s `short` (lane B's DrainStop, run-specific): `ClaimGo .. short stop ..`, `stop : Prop → state → Prop`;
     `ClaimCall.alloc`'s continuation is `(NullAt st st' → short) → G`, `NullAt` a return (RSP + 8, so no `pause`)
     from malloc/calloc/realloc with RAX 0 or posix_memalign with EAX ≠ 0; `dtor.abort : LibAbort → short → stop`;
     `ClaimsGo` is `∀ short`; `SitePrem.claimsRun` passes `fun _ ↦ d.stop` until DrainStop lands (then `d.stop`
     takes `short`). Conversions (`claimGo_of_in/tls/allocGo`) hold for every `short`.
   - `ClaimCallStep.lean`: `claimSteps_stepA` (a segment is a `StepA` run within a rely: instructions, memory calls;
     `hleaf` (calloc as a leaf) and `honce` (`Once::call`) owed); `callBack_of`; `moves_tls`, `moves_malloc`,
     `moves_dtor`: the call as a MOVE of the thread model from a view agreeing with the walk's state on `AllocRd`
     ends at the thread's own state where `AllocCall`'s `back` applies (CallBack, NewBlock or null; EAX 0 or
     LibAbort); `go_malloc` applies `back` with `short` asked only at a null answer. Named premises: `hnot` (no
     library state in order owns a claim byte), `herr`/`hgot` (errno word, GOT), `hhole` (the view maps no hole byte),
     `hsz` (a handed block ends below `2^64`: since the merge of main `Handed` gives `n < 2^56`, `p ≠ 0` and
     `NoWrap` (an end at most `2^64`); the strict end comes with HANDED-END, Main's next trusted landing: keep `hsz`
     named until then), `malloc ≠ posix_memalign` labels.
   - `ClaimRun.lean`: **`claimsB_of`**: `Gen.Claims` with `Prog c tb k l m H := ∃ bs, InWords bs ⊆ H ∧ ClaimProg ..
     bs` (data and rely per held blocks), a segment's move by `prog_step` (`hseg`: held bytes kept), a call's move
     resetting the run's state to the thread's own (`hcallRun`: the next segment's run; `hcallH`: the held bytes),
     `hpost` at `take` only.
   Findings that shape the rest:
   - (Corrected, PoolInv16.) The claims' calls go through `Moves` (the `moves_*` lemmas). Progress does NOT come from
     the invariant: a buffer CAN name a library byte (a claim that wrote its block and freed it keeps its entries),
     so `gives` can hold back an end that takes that block. It comes from an end that takes no byte: every
     allocation may fail, and its null return at the library's state unchanged is an allowed end (`ClaimSafe`:
     `alloc_end0`, `alloc_end12`; `free` and `__cxa_thread_atexit_impl` keep every library byte). So `StepAt`'s
     library clause does fit the allocator (for `hleaf`'s `calloc`, with that end).
   - A call's end must reset the sequential state to the thread's own (`claimsB_of`): a rely-related end loses the
     new block's bytes (`NewBlock` asks them mapped, calloc/realloc their contents).
   - `Gen.Claims.start` gives `Prog .. H` for EVERY `H`: so `Prog` can only ask `InWords bs ⊆ H` (not `=`).
   - `ClaimsGo`'s `End` is the claim's RETURN to the trampoline; `Prog` must go on to `take` (the trampoline's return
     and `drain`'s steps back to `take`): an `End → Eventually StepA .. Qtake` tail is owed (as the old `Qc`).
   **The flag (landed, PoolInv9).** `Gen.Cls.nul s l` (a move refused the thread's request; x86: `NullAt` or the
   dtor's `LibAbort`); `Prog`'s last argument `fl : Prop`; `InvW .. Hb fl ..` (ghost, `False` at `inv_start`);
   `Claims.mono` (Prog grows with the flag), `Claims.start` for every `fl`, `Claims.step` gives `Prog .. (fl ∨ C.nul s
   l)`; `inv_move_w` returns `InvK .. (NulMove C S S' i)`: the new flag implies the old or thread `i`'s refused move
   (the pin, for DrainStop's `short → Host.refuses`). `Gen.HStep.union`. On x86 `claimsB_of` now proves
   `Gen.Claims .. (ProgF ..)`: `ProgF c tb k l m H fl := ProgS .. True .. ∧ (¬ fl → ProgS .. False ..)`, `ProgS` the
   old `∃ bs, InWords bs ⊆ H ∧ ClaimProg .. (Qc .. short bs)`; every one-step hypothesis takes `short`, `hcallRun`
   gets `C.nul s l → short`; at a step the two runs' held bytes are joined. So a stop in the true run is `stop True`
   with the flag up, in the false run `stop False`: `stop short` with `short → fl` either way.
   **Glue (landed):** `moves_calloc`/`go_calloc`, `moves_memalign`/`go_memalign` (the block not at `0`: `Handed`
   since the merge), `callBack_of` over any named writes (`Wn`, `X`). Since the merge `AllocCall`'s null arms carry
   `Host.refuses`, so `go_malloc`/`go_calloc`/`go_memalign` take `href` (null → `Host.refuses`) beside `hshort`. At
   `Host.because short` it is `hshort` by `rfl` (`refuses := short`). Tying it takes more than one step:
   `ClaimCall.alloc` at `@AllocCall (Host.because short)`, and the AllocGo conversions (`claimGo_of_allocGo`) from
   walks at that host (lane B's `EachCause`). Both are owed.
   `WinInst` has the field `live : Gen.LiveCls A x64Rd C Prog Lg Bk` (new parameter `Bk`, the allocator's `B`), owed: not
   one step (every library call at a phase: `AllocCallIn.others`, `LiveKept`, the futex and start calls).
   Next: `moves_free`/`moves_realloc` (need premises: the freed block live, `B g b.1 b.2`, from `others_keep_live`;
   the held blocks apart, for `CallBack .. (bs.erase b)`); the PLT jump before `moves_tls`; a stop state has no move
   (`abort`'s contract) for `hcallRun` at `stop short`; the `End → take` tail; the concrete `Qc`/`Rel` and the claim
   numbering (`Gen.Site`'s `c` vs `Claim`), then `hcallRun`/`hcallH` per `ClaimCall` case, `hpost`, and
   `WinInst.claims := claimsB_of ..`.
   Lane B (DRAIN-CAUSE, `DrainStop`): Main approved the ghost FLAG (`WinInst.claims` is fixed before the run, so a
   run-defined `short` would make it depend on the run).
4c. **The third class: shared words. SAFETY LANDED (6139131e56, PoolInv10); site 36's example landed (3e009d26c3);
   LIVENESS LANDED (fb4f0271c2, 37f889d1ae, +783 lines, PoolInv11); the trusted wake-count change it needs LANDED
   (d4d149b5d9).** Liveness: `Gen/LiveSh.lean` (`live_out`, `sleeper_wakes`, `no_new_sleep`, `word_done`),
   `RunOk` in `HeldOk`, `Held.pend_step` (THE one lemma) with `wake_all` (the `Once` words, count `i32::MAX`) and
   `wake_single`/`pend_one` (the pool's parker words: one sleeper, the owner; count `1`, by decide at every wake loop
   of the pin: `Disp.eoW_count`, `XWake.xwakeW_count`, `SkipSite.skipW_count`). Owed: `WinInst.woke` (a woken thread
   returns from its wait); the pool instance's `hw` (a parker word leaves `-1` only by the dispatcher's xchg, which
   then owes the wake) and `hone` (only the owner parks on its word) from the concrete Cls.
   Landed, Gen: `ShW` (word bytes `b`, value `v`, protocol `mv` and its closure `Rl`, `inc`, `done`, guarded static
   bytes `g`, published bytes `pub` read off memory), `Site.ns`/`Site.sh`; `ShOk R C P` (static: `v`/`pub` read their
   own bytes, monotone protocol, words/guarded bytes off Trk/pv/own/ro, apart) as `Claims.sh`; pure sites: `ns := 0`,
   every clause vacuous. Guarded bytes ARE held bytes: `HStep` (now with the view `m`) newly holds `g k` only by the
   locked step leaving `inc`, names a word byte only by a locked step, moves each word along `Rl`; the completing step
   is locked and lets go of `pub k`. `HeldOk.sw/inc/done`: those bytes are `Free`. `Claims.frame` takes `ShR` (words
   moved by `Rl`; what a complete word published kept); `PvK` (now `PvK0.withSh`) carries it; `held_flush/phase/claim`
   return `ShR` of memory and the mover's own (`sd_shr`); `shr_view`, `pub_view` (a published byte reads alike in
   every view; with the locked completion and `ShR`: read after COMPLETE = the winner's value). `inv_start` asks the
   three S0 facts. x86: `OnceShared.lean`: `onceW O`, `once_shOk` (from `OnceCell.Ok.read`), `once_rely_run`
   (= `onceWaiterResumes`' word premise), `once_rely_done` (= `dlogOnceAcquire`'s view premise). Owed for the
   example: the begin/queue/xchg steps as `HStep` moves (needs the concrete Cls).
   **FOUND FALSE (told Main):** the trusted `Step.wake` woke a nonempty SUBSET of the sleepers, so with two Once
   waiters asleep the second may sleep for ever after COMPLETE (std does one futex_wake_all). Fixed, reader's read 41
   OK, committed alone as d4d149b5d9 (goes with Inv/ after the rebuild, on Cody's list) (Run.lean `Arch.wake` with a
   count, `Step.wake`'s count form, `wake_one`,
   `mem_of_nodup_lt`; X64's count = RCX low 32 bits, signed; `OnceCallWalk.wake_count` (RCX = i32::MAX by decide);
   Check's `wake_only`/`wake_not_lost` for every sleeper, `wake_one_strands` keeps the old failure; notes K1 (RCX 0
   no wake in the model) and K2 (the 137 wait's bitset not in the wait shape: no proof may rest on "a 137 wait
   sleeps until woken" until it is)).
   Liveness plan (plan owner: the FULL form, one lemma for the Once's and the pool's sleepers): `Cls.pw` (a state owes
   a wake on an address); `ShW.fa` (the futex address), `ShW.q` (values one sleeps on: QUEUED, running by `ShOk`);
   `Claims.word` (`A.word m fa = v`); `Claims.wait` → waits only on a word's `fa` at a `q` value, holding no guarded
   byte, owing no wake; Claims facts for `pw`: set by the move that leaves a `q` value, kept until a wake of count
   ≥ T on it, none at `take` and at phases; `DecC` escapes only for a non-holder without `pw` while some word runs;
   HeldOk/Pub: a running word's guarded bytes are held by a thread at no phase (`Claims.done`: none held at `take`),
   and the one lemma "a sleeper on a word that left the slept-on value has a wake pending, by the mover" (kept by
   every step kind, as `run_step`; wakes by `wake_only`'s count form). Then: (B) a running word completes (the
   winner never waits, its rho measure falls: `reach`); (A') from some K no word runs (monotone, finitely many);
   (D) then every pending wake is done and no thread sleeps on a word; every woken thread resumes, so `Modes`
   holds from some K''; `reach` from `n` (its hypotheses from `n` on), `step_mv` for a wait whose word moved,
   `rho*_claim` with no escape when no word runs; `reach_wait`/`all_free`/`live_out` on the run from K''.
   Earlier text, for the reasoning. Finding
   (PoolInv9): as Gen stands, `hrel`/`Claims.frame`/`AtomFacts.cothers` are FALSE for the claims of sites 1, 36,
   47, 48, 50: `Gen.Site` has only `rd` (constant: `Pub.rd`) and `wr c` (one claim's, disjoint, read by no other
   claim); a `Once` word is written by whichever claim wins and read by the others. Second finding: a `Once` waiter
   futex-waits, so `Claims.wait`, `HeldOk.run`, `inv_cstep`'s "a claimer is never woken" and `DecC` in `live_out` are
   false for those claims too. Pure sites are unaffected (empty class).
   Shape (plan owner): a shared WORD with a protocol (its states, the allowed move relation, monotone: `Once`
   INCOMPLETE/RUNNING/QUEUED/COMPLETE, the racy atomic's own), written only by locked steps, read by aligned loads;
   plus the BYTES it guards, owned by the winner while RUNNING (as held bytes: `Hb`), read-only for all after
   COMPLETE. A claim's rely: agreement on its bytes AND each shared word moved by the relation's closure. One lemma:
   loads see only their own buffer and a locked write drains it, so a guarded byte read after COMPLETE is the
   winner's value. ONE form for this and C12.15's `SharedOnce` (`onceWaiterWaits`/`onceWaiterResumes` on a-thstart
   ask exactly this rely: "the others write the word only INCOMPLETE → RUNNING, RUNNING → COMPLETE, and its waiter
   bit"); look at the start's `Once` (`Start/OnceSegs.lean`, agent ThreadStart39) first. Plan in Gen:
   `Site.sw k` (index set), `sword k`, `smv k : Nat → Nat → Prop`, `sdone k`, `sg k` (guarded bytes); `Ok`: words
   apart from `rd`, `wr`, the pool's words; `Trk` gains them; `Pub` gains a clause per word (value reached from its
   initial one by `smv*`; guarded bytes held by the RUNNING winner or agreeing with the published value after
   COMPLETE); `CStep` lets a claim write a shared word by a locked step along `smv`; `Claims.frame` takes the
   word's `smv*` and the guarded bytes' agreement when COMPLETE; `Claims.wait` becomes "waits only on a shared
   word not COMPLETE" with `HeldOk.run` and the wake of `inv_cstep` adjusted; `DecC` falls except at a wait, whose
   end is the winner's COMPLETE (FairWorkers). Estimate: safety ~250 lines, liveness ~200-400. First example:
   site 36 with two claims on one `Once`.
4d. **S2 (landed, ebe594c08d): the idle facts in `WinConcl`.** `Top.IdleAt` (TlsScratch, PoolLive, StartReady,
   WorkerIdsSet, the started workers' parker words mapped) at each moment before `out` (`WinConcl.idle`) and with
   `PoolOk` after it (`WinConcl.after`); `SiteIn` hands it on; `SitePrem.idle0` at S0. Owed: `After.IdleInst` (one
   step, before `out` from `InvW`, after from `AftSt`); the hand-over's link of one site's σ/lines to the next
   site's is the between-dispatch part's (the seam route's `one_run`): an owed hypothesis of `SiteIn`. The new
   DrainSpecMachine will take the facts from `WinConcl`; `ClosedPool` is on no pushed branch.
4e. **ProgF (landed, ebe594c08d).** `ProgS` records that a guarded byte of word `j` in `H` is held only while the
   claim's state runs `j` (`Ow`); `Claims.wait`/`fin` are proved for every held set. Owed instance facts: `hOwW`,
   `hOwT`, `hOwSeg`, `hcallH`'s `Ow`.
4g. **PoolInv12.** Merged a-startslot 187d1c5d56: `start_arrive`, `arrive_endStop`, `start_entries` over own ∪ box24 ∪
   tp8, `Examples/StartTwo.lean`. Landed (d678d361e2):
   - Finding (d2) CUT: `x64Own`'s array disjunct is the worker's own slot (slot `i` for thread `i`, as Site0's
     `onceAddr wp i`); its statics leave out `Start.StartImage`, `p + poolWorkers` (16) and the array besides
     `ThreadRo`. No trusted change.
   - `RunOk.wt` carries an empty buffer for a thread that is not running (`run_step`, `RunOk.same`).
   - `Woke.resume_of`: `WinInst.woke`'s one step. Owed: at a woken thread's state, the wait at `syscall` with
     `FutexWaitPre` on its view and `Call.call` with no post (the contract's premises kept while it sleeps).
   - `Fields.ro_of`: `WinInst.ro` from `PoolThere.ro` and the layout premise `hreg` (a worker's record, TLS, errno,
     stack off `ThreadRo`).
   **FOUND FALSE (told Main):** `Classified.ev`'s `Keep` at the joined phases. `drain` overwrites R13, where the loop
   keeps the remembered generation (Drain/Steps: R13 = vtable at 20), and `Classified` quantifies over every view `m`,
   so no state-only `C.rem` works. The same root cause blocks the loop's other registers across `drain` (RBX, RBP,
   R14 restored from drain's frame, Drain/Run `Inv.saves`) and the park path's frame words (sp+16, sp+56, sp+64).
   **THE UNIFORM FIX (landed, the plan owner's ruling):** `Cls.sm` (the state's own copy of memory; x86
   `l.data.dmem.get?`), `SmAg R C tb m s` (the view `m` agrees with it on `pv tb`), ONE clause `Priv.sm` (each
   thread's VIEW agrees with its state's copy on its private bytes), kept by `Classified.smv` (a move leaves the copy as
   the view it wrote: a new one-step field, owed on x86 from `stepS`/`Changed` and `LibEntries`). `Classified`'s `ev`,
   `own`, `ownE`, `wr`, `td` and `HeldCls`'s `wr`, `lo`, `held` speak only of memories with `SmAg`. After `out` the
   pool's legal state carries the workers' part (`Gen.PrivW`, in `PoolOk A R C P S`; `privW_sd`, `privW_flush`,
   `privW_other`; `pool_move`'s new premise `hqv`: thread 0 keeps the workers' private bytes in memory, given on x86
   by `Disc` through `IdleW`). So x86 `C.rem` may read drain's saved R13 and `C.ph` the loop's frame words and
   restored RBX/RBP/R14. Checks: `x64Pv` is the whole TLS block, errno and stack; no move of another thread writes them
   (`Classified.wr`, claims' `CStep`), no spawn happens inside the invariant (a born thread's stack is item 1's
   slot); the clause is on the view, so buffered and streaming stores are in it. `Fields.claim_off_drainFrame`: a
   claim's writes (`W`, `scratchRet` below its call) miss `drain`'s 88-byte frame (for `hpost`'s `Keep`). `Dec`,
   `Claims.keep`, `LiveCls.ph`, `WinInst.freeOff` now also take `SmAg`/`RoAg` (PoolInv18, review U2/U3);
   `keepIdle`/`keepArr` are gone (N1: `HeldCls.lo`).
   `ClaimRun.prog_enabled`: `WinInst.safe` at the claim phases inside a segment (a claimer running with an empty
   buffer steps, `Lift.can_step_grp`, or stands at its segment's end). Owed there: a move at each `ClaimCall` end
   (the call's contract), the `End → take` tail, a stop as an end of the process (`SitePrem.noPanic`, on the view).
   Not done: one `Classified` case per kind (needs the concrete x86 `C.ph` at the loop's PCs; with `Cls.sm` it may
   read the frame; the load at 63: `Spans.stepS_of_step1Acc` with `Pool.word_load` gives its `stepS`, as `store_stepS` does for `store0_moves`); item 3's
   `hw`/`hone` (the wake loops' PC ranges for `pw`), `Ow`'s facts, `IdleInst`.
   Item 1 (start ghost): the plan owner's ruling is ONE induction `∀ r k, InvR r k` on runs from S0, the state
   invariant a corollary by `Reach ↔ a run from S0`, and `thr_cases`' third arm once. Limit 700 lines. Not started.
4f. **The start slot (ThreadStart41/42, a-startslot 0204104862, merged).** `Classified.ev`/`own` at `.start` FOUND
   FALSE for every m (told Main). Agreed: relational `Kp`/`Kl`, prefix-form `StartSlot` joined with the invariant by
   induction on time; a ghost `sg` with one `St` clause at `.start`; `.start` ghost as a claim is (`InvW` exempts it
   from `ph`/`wk`/`ms = ls`); x86 C's one field (c1) at the loop's first generation load; the F-union for the start's
   buffer (own ∪ box24 ∪ tp8). Finding (d2): `x64Own`'s array disjunct covers EVERY worker's record: cut it to the
   worker's own slot (and keep `p + poolWorkers` out of its statics disjunct if `L.statics` can hold it).
   Owed to the start slot (PoolInv13, `LOADS.md`): a started worker has `id::ID ≠ 0` and `CURRENT > 2` in its TLS,
   so the loop's `ThreadId::new`/`Thread::new` path (W 116-131) is on no phase; `CURRENT - 16 = L.record i` (the
   parker word the worker parks on is the one thread 0 wakes through the handle); and `Classified.rqSt` (`RqSt`):
   the start names slot `i`'s handle only before its `Once` completes, the `Once` word only by locked steps, and the
   completing step is locked and leaves the handle `rv` (= `L.record i`). `once_mem`/`OnceWoken`'s consumer may read
   the handle through `RoAg roA` (`HeldOk.ro_view`) if it asks the same.
4h. **Load classes (PoolInv13).** `LOADS.md`, written by `scripts/load-classes.py` (exits 1 on a load in no class):
   every load of the workers' loop, `drain`, one dispatch (`execute_once`) and the three wake loops, by view class.
   FOUND FALSE first: `Classified.ev`/`own` at the park path's xchg (W 72→75, 98→102: the array pointer `p+576`
   read from a view that is arbitrary off the private bytes). Rulings: the read-only class next (limit 250), then the
   handle as a `ShW` owned by a START (`once_mem`; `pub_view` gives thread 0 the handle after it saw the `Once` word at
   `0`: every wake loop tests it first, `E` 433-435).
   **The read-only class (landed, +169 net):** `Cls.rv` (the values), `Cls.roF` (those a free worker reads),
   `Cls.roOf p` (`roF` at a free phase, else `ro`), `RoAg R C F m`; `Classified` (`ev`, `own`, `ownE`, `wr`, `td`) and
   `HeldCls` speak only of views with `RoAg (C.roOf p)`; `Classified.ro` (`roF ⊆ ro`; `ro` off Trk, pv, own, Sw) and
   `nowRo` (an entry landing at once names none); `HeldOk.ro` (a read-only byte is `Free`, memory holds its value),
   kept by `held_flush/phase/claim`, `HeldOk.ro_view`; after `out` `PrivW.ro` (roF in memory, named by no buffer),
   `PrivW.ro_view`, `free_noRo`, kept by `privW_*` and `pool_move`'s new `hqr` (thread 0's moves). On x86:
   `X64Inst.roF` (roF ⊆ `IdleW` ∪ `p+576..591`) and `Disc`'s new one-step conjunct `ArrKeptAt` (thread 0 keeps the
   array's pointer and length: the NAMED hypothesis on BETWEEN's ledger until `IdleBytes` gains `[p+576, p+592)`).
   `inv_start` asks `HeldOk.ro` at S0. Owed: the x86 `C.ro`/`roF`/`rv` (definitional, with the concrete Cls);
   `nowRo` (the library owns no read-only byte); the claims' rely over `ro` (a claim reads the GOT: `Claims.frame`
   is over `Xc ∪ pv ∪ H`).
   **The guarded read-only bytes (landed, +176 net; the plan owner's (b), in place of a start-owned `ShW`):** `Cls.rq`
   (on x86 slot `i`'s handle), `rgb x` its guard's bytes (the slot's `Once` word), `rd f x` "the guard reads complete"
   (`0`), `rqo x` the owner's thread pointer; `Cls.roA f x := ro x ∨ rq x ∧ rd f x`, `roOf p` (`roF` at a free phase,
   else `roA`), `RoAg F m := ∀ x, F (byte m) x → byte m x = rv x`. `HeldOk.rq`: not the library's; once the guard reads
   complete in memory the byte holds `rv` there and no buffer names it; before, only its owner's buffer may name it
   (the plan owner's other half); `HeldOk.rg`: no buffer names a guard byte, so `HeldOk.rd_view` (a thread's VIEW of a
   guard is memory's: the plan owner's first condition) and `ro_view` give `RoAg roA` of every view. Kept by
   `held_flush`, `held_phase` (`Classified.rqOff`: a move at a phase but `.start` names no `RqB` byte; `.start`:
   `HeldOk.rq_start` from `Classified.rqSt` = `RqSt`), `held_claim` (`Classified.rqS`: `RqB` bytes are a free worker's,
   off Trk, pv, Sw, so off everything `HStep` names), `rq_keep`; `Classified.rdc` (`rd` reads the guard's bytes
   only); `RqOk` (both clauses); `inv_start` asks `RqOk` at S0. Owed on x86: `rqOff` at the loop's and thread 0's
   PCs (no step of theirs names slot `+0..15`: LOADS.md), `rqSt` (the start slot, 4f), the concrete `rq`/`rgb`/`rd`.
   **Owed (Lane B's stop cause, F2):** `DrainEnds`' stop end here is `Ends .. (EndStop lib)`: it names no cause. The
   cause is the ghost flag (`InvW`'s `fl`, `Cls.nul`, pinned by `inv_move_w`'s `NulMove`: some claimer's move of
   this dispatch was refused, a null allocator answer or `__cxa_thread_atexit_impl`'s fatal end); tying it to the
   rebuild's `DrainEnds` stop clause ("short := some claim's allocator request in this dispatch got null") is owed
   when that statement lands here (not in this branch's trusted `Design/X64.lean`).
   **`Classified.smv` on x86: proved** (`Classify.moves_view`, `smv_x64`: every move lands its end's memory), given
   the concrete `C.sm l q = l.data.dmem.get? q`.
4i. **PoolInv14.**
   - **FOUND FALSE, fixed in Gen (Main told): two missing `Ev` arms.** (1) `drain` leaves without a ticket: at D 20-23,
     57-59 and 93-95 a load of the counter at or past `n` goes to the epilogue. `Ev.take` gained a third arm:
     `Q ∧ P.n ≤ wd ctr ∧ C.ph l = some (if wk then .exit else .close)`. `Pub.bufT` now allows `Ph.bt` (take, claim,
     exit, close: a thread that left by a load may still buffer its last claim's output until its exit's or close's
     locked step). `pub_quietX` lets nX grow, `drawn` comes from the load, and `pub_wdW` says a view of the pool's words
     is memory's at any phase. (2) A worker's first load of the generation (W 50-53) may go straight to the join.
     `Ev.start` gained start→gated with `rem = wd gen`. Liveness: take→close lowers thread 0's rank and take→exit a
     worker's `sbw`; the counter never falls (`Live.ctr_move`).
   - **`Inv/EDGES.md`, `scripts/phase-edges.py`** (committed, exits 1 on an edge without an arm): every control-flow
     edge of W, D and E between places in different phases, against `Ev`'s arms and the instruction each arm needs.
     0 edges without an arm, every arm used. 10 edges are ruled out by named facts: the idle/take facts (`LoopOk`; job
     not null), `RoAg` (TOPOLOGY, the array's length), and two the start ghost owes (W 16, and W 28's idle
     alternative).
   - **The concrete x86 C (`Inv/Cls.lean`)**: `x64Cls L k m0 Rx O`. At the loop it is the EDGES table (`lk`,
     `lk_steady` by `decide +kernel`, `loopIdx_at`, `ph_at`). `rem` is R13 in the spin and park, and R12 on the join
     path and in drain (190 and 206 read `idle` with R12). `LoopOk` holds the idle facts. ro, roF, rv (`m0` at S0), rq
     (a slot's handle), rgb, rd (its `Once` word = 0), rqo and sm are definitional. OWED: `O`, the reading at drain,
     the dispatch, the start outside the loop and the claims (`ph`, `rem`, `wk`, `nul`, `pw`, `th`).
   - **The third view binding, `Cls.th` (FOUND FALSE, Main approved).** `Classified`'s ∀-tb fields can read the
     state's frame only if `pv tb` holds it, that is only if tb is the state's own thread. So `SmAg R C tb m s` is now
     `C.th tb s ∧` the agreement on `pv tb`. `Priv.sm`/`PrivW.sm` carry `th` for every thread, and `Classified.smv`
     takes `SmAg` of the move's start and gives it of its end. This is the third binding of a view, beside `Priv.sm`
     (the view agrees with the state's copy on its private bytes) and `RoAg` (the read-only values). On x86,
     `th tb l := (at a loop place of a phase: LoopTh L tb l) ∧ O.th tb l`: the 72-byte loop frame is in tb's thread's
     stack and `CURRENT` in its TLS. `smv_x64` now asks `hth`, that every move keeps `th` (OWED: at drain's return to
     205 it comes from `O.th`).
   - **`ev_load63` (`Inv/ClassifyLoop.lean`, proved)**: `Classified.ev` at W 63 on `x64Cls`, idle to idle or gated,
     `LoopOk` carried by `loopOk_of`. Named premises: the generation mapped in the view (`hmap`; the no-step lemma
     for an unmapped load is owed) and `hnl` (from `LibOffInstr`).
   - **`ev_join201` (proved)**: the join's `lock cmpxchg` at W 201, gated to take (`Sets` +1, `direct`, ¬Closed) or
     gated (Q's locked disjunct). The table carries the join path's register facts (`JoinFact`: SF at 199, RAX not
     closed at 200, RCX = RAX + 1 at 201). Added premise: the entry word is off the thread's private bytes (`hpe`).
   - `LoopTh` now also binds the slot: `[rsp+8]` is the worker's number i with `L.tb i = tb`, and `[rsp+56] = 3 i`.
     `Classified.own` at W 75/102 (`xchgb` at `[p+576] + 8 [rsp+56] + 16`) rests on that and on `RoAg` giving
     `[p+576] = rv = L.wp` (a fact of `m0`, the memory at S0). OWED: the proof, and the bytes of slot i + 16 in
     `x64Own`'s slot disjunct ((q - wp) / 24 = i).
   - Next, by kind: a quiet step (e.g. W 57, the frame store; needs a one-step walk of it), a library call (the futex
     at W 173; its callee's phase is `O`'s, read at the return place), `own` at 75/102, `rqOff`/`nowRo` on x86 (item
     3; W touches no slot +0..15 but at the start: LOADS.md), the claims' rely over `ro`, then the start ghost (item
     2, limit 700).
4k. **PoolInv16: `safe` at a claim's segment end (`ClaimSafe.lean`).** `step_of_noTake` (a library call with an end
   that takes no byte is a step of a running thread with an empty buffer, whatever the other buffers hold);
   `callRet`, `alloc_end0`/`alloc_end12` (null / `ENOMEM` returns), `noTake_malloc/calloc/memalign/realloc/free/dtor`
   (at the thread's view from the walk's facts, as `moves_*` take them; label distinctness from `StartApart`);
   `claimCall_step` (every `ClaimCall` end out of `Once::call`: a step, a `pause` going on, or `InstrEnd`);
   `ClaimEnd` (x86 `Qc`: stop, a non-`Once` call with `k < n` ends left, the claim's end), `claim_safe` (with
   `prog_enabled`, strong induction on the ends left: a step, or the walk's state at a stop, at the claim's return, or
   at an `InstrEnd`); `endStop_view` (a stop of the walk's state is the thread's, the return slot read alike).
   - **FOUND UNSATISFIABLE (Main told): `claimSteps_stepA`'s `honce`** asked `Once::call` as ONE `StepA` (one move);
     it is the program's code. Now a RUN (`Eventually StepA`), composed by `eventually_trans`; `ClaimEnd` has no end in
     `Once::call`'s code (`NotOnce`), so `claimsB_of`'s `hcallRun` is never asked at a `Once` end (the run goes
     through it, the count of ends left falling by more than one).
   - OWED: `honce` itself (an access-bounded run of `Once::call` from `OnceCallWalk`'s region walks and the closure's
     `step0In` steps); `hrun` (the walk as a run to `ClaimEnd`: `claimSteps_stepA` plus the `Once` ends as runs);
     `InstrEnd`'s step (the PLT stub's jump, an atomic instruction: one-step tasks); `hblk` (a held block live, mapped,
     not wrapping, off the stack: `others_keep_live`, `NewBlock`), `hout` (`posix_memalign`'s out word mapped, off the
     GOT); at the claim's return the thread is at `drain`'s place after the call (D 57 / D 93), `take` by O (`hthT`).

4l. **The start ghost. Landed (PoolInv17): the Gen part with `St` abstract, (a), (c) and (d), and the after-`out` case.**
   - `InvW`/`Inv` take `St : Nat → (Nat → BitVec 64 → Prop) → Sys → Prop` (worker `i` in its start, READING the held
     bytes: FOUND FALSE first, the start's `Nt`/`stReads` over every witness, fixed by letting x86's `St` say "no
     thread's held bytes meet my box"). Conjunct 9: `ps i = .start → St i Hb S ∧ ¬ Hb i`; `hph`/`hms`/`OwnBuf`/
     `Legal.own`/`Legal.rem` are guarded by `ps i ≠ .start`; `Ev .start = False`; `Classified.rqSt` gone.
     `thr_cases` has its third arm. `Gen.Starts` (before `out`: `mv` = `StMv`, `lc`, `keep` with the new held bytes
     taken only from `Lo` or the shared words' guards, `sp`, `none`) and `Gen.StartsW` (after: `mv` = `StMvW`, `keep`,
     `sp`) are hypotheses, not `Cls` fields. `PoolOk A R C P St S` (the start clause `∃ H, St j H S`).
   - (c) is `inv_reachPre`/`inv_upto` with `Starts`: nothing more. (d): `inv_start` takes `St i (fun _ _ ↦ False) S`
     for the workers in their start.
   - Liveness: `live_out` takes `hse` (every start ends for good) and runs from a moment after all have ended.
   - x86: `WinInst` takes `St` (`SiteData.st`; `SitePrem.legal0`, `WinConcl.after`, `SiteIn` at `d.st`; `window_of`
     takes `d.st = St`). OWED to (b), all St-level: `starts`, `startsW`, `stAtom`, `stOff`, `stReads`, `stSafe`,
     `stIdle` (a start's call gives back no byte of `IdleW`/the array; see below), `stMine` (`KeepMine`'s
     clauses and `IdleRo`'s at a start), `stEnds`.
   - **`stEnds`'s giver (to find, for (b))**: the start's walks reach `StartEnd` or a stop under fairness (`Once::call`'s
     wait and the library calls' answers included). Plan owner's hint: `start_safe`'s stages are step-indexed walks of
     FIXED code, and a worker's start never waits (its `Once` is its own record's word, thread 0 only reads it; the
     DTORS/TLS `Once`s are its own or complete), so there is an `N` of the worker's OWN steps after which it stands at
     a `StartEnd` or a stop: a BOUND carried along the stages (each stage at most `n_i` own steps, a library call one
     step), then `Fair` gives `stEnds`. A stage whose walk loops without a bound: name it (file:line).
   - **`stIdle` stays a field (PoolInv18 checked; Main: owed to (b), no new Gen field).** It does not follow from
     `X64Inst.held.lo` as the deleted `keepIdle`/`keepArr` did (N1): `HeldCls.lo` speaks only of a move from a state at
     a phase (`C.ph s = some p`, with `SmAg`/`RoAg` of the view), and a worker in its start stands at none
     (`Starts.none`; after `out` `PoolW` asks `C.ph` only for
     `ps j ≠ .start`). The start's own move facts do not say it either: before `out` `StMv.lo` does (`Lo g ⊆ Lo S.lib`
     up to `Nt`), but `stIdle` is used after `out` (`aft_stepW`'s start branch), where the start's move is `StMvW`,
     which has no `lo` clause. Two ways to make it a lemma, both later: a `lo` clause on `StMvW` (a new Gen field:
     Main first), or x86's concrete `St` in (b), whose calls' contracts (`start_entries`: writes own ∪ box24 ∪ tp8,
     `Handed`) give the library no byte it was not handed.
   - RUN's chaining (stated, not proved) hands `PoolOk d.st` to the next site's `d'.st`: the sites' `st` must agree
     (it is `start_move`'s prefix, one for the program).
   - (b), its own item (limit 450): x86's `St` as `start_move`'s prefix over runs (below), and the owed fields above.
   Before: `Gen/Runs.lean` (`reachPre_run`: a state reached
   before a stop is the moment `k` of a run from `S0`, the moments before it not stopped: the corollary's bridge;
   `exists_next`, `reachPre_path`, `cont`). The plan was (estimates):
   - (a) Gen, ~150: `InvW` gains the per-run start predicate `St : Nat → Sys L M B G → Prop` (parameter, agreed in 4f:
     `.start` is ghost as a claim is): for `ps i = .start` it asks `St i S` in place of `ph`/`wk`/`ms = ls`;
     `thr_cases` gains its third arm (`ps i = .start ∧ St i S`) once, and its ~15 users take it (they all need only
     "not a claim, not at a free phase's classified move"). `Classified`'s `.start` cases (`ev`/`own`/`wr`/`td`/`thv` at
     `p = .start`, `rqSt`) leave for a `Starts St` structure: a move of thread `i` from `St i S` keeps `F` (= `¬ O`,
     `start_entries`) and lands in `St i S'` or at `idle` with `rem = 0` (`start_arrive`); another thread's move and a
     flush keep `St i` (the rely: `KeepOn`, `CountOn`, `BoxOn`, `KeysHeld`, `StartNoRead` at that moment, from the
     invariant at it).
   - (b) x86, ~300: for a run `r` from `S0`, `St i S := ∃ j, r.s j = S ∧` `start_move`'s premises up to `j` (entry `n`
     with `StartMid`, the keeps before `j`, the library's facts up to `j`, no `StartEnd` before `j`). ONE induction
     `∀ k, InvR r k` (`InvR r k := ∀ j ≤ k, InvW .. (St_r) (r.s j)`, `NotOut` up to `k`): the worker's own move by
     `start_move` (+`keepOn_succ` .. `noRead_succ`), the others' by the invariant at `k` (the keeps at `k` are one-step
     facts of the invariant state: `Classified.wr`/`own`, `CStep`, `HStep` off the worker's `O`), a birth by
     `born_entry`; at the arrival (`StartEnd.ready`) the loop facts OWED there: `CURRENT = record i + 16`, count ≥ 1
     (`CntFact` at 51), RBX/RBP the GOT's `syscall`/`__errno_location` (48, 49 precede 51: in the start's walk),
     the 72-byte frame (`LoopTh`: `[rsp+8] = i`, `[rsp+56] = 3 i`), and 4f's list (`id::ID ≠ 0`, `CURRENT > 2`,
     `RqSt`); each from `StartEnd.ready`'s state facts (`Start/Theorem`'s end) or owed to `ThreadStart`.
   - **(b) owes these outputs by name (the reader's ruling: C12.09 closes only as a corollary of the invariant).** The
     non-interference premises of `startSafe_of` (`Start/Theorem.lean` 174-175 and 275-276): `DtorsOthers`,
     `KeysHeld`, `BoxOthers`, `StartNoRead`. The start's rely premises: `KeepOn`, `CountOn`, `BoxOn`, `BoxNotLib`.
     (b) is accepted when the corollary `c1209_of_inv` (the invariant gives `StartSafe`'s premises) is proved. Its
     example must be a run in which the worker goes through its whole start to the ready end (`two_start`), not a run
     in which it never steps.
   - (c) ~80: the state invariant as the corollary (`reachPre_run`, then `InvR r k`), replacing `inv_reachPre`'s use in
     `win_safe`; `inv_upto`/`win_invL` read `InvR`.
   - (d) ~60: `inv_start` at `S0` with `St` (a worker at `S0` in its start: `SitePrem.starts`' `StartAt0`).

4j. **PoolInv15.** Three fields FOUND FALSE (Main told, approved), fixed:
   - **F1 (Gen): `Classified.smv`'s `th` part** (th kept by EVERY move from EVERY state) cannot hold for any `th` that
     binds a frame: `Priv.sm` asked `th` at every thread's state, claims included, and a claim's move whose target
     comes from a byte no binding speaks of (an indirect call after a load from the job or the heap, a library call's
     end: `Call` is arbitrary) may land at a loop place with any RSP. Fix: `SmAg` asks `th` only at a phase
     (`C.ph s ≠ none → C.th tb s`); `smv` gives the agreement only (`smv_x64`, no premise); `th` at a phase landing
     comes from the new one-step field `Classified.thv` (a move at a phase), `Claims.th` (a claim's state at `take`;
     `claimsB_of`'s new `hthT`), the start ghost (item 4: `thv` at `.start` with `ev` there) and `inv_start`.
     `Classified.smAg`, `smAgP` package them (Keep, Frame, Win).
   - **F2 (x86 C): the park path's remembered generation.** W 148 `lea r13,[r12+40]` puts the parker word in R13
     until 90 reads the generation back from `[rsp+64]`: `loopRem` = R13 there made `ev` false at 148. Fix: the frame
     word `[rsp+64]` (`frRem`) at 88-90 and 147-179; where R13 is the remembered generation from 57 on, the place
     fact `FrR` (R13 = `[rsp+64]`).
   - **F3/F4 (x86 C and instance): the park path's facts.** `ev` was false at W 83/86/89/148-160 (writes through
     R12/R13 from `CURRENT`, only known > 2), at 89 (the count's `lock dec` could reach the call of `drop_slow` at
     92-93, no arm to none) and at 173 (the `syscall` is constrained only under `FutexWaitPre`). Fix: `x64Pv` gains a
     worker's `Arc` counts `[record i, +16)` (no other thread touches them: `LOADS.md`); `LoopTh` asks `0 < i`;
     `LoopOk` adds RBX/RBP the GOT's `syscall`/`__errno_location`, the frame mapped, `CURRENT = recOf + 16`;
     `CntFact` (count in `[1, 2^62)`, `[2, 2^62]` between the `lock inc` at 83 and the `lock dec` at 89); `PlaceFact`
     per tag (`idleC`, `idleC2`, `idleH`, `park k` with `ParkFact`'s stages up to `FutexWaitPre`, `idleZ`/`idleRZ`:
     ZF clear after 89); 92-93 at no phase (`EDGES.md`: W 91→92 ruled out). `phOf`, `facts_of_loopPh`, `loopPh_of`
     read the table. OWED by the start ghost at a worker's first loop entry: `CURRENT = record i + 16`, count ≥ 1
     (the start's `CURRENT` reference), RBX/RBP, the frame (4f); by `Claims.th` at `take`: drain's frame and the
     count (O's `th` at drain carries the caller's loop facts).
   - **`ThreadsPassNoExit` (`WinConcl.passNoExit`, plan owner via Main):** before thread 0's first arrival at `out`
     no thread stands at an address of `B`, `Window` assuming `PassOff` (B off W, the site's code, `drain`, the
     claims' traces, the library). OWED: `window_of` takes it as `hpass`.
   - `ev_load63`, `ev_join201` re-proved on the new table (`loopOk_of`, `cntIn_of`, `frR_of`, `recOf_of`).
   - **F5 (Gen, Main approved): `Classified.now`, `nowPv`, `nowRo` quantified over every library state.** On x86
     `Call.own g` is bounded only by `OwnApart`, so for a `g` owning a tracked, private (a record's count) or read-only
     byte they fail (a library state at a phase is the caller's phase: the futex at W 173 is idle→idle). Fix:
     `Classified A R C P Lc Lw`: `now` takes `Lc g`, `nowPv`/`nowRo` take `Lw g`, `lw : Lc g → Lw g`; `nowRo` speaks of
     `roF` (what a free worker reads; its only user, `free_noRo`). `Lw` is wider because after `out` thread 0 may
     give a claim's output back to the library (no `NoOwn Trk` there), while the pool path only needs pv and roF. On
     x86 `Lw := x64Lw` (ok, NoOwn `IdleW` and the array's pointer and length), `Lc := x64Lg` (`x64Lw` and NoOwn `Trk`;
     `X64Inst` gains `Lg`; `SitePrem.inst` at `x64Lg`). Each part from landed clauses: the pool's block, records and
     the claims' outputs are live blocks (`AllocCalls`: `ok g` → no live byte owned) or image (`Img`); stacks, TLS,
     errno by `OwnApart`; after `out` `IdleW` by `Disc`'s `OwnKeptAt`, the array by `ArrKeptAt`. `AftSt` carries
     `arr`; a free worker's move keeps the array off the library by `HeldCls.lo` (`aft_stepW`);
     `pool_move`/`pool_run`/`privW_sd`/`free_noRo` take `Lw` of the library after the move, `pre_move` `Lc`.
5. The ~20 easy `Classified` cases (Classify.lean has 5), `ownE`; the other fields; stage 4 (recorded-host
   premises; examples: Legal at `out` with two threads, AftSt; one claim example per kind: tls (RoundMsg or
   MleEvalPar), allocator (FillStrips or Tramp.Run), destructor (GatheredRun seg 1)).

## One-step tasks

The last group of the plan owner's order (by risk: these go to cheaper agents). Each is one step from an invariant
state, on the concrete `x64Cls`; none may add a `Cls`/`Gen` field (ask Main first) or an assumed per-moment fact.

- `ev_store57` (`Classified.ev` at W 57, the frame store `[rsp+64] := r13`, idle to idle), `ClassifyLoop.lean`:
  `ph_at`, `loopOk_of`, `frame_agree`, `frR_of`, `recOf_of`, `cntIn_of`, `LoopTh`, `Classify.quiet_moves`/
  `store0_moves`' walk, `moves_view`; a lemma that the loop's facts survive a change of one frame word off
  `[rsp+8]`, `[rsp+16]`, `[rsp+56]`. ~120.
- `ev_futex173` (`Classified.ev` at W 173 and at the library's states the futex call passes, idle to idle), new
  `ClassifyPark.lean`: `ParkFact` (stage `FutexWaitPre`), `lib_moves_within`, `inc_step`, `Woke.resume_of`, `LibModel`'s
  futex contract, `x64Lg`; O's `ph` at a library state is the caller's. ~200.
- `own_xchg75`, `own_xchg102` (`Classified.own`, `ownE` at W 75/102), `ClassifyLoop.lean`: the array's pointer is in
  RAX at 75 and RCX at 102 (`PlaceFact .idleAX`/`.idleBX`: `L.wp`, loaded at 72/98 from `[p+576]`, `RoAg`), the index
  in RDX/RSI (the frame word `[rsp+56]`, `LoopTh`: `3 i`), `x64Own`'s slot disjunct (add slot `i` + 16),
  `x64Own_mine`. The tags' own keeping (`ev` at 69-75, 95-102: the facts hold after each step) is part of it. ~120.
- `O` (the concrete `Gen.Cls` off the loop: `ph`, `rem`, `wk`, `nul`, `pw`, `th` at `drain`, the dispatch, the start
  outside the loop, the claims), `Cls.lean`: `EDGES.md`'s D/E tables, `Drain/Steps`, `Drain/Run`'s `Inv.saves`,
  `ClaimProg`, `NullAt`, `Ow`. ~300.
- `now_x64`, `nowPv_x64`, `nowRo_x64`, `lw_x64` (`Classified.now`, `nowPv`, `nowRo`, `lw`), `Fields.lean`: `x64Lg`,
  `x64Lw` (`lw` is `And.left`), `After.now_own`, `AllocCalls` (live blocks, `Img`), `OwnApart (ThreadsOwn L)`,
  `X64Inst.roF`. ~60.
- `rqOff_x64` (`Classified.rqOff`), `ClassifyLoop.lean`: `LOADS.md` (no W/D/E store names slot `+0..15`), `SlotH`,
  `RqB`, the per-instruction `ev` walks. ~150.
- the claims' rely over `ro` (`claimsB_of`'s `hrel`/`Claims.frame` with the read-only bytes), `ClaimRun.lean`:
  `HeldOk.ro_view`, `RoAg`, `Classified.ro`. ~100.
- `load_unmapped_noStep` (a load of an unmapped byte has no step; discharges `ev_load63`'s `hmap`), `Classify.lean`:
  Kraken's `nonmem_load` (`AllS` False). ~60.
- `thv_x64` (`Classified.thv`, per phase move) and `claimsB_of`'s `hthT` (`Claims.th`), `ClassifyLoop.lean`,
  `ClaimRun.lean`: `LoopTh`, `frame_agree`, `recOf_th`, O's `th` at `drain`. ~200.
- `passNoExit` (`window_of`'s `hpass`), `After.lean`: `PassOff`, the invariant's phases (`InvW`), `Claims.noPh`,
  `ClaimTrace`. ~200.
- `instrEnd_step` (`ClaimSafe.InstrEnd`: the `__tls_get_addr@PLT` jump and an atomic instruction step at the
  thread's view), `ClaimSafe.lean`: `AllocCall.tls`, `ClaimCall.atomic`'s `step1`/`step1In`, `RoAg` (the GOT),
  `Lift.stepA_of_acc`, `changed_of`. ~80.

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
| X64Inst.cls (ev, own, now, spawn, wr, nowPv, td) | owed by: the per-instruction cases (Classify.lean has 5; `ClassifyLoop.ev_load63` on `x64Cls`; the closed list of phase changes: `EDGES.md`) |
| X64Inst.cls.smv | proved (`smv_x64`: the agreement only, F1) |
| X64Inst.cls.thv | owed: per phase move (`LoopTh` kept at the loop; O's `th` at `drain`, the dispatch, library states) |
| X64Inst.cls.now, nowPv, nowRo, lw | owed: from `x64Lg`/`x64Lw` (definitional: `lw` is `And.left`) and `arch`'s `now` (the library's own bytes) |
| WinInst.starts, startsW, stAtom, stOff, stReads, stSafe, stIdle, stMine | owed by (b): x86's `St` (`start_move`'s prefix), Open 4l (`stIdle`: not from `held.lo`, 4l) |
| WinInst.stEnds | owed by (b): a bound on a start's own steps to `StartEnd` or a stop, with `Fair` (Open 4l) |
| WinConcl.passNoExit (`ThreadsPassNoExit`) | owed (`window_of`'s `hpass`): the window's steps by phase, the claims' traces |
| `claimsB_of`'s `hthT` (`Claims.th`) | owed: the claim's `take` state carries O's `th` (drain's frame, the loop's facts) |
| the concrete C | `Inv/Cls.lean` at the loop; `O` (drain, dispatch, start outside the loop, claims) owed |
| X64Inst.out, freeSafe (at `PoolOk`), sleep; WinInst.dec (Dec at `SmAg`/`RoAg`, and DecC), avoidC | owed by: the concrete Cls, the walks, the loops' bounds |
| WinInst.claims | reduced: `ClaimRun.claimsB_of` (proved, over ClaimGo's segments, with the flag: `ProgF`) from its one-step hypotheses; the call cases: `ClaimCallStep` (tls, malloc, calloc, memalign, dtor moves; free, realloc owed; Open 4b) |
| WinInst.live (`Gen.LiveCls`, for `others_keep_live`) | owed by: `AllocCallIn.others`, the other calls' `LiveKept` (not one step) |
| WinInst.inv0, modes0 | owed by: `legal0`, `arrive`, `buf0`, `fenced`, the layout at S0 |
| WinInst.atom (reads, wr, others; creads, cwr, cothers in a claim) | owed by: the claims' footprints (ClaimGo), the walks |
| WinInst.libf (off, coff in a claim), lg0 | owed by: `Call.ok` along moves at phases, OwnApart, AllocCalls |
| WinInst.lgIdle | owed by: the concrete `Lg` (definitional: ok and NoOwn of `IdleW`) |
| WinInst.freeOff | owed by: the free phases' walks, `OwnApart`, NoOwn `IdleW` and the array, `AllocCalls` (image), at `SmAg`/`RoAg` |
| WinInst.ro | proved from `PoolThere.ro` and the layout premise `hreg`: `Fields.ro_of` |
| Classified.ownE | owed by: the free phases' per-instruction cases (the join's `lock cmpxchg` on the entry word, futex calls) |
| `ThreadsAt`, `SpawnOk` | Window's own premises (used by `window_of`) |
| WinInst.safe | owed by: the walks and the claims' safety (hardest, second) |
| WinInst.outPh, atOut, avoid | owed by: the concrete Cls, `hsite`, `avoid*` |
| spawns keep `Call.ok` (Pool/Live `ok_run`'s `hsp`) | proved: `Window.spawn_ok` (from `SpawnOk`'s new clause) |
| `Call.ok` along the run | proved: `Window.ok_along` (from `Call.ok` at S0, via `lgIdle` at `lg0`) |
| WinConcl.after, the whole of WinConcl | proved: `After.win_after`, `After.window_of` |
| WinConcl.idle, after's `IdleAt` | proved from `After.IdleInst` (owed, one step) |
| WinInst.woke | one step proved (`Woke.resume_of`); owed: the wait's contract premises at a woken thread's state |
| `claimsB_of`'s `Ow` facts (hOwW, hOwT, hOwSeg, hcallH) | owed by: the concrete Cls of a claim running a word |
| `Call.ok` at S0 | owed by: the library's state at the site's S0 |

## S3's seam bridge (`Inv/SeamBridge.lean`): the ledger

- **Shape (after S3-BREAK):** the premises speak of the real opening `oᵣ`, the end of the placement `relocSt fd oᵣ`.
  The answers are DEFINED (`SeamAns`: the relocated `WinAns` of the real openings with that strip), so no
  `RealSeam` premise remains. The acceptance `seamAns_nonempty` is proved from `WinAt` and `FairRunFrom` (B4:
  FairWorkers, with a fair run existing from the site's start, round robin, never stuck, as its named hypothesis).
  Its example (one recorded site, T = 2) is OWED: it needs `WinAt` at that site.
- **`Owed`'s fields and their givers:**
  - `out`: the exit table (ruling (a1), `Pool/Exits.lean`, in progress) against `SitePrem.outEq`. Nobody yet.
  - `inv`: nobody yet. It needs a thread-model lemma that thread 0 follows `QuietOpen'`'s `J`, then `QuietWait'`'s `I`,
    from `oᵣ'` (with the others' writes OthersOpen/OthersWait), and G-strip: the contract was met at `oᵣ`, the run
    passes `oᵣ'` with the same strip.
  - `post`: nobody yet. G2 (`SitePrem.PostEq`/`claimsRun` to `JobSafe'`), G-strip, and `Post` of the stripped
    memory (fake bytes: S3-BREAK 5).
  - `stop`: the claims' stops under `RealB2` (`NoLateFail`, `StartRequestsAnswered`). Nobody yet.
  - Beside `Owed`: `RunMask` (provable from `passNoExit`, open), and `WinAt` (= `Window`, stated, not proved).
- B5 (jobs whose claims unwind versus `SitePrem.noPanic`): waits on the plan owner's ruling; `noPanic` stays.

- **LateStartFails stays** (the plan owner's ruling (b2)). `NoLateFail` says what `TCB-runtime.md`:101 says today:
  the key calls' errors (`KeyRefused`) and the worker's own words (`Words`, named by the caller). `RealB2` asks it.
- **`StartRequestsAnswered`, an OPEN named premise** beside it in `RealB2`. Every stop up to the answer is a claim's
  stop (`d.stop`) or a key refusal. It rules out the start's refused requests: `DtorNoMemory`'s `calloc` (glibc's
  `abort`, `FatalStop`, `LibAbort`), std's allocations in the start, and a worker's `PanicStop`/`AbortStop` outside the
  claims. LateStartFails is not widened. Its intended end is a CAUSED arm in the answer: "a request for memory of a
  worker's start got none, and the process ended". The thread model's own state carries the call and its null answer:
  `StartRefusedBy` (`Runtime/RefusalCause.lean`:46), plus a `DtorNoMemory`-style refused request in `FatalEnd`, which
  today allows the end at every call (`Design/X64.lean`:543-551). It falls under the end theorems' existing
  `Host.refuses` end (`Host.because short` already serves the other threads' requests), so no end theorem's text
  changes. Carrying the failing call in `StartRefused`/`FatalEnd` is also the later improvement that removes
  LateStartFails itself.
- The free arm (b1: the end gains `Spawn.StartRefused`, with no cause) is dropped.

## U5 and N4 (review; open, PoolInv18's scoping)

- **U5 DONE (PoolInv19), with no change to `nowRo`/`CStep`.** `Claims.frame`, `progS_frame`, `claimsB_of`'s `hrel` take
  `Agree R C.ro m m'`. `PvK` gains a sixth part (the others' views agree on `C.ro`; `withSh` takes it). `pub_flush`,
  `pub_move` and `pub_claim` take the agreement. The givers are in `Held.lean`: `HeldOk.ro_agree` (both states' `HeldOk`)
  and `HeldOk.ro_mover`. `ro_mover` reads it off the new state: no entry of `S'.buf i` names a read-only byte, so each
  entry naming one landed (`lv_filter` on `A.now`), and `S'.mem` then equals the old view with the step applied.
  Superseded plan:
  a premise
  `Agree R (C.ro) m m'` in `Claims.frame` and `hrel`, and a sixth part of `PvK`, `Agree R C.ro (S'.view j) (S.view
  j)`. `PvK0.withSh` takes it, given at Keep's three `withSh` by a new `HeldOk.ro_agree`: both states' `HeldOk.ro`
  (memory holds `rv`, no buffer names the byte), via `byte_sview` and `lv_off`. `Flush`/`Next` pass that part. The
  work is in the mover's two uses (`PubMove` 163, the claim's start; `PubClaim` 125, a claim step). There the frame
  runs from `A.view (S.view A i) es` to `S'.view A i`. `sd_viewX` needs "no entry landing at once names a read-only
  byte". `Classified.nowRo` says it only of `roF`, and `CStep` bounds no untracked byte. So either `nowRo` and
  `CStep` gain `ro` (a Gen change: ask first), or the value is read off the new `HeldOk` after the move. That second
  route goes through `S'.mem` (a landed entry's value) and `S'.buf i` (no entry names the byte). About 100 lines.
- **N4.** To drop `Top.lean`'s import of `Pool.WindowThm`, two statement modules are needed:
  - `Pool/SiteStmt.lean`: SiteForm's statement part, moved (SiteForm imports it). It holds `SiteRow` to
    `SiteRow.kit_of`, `JobBytes`, `PoolAtOpen` and `SiteAtOpen`, and imports only their definition files:
    `ProverAsm/Runtime/OpenCheck`, `QuietKit`, `OpenSat`, `ClaimIn` (`DispatchAt`), `BarFix`, `X64/Decoder/Disp`
    (`dispOf`), and where `PoolThere`, `TlsScratch`, `OffRt`, `CounterRoom`, `DrainPre`, `instrNear` and
    `OpeningShape` live.
  - `Pool/WindowStmt.lean`: WindowThm's statement part, moved (WindowThm imports it). It holds `WinCode`,
    `WinLib`, `SiteClaims`, `tailMem`, `TailTo`, `AtomicAt`, `LibOffAt`, `atomic_of`, `libOff_of`, `NotOut` and
    `ClaimsPost`, on `SiteStmt` and `BetweenRun`.
  - Inv's other direct imports of `Pool.*` (`Loads`, `Store`, `Live`, `Mapped`) need a check after the cut.
  - `Pool.StartAt` and `Pool.Phase0` are imported by nothing (the review): delete them (Main approved).

## Measured

`Inv/`: 13,638 lines (after the merge of main, U1-U4, N1, N2); `EDGES.md` 0 edges without an arm, `LOADS.md` 0 loads
in no class (both scripts read Kraken's new `seg` field).

`Inv/`: 13,403 lines (after the start ghost's Gen part with `St` abstract, +467); `EDGES.md` 0 edges without an arm,
`LOADS.md` 0 loads in no class.

`Inv/`: 12,936 lines (after `Gen/Runs.lean`, 105); 12,831 after `ClaimSafe.lean` (458) and `honce` as a run;
`EDGES.md` 0 edges without an arm,
`LOADS.md` 0 loads in no class.

`Inv/`: 12,363 lines (after F5); 12,309 after F1-F4 and `ThreadsPassNoExit`; `EDGES.md` 0 edges without an arm,
`LOADS.md` 0 loads in no class.

`Inv/`: 12,099 lines (after the two arms, `Cls.th`, `Cls.lean`, `ev_load63`, `ev_join201`); `EDGES.md`: 0 edges
without an arm.

`Inv/`: 11,552 lines (after the guarded read-only bytes and `smv_x64`).

`Inv/`: 11,359 lines (after the read-only class).

`LOADS.md`: 0 loads in no class with the start-Once and read-only classes as named (read-only landed; start-Once
owed).

`Inv/`: 11,190 lines (after the uniform fix, `claim_off_drainFrame`, `prog_enabled`).

`Inv/`: 10,925 lines (after the x64Own cut, `resume_of`, `ro_of`; with ClassifyStart and StartTwo's merge).

`Inv/`: 10,484 lines (after the pool's `pend_one`); 10,436 after S2 and ProgF; 10,330 after liveness alone.

`Inv/`: 9,547 lines (after the shared words' safety part and `OnceShared.lean`, ~115).

`Inv/`: 9,047 lines (after the flag and the calloc/memalign glue); `ClaimCallStep.lean` 516, `ClaimRun.lean` 223.
`Handed`'s `p ≠ 0` is on rebuild2-secs (3e034b9d3b); here `moves_memalign` still takes it as the premise `hnz`
until the rebuild lands.
