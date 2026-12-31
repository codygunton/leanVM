import ProverX64V3Clmul.Runtime.Witness.Joint.ReadyHead
import ProverX64V3Clmul.Shim.C12.PowersSafeTarget
import ProverX64V3Clmul.Shim.C12.JoinedReleaseTarget

/-!
# The outer premises of C12.12 and C12.13 together on the joint host

The coordinator's line for rows whose starting state is large: the outer premises (placed code, the library's contracts,
the stacks) together on the joint host `Place.Stand.hostS`, and the missing state named.

- **C12.12** (`Deployment.C12.Target.powersClaimsSafe`, `PowersSafeTarget.lean`): `powers_outer` has the trampoline
  `Pool.Closure0Closure0` placed, a stack of `64 ≥ 40` bytes, two threads, one word in a buffer of `8` bytes. **Missing
  state**: a `g_powers` dispatch at `drain`'s call, `m` with the job published (`JobAt`), the job's words and buffer
  (`GPowersInv`, the buffer a live block of `σ`), the workers' `WORKER_ID` words (`WorkerIdsOk`) apart from the buffer and
  the job's reads, and for one stack view (`Placed`) `drain`'s entry (`EntryAt`, with `PoolThere`, so a ready pool of two
  threads), `BarFix` and `JobOk`. No host has a state at a `g_powers` dispatch.
- **C12.13** (`Deployment.C12.Target.joinedDispatchRelease`, `JoinedReleaseTarget.lean`): `release_outer`, at the dispatch
  of `Plan::new` in `execute_once` (`Disp.eoK`, `Disp.eoD`, the site of `ReadyHead.lean`) with `ReadyHead.ctxR`, has
  `execute_once` placed, the site's cut order `back < un < done`, two tasks, `drain`'s stack within the frame's, the
  kit's frame (`FrameOk`), `IN_TASK`'s and `WORKER_ID`'s addresses, `drain`'s contract (`joint`), the pool ready before
  (`PoolReady` at `TwoState.dT`, `pool_readyT`) and the corrected text's added premise `¬ DispatchStatics cell IN_TASK`.
  **Missing state**: the state at `drain`'s call `m` and the opening `o` of that dispatch (`DrainPre`, `RtAt`,
  `TlsScratch`, `PoolThere`, `CounterRoom`, `JoinAt`, the site's words, `QuietOpen` with its walk facts `J`, `μ`, and the
  table of the window `Quiet.check`), and the job's claims' safety for each stack view (the `Safe` premise). The kit
  builds them inside the site's proofs; no theorem exports them at a concrete state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverX64V3Clmul.DispKit
open ProverAsm.Statement.Commit.X64 (PoolReady)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **The `g_powers` trampoline is placed** on the host. -/
theorem placed_powersTramp : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure0.code k :=
  placedS (f := Place.Pool1.fClosure0Closure0) (Place.Lists.in_Pool1 (List.mem_of_getElem?
    (show Place.Pool1.fns[3]? = some Place.Pool1.fClosure0Closure0 from rfl))) (by decide +kernel)

/-- **C12.12's outer premises together on the joint host**: the trampoline placed, a stack of 64 bytes, two threads,
one word in a buffer of 8 bytes, with the runtime's contracts (`joint`). Given the missing state (the module's text),
`powersClaimsSafe` gives the claims' safety. -/
theorem powers_outer : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure0.code k ∧ 40 ≤ 64 ∧ 0 < 2 ∧ 0 < 1 ∧ 8 * 1 ≤ 8 ∧
    RuntimeContracts (wrt 64) 64 64 EntryProve.tbP WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) ∧
    ∀ (off : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (tbs : Nat → BitVec 64) (m : MachineData)
      (cell data vt e v base : BitVec 64) (slot priv : BitVec 64 → Prop),
      Deployment.C12.Target.powersClaimsSafe k (wrt 64) 64 2 off 1 8 σ lines tbs m cell data vt e v base slot priv := by
  obtain ⟨k, hk⟩ := placed_powersTramp
  exact ⟨k, hk, by decide, by decide, by decide, by decide, (joint (Nat.le_refl 64) 64).1,
    fun off σ lines tbs m cell data vt e v base slot priv ↦
      Deployment.C12.Target.powersClaimsSafe_holds k (wrt 64) 64 2 off 1 8 σ lines tbs m cell data vt e v base slot priv⟩

section
variable [End]

/-- `IN_TASK` is none of the statics a dispatch reads, at the ready head's context. -/
theorem it_dispatchStatics : ¬ DispatchStatics ctxR.X.cell ctxR.X.it := fun h => by
  rcases h with h | h | h
  · exact it_statics (.inl h)
  · exact it_statics (.inr (.inl h))
  · exact it_cell h

/-- **C12.13's outer premises together on the joint host**, at `Plan::new`'s dispatch in `execute_once`: the code placed,
the site's cut order, two tasks, `drain`'s stack of 64 bytes within the frame's, the kit's frame, `IN_TASK`'s and
`WORKER_ID`'s addresses, `drain`'s contract, the pool ready before the dispatch, and the corrected text's added premise.
Given the missing state (the module's text), `joinedDispatchRelease` gives the release. -/
theorem release_outer : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k ∧
    eoK.back < eoD.un ∧ eoD.un < eoK.done ∧ 2 ≤ 2 ∧ 64 + drainFrame + 8 ≤ ctxR.S ∧ FrameOk eoK ctxR ∧
    ctxR.X.it = ctxR.X.tbs 0 + addrOf inTaskDtpoffLabel ∧
    DrainSpecMachine ctxR.rt 64 ctxR.X.cell ctxR.X.off ∧
    PoolReady TwoState.sT ctxR.X.T ctxR.X.p ctxR.X.wp ctxR.X.cell ⟨ctxR.X.tbs, ctxR.X.off, linesR⟩ dR ∧
    ctxR.X.cell = ctxR.X.tbs 0 + addrOf workerIdDtpoffLabel ∧
    ¬ DispatchStatics ctxR.X.cell ctxR.X.it := by
  obtain ⟨k, hk⟩ := placed_execOnce
  obtain ⟨-, hd, -⟩ := (joint (Nat.le_refl 64) 64).1
  exact ⟨k, hk, by decide, by decide, le_rfl, by decide, frR, rfl, hd 64 le_rfl le_rfl,
    TwoState.pool_readyT factsS threadsS data_nil,
    congrArg (· + addrOf workerIdDtpoffLabel) WarmProve.tb_eq, it_dispatchStatics⟩

end

/-- **C12.13's outer premises hold on `hostS`** for the end state of the pool's setup that the witness library supplies. -/
example : Nonempty End := WarmProve.end_exists

#guard_axioms powers_outer
#guard_axioms release_outer

end ProverX64V3Clmul.Runtime.Witness.Joint
