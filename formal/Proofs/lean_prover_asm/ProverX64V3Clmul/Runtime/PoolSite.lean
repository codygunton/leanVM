module

public import ProverX64V3Clmul.Runtime.Publish

/-!
# The dispatching thread's pool environment (x86-64)

`PoolSite` is what a dispatch site of the pinned prover takes of the pool and of the dispatching
thread, apart from its own frame and job: the thread's (`PubPre`), the workers' scratches
(`TlsScratch`), the statics, `IN_TASK` and `WORKER_ID` data memory off the runtime's state
(`OffRt`), and for two threads or more the pool between two dispatches (`PoolPre`), its memory off
the runtime's state. A site adds the separations that name its own bytes (its stack, its vtable's
slot, its job's bytes) from the pool's memory.

`segments::run`'s dispatches (the segment workers', `finish`'s fixups' and count pass's) take it at
their call sites; its producer is the caller's per-thread invariant, not `DispatchEnv`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable [Kraken.Labels]

/-- **The dispatching thread's pool environment** in memory `d`, the runtime at `σ`, `T` threads:
- `pub`: `num_threads()` is `T`, `IN_TASK` at `it` clear, `WORKER_ID` at `cell` holding `w0 < T`
  (`PubPre`);
- `tls`: worker `i`'s `SCRATCH` cell at `scratchCell (tbs i) off`, holding the line `lines i`
  (`TlsScratch`);
- `statM`, `statOff`: the statics (`Statics`) data memory, off the runtime's state;
- `itOff`, `cellOff`: `IN_TASK` and `WORKER_ID`'s 8 bytes off the runtime's state;
- `pool`: for `T ≥ 2`, the pool at `p` with the workers' array at `wp` between two dispatches
  (`PoolPre`), its memory off the runtime's state;
- `poolLive`: for `T ≥ 2`, the pool's blocks live (`PoolLive`: the `Pool`, the workers' array, each
  started worker's thread block), for the pool `PoolAt` fixes (`PoolReady`'s). -/
structure PoolSite (T : Nat) (it cell : BitVec 64) (w0 : Nat) (σ : RtState) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  pub : PubPre T it cell w0 σ d
  tls : TlsScratch σ T tbs off lines d
  statM : ∀ q, Statics q → (d.get? q).isSome
  statOff : ∀ q, Statics q → OffRt σ T tbs off lines q
  itOff : OffRt σ T tbs off lines it
  cellOff : ∀ i < 8, OffRt σ T tbs off lines (cell + BitVec.ofNat 64 i)
  pool : 2 ≤ T → ∃ p wp, PoolPre p wp T it cell σ d ∧
    ∀ q, PoolMem p wp T d q → OffRt σ T tbs off lines q
  poolLive : 2 ≤ T → ∃ p wp, PoolAt p wp T d ∧ PoolLive σ p wp T d

end

end ProverX64V3Clmul.Runtime
