module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Heavy

/-!
# The pool before its setup

A run finds `POOL` not set up until a dispatch has two tasks on two threads or more. `PoolFresh` is what such
a dispatch's setup (`PoolInitSpec`) and a closure run in place need of it, and `PoolState` the pool a call may
find, by the count `Tv` of the workers that exist: all `T` where the pool is ready, only the dispatcher where it
is not set up. With one thread the two agree: a pool not set up is ready (`PoolReady.of_fresh_one`), since
`PoolReady` states a pool for two threads or more only.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- **`POOL` not set up**, with the runtime at `σ`: its `Once` word not complete, no thread panicked, its 16 bytes
data memory, not wrapping, apart from the GOT slots; the dispatcher's `WORKER_ID` at `cell` holding `0`; and its
`SCRATCH`, the one worker's (`TlsScratch`, `CellsGot`). `sc.tbs i` and `sc.lines i` for `0 < i` are not read. -/
def PoolFresh (σ : RtState) (cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop :=
  PoolUninit d ∧ NoPanic d ∧ Mapped d (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
    GotApart (addrOf poolLabel) 16 ∧ cell = sc.tbs 0 + addrOf workerIdDtpoffLabel ∧ NoWrap cell 8 ∧
    WordAt d cell 8 0 ∧ TlsScratch σ 1 sc.tbs sc.off sc.lines d ∧ CellsGot 1 sc.tbs sc.off

/-- **The pool a call that dispatches may find**, `T` threads, `Tv` workers that exist: ready, or not set up with
two threads or more. `T < 2 ^ 64` is open: `TopologyAt` does not bound the sum of its two words, and the code adds
them modulo `2 ^ 64`. Producer: a bound in `TopologyAt` (a trusted change, not decided). -/
def PoolState (σ : RtState) (T Tv : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop :=
  (Tv = T ∧ PoolReady σ T pool wp cell sc d) ∨
    (Tv = 1 ∧ 2 ≤ T ∧ T < 2 ^ 64 ∧ TopologyAt T d ∧ PoolFresh σ cell sc d)

end

public section

variable [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem}

omit [Kraken.Labels] in
/-- With one thread there is no pool memory. -/
theorem not_poolMem_one (q : BitVec 64) : ¬ PoolMem pool wp 1 d q := fun h ↦ absurd h.1 (by decide)

/-- **With one thread a pool not set up is ready**, whatever `pool` and `wp` are. -/
theorem PoolReady.of_fresh_one (ht : TopologyAt 1 d) (h : PoolFresh σ cell sc d) :
    PoolReady σ 1 pool wp cell sc d := by
  obtain ⟨-, hnp, hmap, -, -, hcell, hnw, hw, htls, hgot⟩ := h
  exact ⟨⟨ht, fun h2 ↦ absurd h2 (by decide), hw, htls, hcell, hnw,
    fun h2 ↦ absurd h2 (by decide), fun i hi ↦ hmap i (Nat.lt_of_lt_of_le hi (by decide)), hnp⟩, hgot,
    fun h2 ↦ absurd h2 (by decide), fun h2 ↦ absurd h2 (by decide)⟩

end

#guard_axioms not_poolMem_one
#guard_axioms PoolReady.of_fresh_one

end ProverAsm.Runtime
