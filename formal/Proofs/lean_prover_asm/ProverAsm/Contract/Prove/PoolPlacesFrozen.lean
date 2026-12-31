module

public import ProverAsm.Contract.Prove.LeftCommit
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# The pool's places without the clause on what a set-up writes

`PoolPlaces` has four clauses. The fourth, `words`, says that the workers' thread-locals are off the statics that a set-up writes. Here are the forms with the first three only, and the
exact difference.

- `PoolPlacesFrozen`, `PoolWarmFrozen`, `ReadyStateFrozen`: `PoolPlaces`, `PoolWarm` and `ReadyState` without `words`;
- `SetupWordsOff`: `words` at each name of the pool that the state shows;
- **`poolPlaces_iff`, `poolWarm_iff`, `readyState_iff`**: the form with `words` is the form without it and `SetupWordsOff` (`WordsOff` for `PoolPlaces`);
- `SetupWordsOff.of_uninit`, `SetupWordsOff.one`: with no pool, and with one thread, `SetupWordsOff` holds;
- **`ReadyStateFrozen.of_uninit`**: so with no pool the two states are the same.

**Not proved**: `SetupWordsOff` for a pool that was set up before the call. `ReadyStateFrozen` does not say it: `KEYS` of the dispatcher, the state of `statx`, `OS_FUNCTIONS` and the statics
that a thread's start writes are in none of its clauses on the workers' thread-locals.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowBlocks GPowTablesAt)

@[expose] public section

variable [Kraken.Labels]

/-- **`PoolPlaces` without `words`.** -/
structure PoolPlacesFrozen (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop where
  start : StartApart σ T sc.tbs
  lines : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
    ¬ PoolMem pool wp T d q ∧ ∀ j, 0 < j → j < T → ¬ InRange (σ.thr j) threadBytes q
  cells : ∀ i, 0 < i → i < T → ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ PoolProg (sc.tbs 0) cell q

/-- **`PoolWarm` with `PoolPlacesFrozen`.** -/
def PoolWarmFrozen (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d ∧
    (2 ≤ T → PoolPlacesFrozen σ T pool wp cell sc d) ∧ ∀ p, PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨
      (∃ i < T, ThreadWord sc.tbs i p) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs p → M p ∧ ¬ Still tb d p

/-- **`ReadyState` with `PoolWarmFrozen`.** -/
structure ReadyStateFrozen (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop where
  topology : ProverAsm.Runtime.WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 ∨
    ∃ T < 2 ^ 64, TopologyAt T d
  pool : PoolCold σ tb cell off M d ∨ PoolWarmFrozen σ tb cell off M d
  starts : PoolStatics σ d
  tables : GPowTablesAt σ d
  tablesMem : ∀ p, InRegions (gPowBlocks d) p → M p
  panic : NoPanic d
  env : ProverAsm.Runtime.WordAt d (addrOf envLockLabel) 4 0
  random : RandomStatics d
  inTask : ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0
  thread : ∀ p, OwnThread tb cell off p → M p

/-- **The workers' thread-locals are off the statics that a set-up writes** (`WordsOff`), at each name of a pool with two threads or more that the memory `d` shows. It speaks of
addresses only. -/
def SetupWordsOff (σ : RtState) (tb cell : BitVec 64) (off : Nat) (d : DataMem) : Prop :=
  ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = off → PoolReady σ T pool wp cell sc d → 2 ≤ T → WordsOff T sc.tbs sc.off

end

public section

variable [Kraken.Labels] {σ : RtState} {tb cell : BitVec 64} {off T : Nat} {M : BitVec 64 → Prop} {d : DataMem} {pool wp : BitVec 64} {sc : Scratches}

/-- `PoolPlaces` is the three clauses and `WordsOff`. -/
theorem poolPlaces_iff : PoolPlaces σ T pool wp cell sc d ↔ PoolPlacesFrozen σ T pool wp cell sc d ∧ WordsOff T sc.tbs sc.off :=
  ⟨fun h ↦ ⟨⟨h.start, h.lines, h.cells⟩, h.words⟩, fun ⟨h, hw⟩ ↦ ⟨h.start, h.lines, h.cells, hw⟩⟩

/-- With no pool there is nothing to say. -/
theorem SetupWordsOff.of_uninit (hu : PoolUninit d) : SetupWordsOff σ tb cell off d := fun _ _ _ _ _ _ hr hT ↦
  absurd (hu.2.symm.trans (hr.1.2.1 hT).pool.2.1.2) (by decide)

/-- With one thread there are no workers. -/
theorem SetupWordsOff.one (ht : TopologyAt 1 d) : SetupWordsOff σ tb cell off d := fun _ _ _ _ _ _ hr hT ↦ by
  have := topologyAt_unique ht hr.1.1
  omega

/-- A warm pool with `words` has it at each of its names. -/
theorem PoolWarm.setupWords (h : PoolWarm σ tb cell off M d) : SetupWordsOff σ tb cell off d := fun _ _ _ _ _ ho hr hT ↦
  (h.places hr ho hT).words

/-- `PoolWarm` is `PoolWarmFrozen` and `SetupWordsOff`. -/
theorem poolWarm_iff : PoolWarm σ tb cell off M d ↔ PoolWarmFrozen σ tb cell off M d ∧ SetupWordsOff σ tb cell off d := by
  refine ⟨fun h ↦ ⟨?_, h.setupWords⟩, fun ⟨h, hw⟩ ↦ ?_⟩
  · obtain ⟨T, pool, wp, sc, h1, h2, h3, h4, h5⟩ := h
    exact ⟨T, pool, wp, sc, h1, h2, h3, fun hT ↦ (poolPlaces_iff.mp (h4 hT)).1, h5⟩
  · obtain ⟨T, pool, wp, sc, h1, h2, h3, h4, h5⟩ := h
    exact ⟨T, pool, wp, sc, h1, h2, h3, fun hT ↦ poolPlaces_iff.mpr ⟨h4 hT, hw T pool wp sc h1 h2 h3 hT⟩, h5⟩

/-- **`ReadyState` is `ReadyStateFrozen` and `SetupWordsOff`.** -/
theorem readyState_iff : ReadyState σ tb cell off M d ↔ ReadyStateFrozen σ tb cell off M d ∧ SetupWordsOff σ tb cell off d := by
  refine ⟨fun h ↦ ⟨⟨h.topology, h.pool.imp_right fun hp ↦ (poolWarm_iff.mp hp).1, h.starts, h.tables, h.tablesMem, h.panic, h.env, h.random, h.inTask, h.thread⟩, ?_⟩,
    fun ⟨h, hw⟩ ↦ ⟨h.topology, h.pool.imp_right fun hp ↦ poolWarm_iff.mpr ⟨hp, hw⟩, h.starts, h.tables, h.tablesMem, h.panic, h.env, h.random, h.inTask, h.thread⟩⟩
  exact h.pool.elim (fun hc ↦ .of_uninit hc.once) (·.setupWords)

/-- **With no pool the state without `words` is `ReadyState`.** -/
theorem ReadyStateFrozen.of_uninit (h : ReadyStateFrozen σ tb cell off M d) (hu : PoolUninit d) : ReadyState σ tb cell off M d :=
  readyState_iff.mpr ⟨h, .of_uninit hu⟩

end

#guard_axioms poolPlaces_iff
#guard_axioms readyState_iff
#guard_axioms ReadyStateFrozen.of_uninit

end ProverAsm.Contract.Prove.EntryImage
