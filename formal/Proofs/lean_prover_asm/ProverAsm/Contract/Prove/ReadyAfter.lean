module

public import ProverAsm.Contract.Prove.ReadyShared
import ProverAsm.Heavy

/-!
# The ready state after a dispatch

A dispatch leaves the pool between two dispatches again, but the workers' scratches may have other lines: it frees the old ones and allocates new ones.

- `LinesMoved`: the ready state's memory with the new lines in the place of the old ones;
- `DispStill`: the bytes of the ready state that no dispatch writes: the statics that a call reads, `TABLES`' buffers, the dispatcher's `WORKER_ID` and
  `SPAWN_HOOKS`;
- **`ReadyState.dispatched`**: the ready state after the dispatch, from the pool there and `DispStill`'s bytes unchanged.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

@[expose] public section

/-- A byte of the scratches' lines. -/
def InLines (lines : Nat → BitVec 64 × Nat) (T : Nat) (q : BitVec 64) : Prop := ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q

/-- **The memory `M` with the lines `l'` in the place of `l`.** -/
def LinesMoved (M : BitVec 64 → Prop) (l l' : Nat → BitVec 64 × Nat) (T : Nat) (q : BitVec 64) : Prop := (M q ∧ ¬ InLines l T q) ∨ InLines l' T q

/-- **What no dispatch writes of the ready state in `d`.** -/
def DispStill [Kraken.Labels] (tb cell : BitVec 64) (d : DataMem) (q : BitVec 64) : Prop :=
  (∃ l ∈ readyStatics, InRange (addrOf l.1) l.2 q) ∨ InRegions (gPowBlocks d) q ∨ InRange cell 8 q ∨ InRange (spawnHooksCell tb) 16 q

end

public section

variable [Kraken.Labels] {σ σ' : RtState} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {d d' : DataMem} {T : Nat} {p wp : BitVec 64}
  {sc : Scratches} {l' : Nat → BitVec 64 × Nat}

/-- **The ready state after a dispatch.** `hready`, `hpl`: the pool there. `hpm`: its memory was the pool's or a thread's record before; `hlines`: the new lines are
off `Still`; `hown`: the dispatcher's thread-locals are in no block that was live; `hit`: `IN_TASK` is clear. -/
theorem ReadyState.dispatched (hr : ReadyState σ tb cell off M d) (hn : PoolNames σ tb cell off M d T p wp sc) (hT : 2 ≤ T)
    (hq : Quiet σ σ' d d' (DispStill tb cell d)) (hready : PoolReady σ' T p wp cell { sc with lines := l' } d')
    (hpl : PoolPlaces σ' T p wp cell { sc with lines := l' } d')
    (hpm : ∀ q, PoolMem p wp T d' q → PoolMem p wp T d q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q)
    (hlines : ∀ q, InLines l' T q → ¬ Still tb d q) (hown : ∀ q, OwnThread tb cell off q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hst : PoolStatics σ' d') (hit : ProverAsm.Runtime.WordAt d' (tb + addrOf inTaskDtpoffLabel) 1 0) :
    ReadyState σ' tb cell off (LinesMoved M sc.lines l' T) d' := by
  obtain ⟨htb, hoff, hp, hpl0, hin⟩ := hn
  have pl := hpl0 hT
  have tls := hp.1.2.2.2.1
  have lineLive : ∀ {i q}, i < T → InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → lineBlock (sc.lines i) ∈ σ.live := fun {i q} hi hq ↦
    (tls i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq)
  have stat : ∀ {l : Label × Nat}, l ∈ readyStatics → ∀ q, InRange (addrOf l.1) l.2 q → DispStill tb cell d q := fun hl q hx ↦ .inl ⟨_, hl, hx⟩
  have hgp : gPowBlocks d' = gPowBlocks d := gPowBlocks_same fun _ hi ↦ hq.same _ (stat (l := (gPowTablesLabel, 56)) (by decide +kernel) _ (inRange_add hi))
  -- where the pool's bytes are
  have word : ∀ i < T, ∀ q, ThreadWord sc.tbs i q → M q ∧ ¬ InLines sc.lines T q ∧ ¬ Still tb d q := fun i hi q hx ↦
    ⟨(hin q (.inr (.inr (.inl ⟨i, hi, hx⟩)))).1, fun ⟨j, hj, hy⟩ ↦ (tls i hi).2.2.2.2.2.2 q (.inr hx) _ (lineLive hj hy) hy,
      (hin q (.inr (.inr (.inl ⟨i, hi, hx⟩)))).2⟩
  have cellb : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → M q ∧ ¬ InLines sc.lines T q ∧ ¬ Still tb d q :=
    fun i hi q hx ↦
      have h1 := hin q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩))
      ⟨h1.1, fun ⟨j, hj, hy⟩ ↦ (tls i hi).2.2.2.2.2.2 q (.inl hx) _ (lineLive hj hy) hy, h1.2⟩
  have thr : ∀ i, 0 < i → i < T → ∀ q, InRange (σ.thr i) threadBytes q → M q ∧ ¬ InLines sc.lines T q ∧ ¬ Still tb d q := fun i h0 hi q hx ↦
    have h1 := hin q (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl hx⟩⟩)))
    ⟨h1.1, fun ⟨j, hj, hy⟩ ↦ (pl.lines j hj q hy).2 i h0 hi hx, h1.2⟩
  have mem : ∀ q, PoolMem p wp T d q → M q ∧ ¬ InLines sc.lines T q ∧ ¬ Still tb d q := fun q hx ↦
    have h1 := hin q (.inl hx)
    ⟨h1.1, fun ⟨j, hj, hy⟩ ↦ (pl.lines j hj q hy).1 hx, h1.2⟩
  have old : ∀ {q}, M q ∧ ¬ InLines sc.lines T q ∧ ¬ Still tb d q → LinesMoved M sc.lines l' T q ∧ ¬ Still tb d q :=
    fun ⟨h1, h2, h3⟩ ↦ ⟨.inl ⟨h1, h2⟩, h3⟩
  have late : ∀ q, LateOwn σ T sc.tbs q → LinesMoved M sc.lines l' T q ∧ ¬ Still tb d q := fun q hx ↦ by
    rcases hx with ⟨i, h0, hi, hx | ⟨l, hl, hx⟩⟩ | ⟨i, h0, hi, hx⟩
    · exact old (thr i h0 hi q hx)
    · exact old (word i hi q (.inr ⟨h0, l, hl, hx⟩))
    · exact old (word i hi q (.inl hx))
  have warm : PoolWarm σ' tb cell off (LinesMoved M sc.lines l' T) d' := by
    refine ⟨T, p, wp, { sc with lines := l' }, htb, hoff, hready, fun _ ↦ hpl, fun q hx ↦ ?_⟩
    unfold Still
    rw [hgp]
    rcases hx with hx | ⟨r, hr', hx⟩ | ⟨i, hi, hx⟩ | ⟨-, hx⟩
    · exact (hpm q hx).elim (fun hx ↦ old (mem q hx)) fun ⟨i, h0, hi, hx⟩ ↦ old (thr i h0 hi q hx)
    · obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
      have hi := List.mem_range.1 hi
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact old (cellb i hi q hx)
      · rw [List.mem_singleton.1 hr'] at hx
        exact ⟨.inr ⟨i, hi, hx⟩, hlines q ⟨i, hi, hx⟩⟩
    · exact old (word i hi q hx)
    · refine late q ?_
      unfold LateOwn at hx ⊢
      rwa [hq.threads.2] at hx
  exact
    { topology := by
        have htop := stat (l := (topologyLabel, 24)) (by decide +kernel)
        rcases hr.topology with h | ⟨T, hT, h⟩
        · exact .inl (hq.wordAt (N := 24) h (by decide) htop)
        · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦ hq.same _ (htop _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide))))⟩
      pool := .inr warm
      starts := hst
      tables := gPowTables_step hr.tables hq (stat (l := (gPowTablesLabel, 56)) (by decide +kernel)) fun q hx ↦ .inr (.inl hx)
      tablesMem := fun q hx ↦ by
        rw [hgp] at hx
        exact .inl ⟨hr.tablesMem q hx, fun ⟨i, hi, hy⟩ ↦ (hin q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, hy⟩))).2 (.inl hx)⟩
      panic := hq.word hr.panic (stat (l := (globalPanicCountLabel, 8)) (by decide +kernel))
      env := hq.word hr.env fun q hx ↦ stat (l := (envLockLabel, 12)) (by decide +kernel) q (Nat.lt_of_lt_of_le hx (by decide))
      random := by
        have hdev : ∀ q, InRange (addrOf hrkDevice) 4 q → DispStill tb cell d q := fun q hx ↦
          stat (l := (hrkDevice, 8)) (by decide +kernel) q (Nat.lt_of_lt_of_le hx (by decide))
        obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := hr.random
        exact ⟨⟨a, ha, hq.word h1 (stat (l := (hrkAvail, 1)) (by decide +kernel))⟩, ⟨b, hb, hq.word h2 (stat (l := (hrkInsecure, 1)) (by decide +kernel))⟩,
          h3.imp (fun h ↦ hq.word h hdev) fun h ↦ hq.word h hdev⟩
      inTask := hit
      thread := fun q hx ↦ .inl ⟨hr.thread q hx, fun ⟨i, hi, hy⟩ ↦ hown q hx _ (lineLive hi hy) hy⟩ }

end

#guard_axioms ReadyState.dispatched

end ProverAsm.Contract.Prove.EntryImage
