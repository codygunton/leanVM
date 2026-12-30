module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Contract.Prove.ReadyNames
public import ProverAsm.Contract.Prove.WarmRestart
public import ProverAsm.Contract.Runtime.PoolSetup
import ProverAsm.Heavy

/-!
# What the dispatches of a call may write is shared memory

- `DispatchWr`: the memory that a call's dispatches may write, by the state at the call's entry: the frame of a return (`ReturnW`) for the pool `P` that memory shows, what
  the pool's setup writes, and the dispatcher's `IN_TASK`;
- `PoolSt.At.tls`: the calling thread's block;
- `poolSt_shared`: the storage of the pool is in the shared memory, for each `P` that memory shows;
- `dispatchWr_shared`: all of `DispatchWr` is.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)

/-- **What the dispatches of a call may write**, at an entry with the memory `d`, the runtime at `σ`, the pool `P` and `T` threads. -/
@[expose] public def DispatchWr [Kraken.Labels] (σ : RtState) (tb : BitVec 64) (P : PoolSt) (d : DataMem) (T : Nat) (q : BitVec 64) : Prop :=
  ReturnW σ tb P d q ∨ PoolWrites tb T q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q

public section

variable [Kraken.Labels] {σ σs : RtState} {tb cell : BitVec 64} {off T : Nat} {H : BitVec 64 → Prop} {ms : MachineData} {d : DataMem} {P : PoolSt} {q : BitVec 64}

/-- A pool that is ready has a thread. -/
private theorem ready_pos {pool wp : BitVec 64} {sc : Scratches} (h : PoolReady σ T pool wp cell sc d) : 0 < T := by
  obtain ⟨_, _, -, -, -, -, h1⟩ := h.1.1
  exact h1

/-- The calling thread's block is the runtime's record of it. -/
theorem PoolSt.At.tls (h : P.At σ tb cell off d) : σ.tls 0 = tb := by
  cases P with
  | cold line => exact (h.2 0 Nat.one_pos).2.2.2.2.1
  | warm T pool wp sc => exact (h.2.2.1.2.2.2.1 0 (ready_pos h.2.2)).2.2.2.2.1.trans h.1

/-- **The storage of the pool is in the shared memory**: memory shows one pool, so `P` is the pool of the ready state. -/
theorem poolSt_shared (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hP : P.At σ tb cell off d) (hq : P.mem σ d q) : H q := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  have hM : ∀ p, M p → H p := fun p hp ↦ (hH p).2 (.inl (.inl hp))
  -- the calling thread's line, which `SCRATCH` names
  have line : ∀ l, ScratchAt d (scratchCell tb off) l → ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → M p := fun l hl p hp ↦ by
    rcases hv.ready.pool with hc | ⟨T, pool, wp, sc, h1, h2, h3, -, h4⟩
    · obtain ⟨l', hs, hm⟩ := hc.scratch
      obtain rfl := scratchAt_unique hl (hs 0 Nat.one_pos).1
      exact (hm p hp).1
    · have hT := ready_pos h3
      have hs := (h3.1.2.2.2.1 0 hT).1
      rw [h1, h2] at hs
      rw [scratchAt_unique hl hs] at hp
      exact (h4 p (.inr (.inl ⟨_, List.mem_flatMap.2 ⟨0, List.mem_range.2 hT, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, hp⟩))).1
  cases P with
  | cold l => exact hM q (line l (hP.2 0 Nat.one_pos).1 q hq)
  | warm T pool wp sc =>
    obtain ⟨h1, h2, h3⟩ := hP
    by_cases hT : 2 ≤ T
    · -- a pool with workers is set up, and it is the ready state's
      rcases hv.ready.pool with hc | ⟨T', pool', wp', sc', k1, k2, k3, k4, k5⟩
      · exact absurd (hc.once.2.symm.trans (h3.1.2.1 hT).pool.2.1.2) (by decide)
      obtain ⟨rfl, rfl, rfl, eo, hs⟩ := PoolNames.unique h3 h2 (M' := M) ⟨k1, k2, k3, k4, k5⟩ hT
      refine hM q (k5 q ?_).1
      rcases hq with hq | ⟨r, hr, hq⟩ | ⟨i, h0, hi, hq⟩ | ⟨-, ⟨i, h0, hi, hq⟩ | ⟨i, h0, hi, hq⟩⟩
      · exact .inl hq
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
        rw [← (hs i (List.mem_range.1 hi)).1, ← (hs i (List.mem_range.1 hi)).2, ← eo] at hr
        exact .inr (.inl ⟨r, List.mem_flatMap.2 ⟨i, hi, hr⟩, hq⟩)
      · unfold ThreadWord at hq
        rw [← (hs i hi).1] at hq
        exact .inr (.inr (.inl ⟨i, hi, hq⟩))
      · rw [← (hs i hi).1] at hq
        exact .inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, hq⟩⟩))
      · rw [← (hs i hi).1] at hq
        exact .inr (.inr (.inr ⟨hT, .inr ⟨i, h0, hi, hq⟩⟩))
    · -- one thread: only its scratch
      rcases hq with hq | ⟨r, hr, hq⟩ | ⟨i, h0, hi, -⟩ | ⟨h, -⟩
      · exact absurd hq.1 hT
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
        have hi := List.mem_range.1 hi
        obtain rfl : i = 0 := by omega
        have hs := (h3.1.2.2.2.1 0 hi).1
        rw [h1, h2] at hs hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hM q (hv.ready.thread q (.inl hq))
        · rw [List.mem_singleton.1 hr] at hq
          exact hM q (line _ hs q hq)
      · omega
      · exact absurd h hT

/-- **What the dispatches of a call may write is shared memory** of the call's entry. -/
theorem dispatchWr_shared (ho : ScratchDtpoff off) (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hP : P.At σ tb cell off d) (hq : DispatchWr σ tb P d T q) : H q := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  have stat : StatByte tb q → H q := fun hx ↦ (hH q).2 (.inl (.inr hx))
  rcases hq with (⟨w, hw, hin⟩ | ⟨w, hw, hin⟩ | hq) | (hq | ⟨-, hq⟩) | hq
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact image_shared (m := { ms with dmem := d }) ho h ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨l, proveImageAll_return.statics l hl, rfl⟩), hin⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact image_shared (m := { ms with dmem := d }) ho h ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨l, proveImageAll_return.locals l hl, rfl⟩), hin⟩
  · exact poolSt_shared h hP hq
  · exact stat (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq)
  · exact stat (.inr (.inr (.inr hq)))
  · exact (hH q).2 (.inl (.inl (hv.ready.thread q (.inr (.inr (.inl hq))))))

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.PoolSt.At.tls
#guard_axioms ProverAsm.Contract.Prove.EntryImage.poolSt_shared
#guard_axioms ProverAsm.Contract.Prove.EntryImage.dispatchWr_shared
