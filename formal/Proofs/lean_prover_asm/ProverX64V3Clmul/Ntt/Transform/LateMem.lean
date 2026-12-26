module

public import ProverAsm.Runtime.DispatchRt

/-!
# The threads' memory across calls that dispatch

With two threads or more a worker may start, or go to sleep, at any time after the pool's setup, and writes its own memory then
(`LateMem`). So the bytes that a call which dispatches may write for the pool are the pool's memory and this memory
(`PoolOrLate`, `DispatchMem`'s fourth part). After such a call the pool's memory may have grown by the records of workers that
started, which are in `LateMem`: `PoolOrLate` at the end is `PoolOrLate` at the call (`DispatchRt.poolLate`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {σ σ1 : RtState} {p wp cell : BitVec 64} {T : Nat} {tbs : Nat → BitVec 64}
  {sc : Scratches} {f : List (BitVec 64 × Nat)} {lines1 : Nat → BitVec 64 × Nat} {d : DataMem} {m m1 : MachineData}
  {q : BitVec 64}

/-- What the pool's threads write late is the threads' memory. -/
theorem workerMem_of_late (h2 : 2 ≤ T) (h : LateMem σ T tbs q) : WorkerMem σ wp T tbs d q :=
  h.elim (fun h ↦ .inr ⟨h2, .inl h⟩) fun ⟨i, _, hi, h⟩ ↦ .inl ⟨i, hi, .inr h⟩

/-- **The threads' memory is data memory** where the pool is ready for a dispatch. -/
theorem workerMem_mapped (h : PoolReady σ T p wp cell sc d) (hl : LiveApart σ d) (hs : StartReady σ T sc.tbs d)
    (hq : WorkerMem σ wp T sc.tbs d q) : (d.get? q).isSome := by
  obtain ⟨-, -, -, htls, -, -, hlive, -, -⟩ := h.1
  rcases hq with ⟨i, hi, ⟨h2, -, ho, hin⟩ | hw⟩ | ⟨h2, h'⟩
  · have := (hl.2.2 _ ((hlive h2).2.2.1 i hi ho).1).1 _ hin
    rwa [eq_add_off] at this
  · exact ((htls i hi).2.2.2.2.2.1 q (.inl hw)).1
  · exact (hs h2).1 q (h'.imp_right .inl)

/-- **What a dispatch may write for the pool**, from `d` with the threads at `σ`: the pool's memory, and with two threads or more what
the pool's threads write late. -/
abbrev PoolOrLate (σ : RtState) (p wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64) (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem p wp T d q ∨ 2 ≤ T ∧ LateMem σ T tbs q

/-- `PoolOrLate` is memory a dispatch reads or the threads' memory. -/
theorem PoolOrLate.work (h : PoolOrLate σ p wp T tbs d q) : DispatchReads p wp T cell d q ∨ WorkerMem σ wp T tbs d q :=
  h.imp .inl fun ⟨h2, h⟩ ↦ workerMem_of_late h2 h

theorem PoolOrLate.threads (hth : SameThreads σ σ1) (h : PoolOrLate σ1 p wp T tbs d q) : PoolOrLate σ p wp T tbs d q :=
  h.imp_right fun ⟨h2, h⟩ ↦ ⟨h2, lateMem_threads hth h⟩

/-- **The pool's and the threads' memory after a call that dispatches** was such memory at the call. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.poolLate (h : DispatchRt rt σ σ1 p wp cell T sc f lines1 m m1)
    (hq : PoolOrLate σ p wp T sc.tbs m1.dmem q) : PoolOrLate σ p wp T sc.tbs m.dmem q :=
  hq.elim (fun hq ↦ (h.2.2.2.1 q hq).imp_right fun ⟨i, h0, hi, hr⟩ ↦ ⟨hq.1, .inl (.inl ⟨i, h0, hi, .inl hr⟩)⟩) .inr

/-- **What a dispatch reads after a call that dispatches** it read at the call, or it is the threads' memory. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.reads (h : DispatchRt rt σ σ1 p wp cell T sc f lines1 m m1)
    (hq : DispatchReads p wp T cell m1.dmem q) : DispatchReads p wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q :=
  hq.elim (fun hq ↦ (h.poolLate (.inl hq)).work) fun hq ↦ .inl (.inr hq)

/-- **The threads' memory after a call that dispatches** was the threads' at the call: a worker that started since has its record. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.workerMem (h : DispatchRt rt σ σ1 p wp cell T sc f lines1 m m1)
    (hq : WorkerMem σ1 wp T sc.tbs m1.dmem q) : WorkerMem σ wp T sc.tbs m.dmem q := by
  have hth : SameThreads σ σ1 := h.2.2.2.2.2.2.2
  rcases hq with ⟨i, hi, ⟨h2, h0, ho, hin⟩ | hw⟩ | ⟨h2, hs | hg⟩
  · obtain ⟨-, -, -, -, -, -, hlive, -, -⟩ := h.2.2.1.1
    rw [((hlive h2).2.2.2 i h0 hi).2.2 ho, hth.2] at hin
    exact .inr ⟨h2, .inl (.inl ⟨i, h0, hi, .inl hin⟩)⟩
  · exact .inl ⟨i, hi, .inr hw⟩
  · refine .inr ⟨h2, .inl ?_⟩
    unfold StartMem at *
    rwa [hth.2] at hs
  · exact .inr ⟨h2, .inr hg⟩

/-- **What the threads write between claims** (`LateFree`: their memory, and their entries of the workers' array) is `PoolOrLate`. -/
theorem lateFree_poolLate (h2 : 2 ≤ T) (hP : PoolAt p wp T d) (hq : LateFree σ wp T tbs q) : PoolOrLate σ p wp T tbs d q := by
  rcases hq with h | ⟨i, -, hi, h⟩
  · exact .inr ⟨h2, h⟩
  · refine .inl ⟨h2, .inr (.inl ?_)⟩
    have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array hP).2
    have := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    unfold NoWrap workerBytes at hnw
    unfold InRange workerBytes at *
    bv_omega

end

end

end ProverX64V3Clmul.Ntt.Transform
