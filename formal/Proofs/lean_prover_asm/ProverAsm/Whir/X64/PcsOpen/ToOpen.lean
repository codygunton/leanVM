module

public import ProverAsm.Whir.X64.PcsOpen.OpenCall
public import ProverAsm.Whir.X64.PcsOpen.Keep
public import ProverAsm.Contract.Whir.PcsEntry
import ProverAsm.Contract.Commit.MerklePre
import ProverX64V3Clmul.Runtime.HoleDispatch

/-!
# `pcs::open`: what the run up to the opening leaves as it was

`Ctx` has the run from the entry of `pcs::open` to its call of the opening as the heap sees it: allocations, and the one block that is freed. `Fixed0` bytes are those that neither the heap nor the stack has:
they are as at the entry (`Ctx.same`). So the pool is ready as before (`Ctx.dispatch`), and the opening's read-only data, the shared memory and the caller's data are in place.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen

@[expose] public section

/-- The caller's regions and blocks without the old point's. -/
def callerRs (a : PcsOpenArgs) : List (BitVec 64 × Nat) := a.regions ++ a.owned ++ a.psBufs.blocks

/-- **The run from the entry `m0` to the state `d`**: the runtime at `σ`, the blocks `new` allocated, the old point's freed. -/
structure Ctx [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m0 : MachineData) (new : List (BitVec 64 × Nat)) (txt : List (BitVec 64 × List UInt8)) (σ : RtState) (d : MachineData) : Prop where
  entry : PcsEntry rt S σ0 T pool wp tb cell sc a m0
  heap : Heap rt σ0 m0 (scratchRet m0 S) [a.oodBlock m0.dmem] new txt σ d

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {σ : RtState} {d : MachineData}

/-- A byte of data memory that is neither the runtime's, nor the old point's, nor the stack's. -/
structure Still (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (q : BitVec 64) : Prop where
  mapped : (m0.dmem.get? q).isSome
  own : ¬ σ0.own q
  old : ¬ InRange (a.oodBlock m0.dmem).1 (a.oodBlock m0.dmem).2 q
  stack : ¬ scratchRet m0 S q

omit [Kraken.Labels] in
theorem Still.base {q : BitVec 64} (h : Still S σ0 a m0 q) : ¬ HeapBase σ0 m0 [a.oodBlock m0.dmem] q := by
  rintro (h1 | h1 | ⟨b, hb, h1⟩)
  · exact h.own h1
  · have := h.mapped
    rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
  · rw [List.mem_singleton.mp hb] at h1; exact h.old h1

variable (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d)
include C

theorem Ctx.same {q : BitVec 64} (h : Still S σ0 a m0 q) : d.dmem.get? q = m0.dmem.get? q := C.heap.mem h.base h.stack

/-- Such a byte is not the runtime's later. -/
theorem Ctx.not_own {q : BitVec 64} (h : Still S σ0 a m0 q) : ¬ σ.own q := fun ho => h.base (C.heap.own q ho)

/-- It is in no new block. -/
theorem Ctx.not_new {q : BitVec 64} (h : Still S σ0 a m0 q) : ¬ InRegions new q := fun ⟨b, hb, hq⟩ => h.base (C.heap.base b hb q hq)

omit [Kraken.Labels] C in
theorem old_mem : a.oodBlock m0.dmem ∈ a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks := by simp

theorem Ctx.shared0 : SharedApart σ0 S pool wp T cell sc (a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks) m0 [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := C.entry.pre
  exact h

theorem Ctx.ready0 : PoolReady σ0 T pool wp cell sc m0.dmem := C.entry.pre.2.1
theorem Ctx.rt0 : RtPre rt S σ0 m0 := C.entry.pre.1

/-- What a dispatch reads and its threads use is data memory. -/
theorem Ctx.shared_mapped {q : BitVec 64} (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : (m0.dmem.get? q).isSome := by
  have hP := C.ready0
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · exact PoolReady.reads_mapped hP (.inl hq)
  · have hb := ((hP.1.2.2.2.2.2.2.1 hT).2.2.1 i hi ho).1
    obtain ⟨j, hj, rfl⟩ := exists_off (b := (threadOf m0.dmem wp i, threadBytes)) hq
    exact (C.rt0.2.2.1.2.2 _ hb).1 j hj
  · exact (PoolReady.tlsByte hP hi (.inr (.inl hq))).1
  · exact (C.shared0.2.2.2.2.2 hT).1 q (.inl hq)

/-- **They stay as they are.** -/
theorem Ctx.shared_still {q : BitVec 64} (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : Still S σ0 a m0 q := by
  obtain ⟨h1, h2, -, h4⟩ := C.shared0.2.2.2.1 q hq
  exact ⟨C.shared_mapped hq, h2, fun h => h4 ⟨_, List.mem_append_right _ old_mem, h⟩, h1⟩

/-- A byte of a worker's thread-local storage is in no live block. -/
theorem Ctx.tls_live {i : Nat} (hi : i < T) {q : BitVec 64} (hq : TlsByte sc i q) : ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q := (C.ready0.1.2.2.2.1 i hi).2.2.2.2.2.2 q hq

theorem Ctx.old_live : a.oodBlock m0.dmem ∈ σ0.live := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := C.entry.pre
  exact h

theorem Ctx.lines_old (i : Nat) (hi : i < T) (h0 : 0 < (sc.lines i).2) : lineBlock (sc.lines i) ∉ [a.oodBlock m0.dmem] := fun h => by
  have hsp : ScratchPre T sc (a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks ++ tableRegions (openTables ++ pcsOpenTables ++ calleeTables)) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := C.entry.pre
    exact h
  have hin : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (lineBlock (sc.lines i)).1 := inRange_self (by show 0 < 64 * _; omega)
  exact hsp _ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩ ⟨a.oodBlock m0.dmem, by simp, List.mem_singleton.mp h ▸ hin⟩

/-- **The run as one that dispatches**: the pool is as ready as before. -/
theorem Ctx.dispatch : DispatchRt rt σ0 σ pool wp cell T sc [a.oodBlock m0.dmem] sc.lines m0 d := by
  have hoff : ∀ p, InRegions (sc.regions T) p → ¬ scratchRet m0 S p := C.entry.pre.2.2.2.2.2.2.2.2.2.2.2.1
  refine C.heap.dispatchRt C.ready0 (fun q hq => ?_) C.lines_old (fun i hi q hq ⟨b, hb, h⟩ => C.tls_live hi hq b (List.mem_singleton.mp hb ▸ C.old_live) h) (fun q hq h => ?_) (fun i h0 hi h => ?_) fun q ⟨i, h0, hi, hq⟩ => ?_
  · rcases hq with hq | ⟨i, hi, hq⟩
    · have h := C.shared_still (.inl hq)
      exact ⟨h.own, h.stack, fun ⟨b, hb, h'⟩ => h.old (List.mem_singleton.mp hb ▸ h')⟩
    · exact ⟨(PoolReady.tlsByte C.ready0 hi (.inl hq)).2, hoff q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩, fun ⟨b, hb, h⟩ => C.tls_live hi (.inl hq) b (List.mem_singleton.mp hb ▸ C.old_live) h⟩
  · obtain ⟨b, hb, h'⟩ := h
    exact (C.shared_still (.inl (.inl hq))).old (List.mem_singleton.mp hb ▸ h')
  · have hs : StartMem σ0 T sc.tbs (σ0.thr i) := .inl ⟨i, h0, hi, .inl (inRange_self (by decide : 0 < threadBytes))⟩
    exact (C.shared_still (.inr (.inr ⟨by omega, hs⟩))).old (List.mem_singleton.mp h ▸ inRange_self (show 0 < (σ0.thr i, threadBytes).2 from (by decide : 0 < threadBytes)))
  · have h := C.shared_still (.inr (.inl ⟨i, hi, .inr hq⟩))
    exact ⟨h.own, h.stack, fun ⟨b, hb, h'⟩ => h.old (List.mem_singleton.mp hb ▸ h')⟩

/-- **The workers' array is as it was.** -/
theorem Ctx.array (hT : 2 ≤ T) (q : BitVec 64) (hq : InRange wp (workerBytes * T) q) : d.dmem.get? q = m0.dmem.get? q := C.same (C.shared_still (.inl (.inl ⟨hT, .inr (.inl hq)⟩)))

theorem Ctx.poolMem {q : BitVec 64} : PoolMem pool wp T d.dmem q ↔ PoolMem pool wp T m0.dmem q := ProverX64V3Clmul.Runtime.poolMem_congr_of C.array q

/-- **What a dispatch reads and its threads use is the same.** -/
theorem Ctx.shared {q : BitVec 64} (hq : DispatchReads pool wp T cell d.dmem q ∨ WorkerMem σ wp T sc.tbs d.dmem q) : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q := by
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · exact .inl (hq.imp_left C.poolMem.mp)
  · refine .inr (.inl ⟨i, hi, .inl ⟨hT, h0, ?_, ?_⟩⟩)
    · exact ho.of_agree fun j hj => (C.array hT _ (entry_inRange hi (by unfold workerOnce workerBytes; omega))).symm
    · rwa [show threadOf m0.dmem wp i = threadOf d.dmem wp i from congrArg _ (wordOf_congr fun j hj => (C.array hT _ (entry_inRange (o := 0) hi (by unfold workerBytes; omega))).symm)]
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · refine .inr (.inr ⟨hT, ?_⟩)
    unfold StartMem at *
    rwa [C.heap.thr.2] at hq

end
end
end ProverAsm.Whir.X64.PcsOpen
