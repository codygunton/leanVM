module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHead
public import ProverAsm.Contract.Prove.InTaskOff
public import ProverAsm.Contract.Prove.ImageListsAll

/-!
# `WorkerIdx` from the linked file (x86-64)

`WorkerIdx.of_link`: the facts on `WORKER_ID`'s `tls_index` hold in a linked file (`LinkOk`) whose index is in none of the thread's words and off what the call writes. `WorkerIdx.of_image`: the facts on `WORKER_ID`'s `tls_index` hold in a loaded image (`ImageLink`, `proveImageAll`) whose index is off what the call
writes, with any number of threads. The linker can make one index for the module, which the dispatch and the threads' code read too; no code writes it.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage (ImageLink LinkOk proveImageAll)
open ProverAsm.Statement.TranscriptTier (psSize InRegions)
open ProverX64V3Clmul.Mle.FillTab (DispAt)

public section

variable [Kraken.Labels] {c : Call} {tb : BitVec 64}

/-- **`WorkerIdx` in a linked file**: `hro` says of the index's bytes that they are data memory and that the call does not write them, `hcells` that they are not the thread's `WORKER_ID` or `SCRATCH`. -/
theorem WorkerIdx.of_link (hl : LinkOk proveImageAll) (hnw : NoWrap c.X.cell 8)
    (hcells : ∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → ¬ InRange c.X.cell 8 q ∧ ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q) (hX : DispAt c.X c.σ c.lines c.m0.dmem) (hth : 2 ≤ c.X.T → c.X.There c.σ c.lines c.m0.dmem)
    (h0 : c.X.tbs 0 = tb) (hit : c.X.it = tb + addrOf inTaskDtpoffLabel)
    (hro : ∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → (c.m0.dmem.get? q).isSome ∧ ¬ c.σ.own q ∧ ¬ scratchRet c.m0 (c.S + proveFrame) q ∧
      ¬ InRange (reg c.m0 .rdi) 48 q ∧ ¬ InRange (reg c.m0 .rdx) psSize q ∧ ¬ InRegions c.h.blocks q ∧ ¬ c.X.W c.lines c.m0.dmem q)
    (hw : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0) : WorkerIdx c := by
  have hmem : (addrOf workerIdTlsIndexLabel, 16) ∈ proveImageAll.fixed := List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨_, (show workerIdTlsIndexLabel ∈ proveImageAll.tls by decide +kernel), rfl⟩))
  have hcell0 : c.X.cell = tb + addrOf workerIdDtpoffLabel := by rw [hX.cellE, h0]
  have hRoT : ∀ {q}, InRange (addrOf workerIdTlsIndexLabel) 16 q → ThreadRo q := fun hq ↦ .inr ⟨_, by simp [threadTlsIndexes], hq⟩
  have hst : ∀ (l : Label) (n m : Nat), (l, m) ∈ proveImageAll.statics → n ≤ m → ∀ {q}, InRange (addrOf workerIdTlsIndexLabel) 16 q → ¬ InRange (addrOf l) n q :=
    fun l n m hm hn q hq hx ↦ hl.off _ hmem (addrOf l, m) (List.mem_map.mpr ⟨(l, m), hm, rfl⟩) q hq (Nat.lt_of_lt_of_le hx hn)
  have hused : ∀ {q}, InRange (addrOf workerIdTlsIndexLabel) 16 q → ¬ Used c.X c.lines c.m0.dmem q := fun {q} hq hu ↦ by
    have hW := (hro q hq).2.2.2.2.2.2
    have hc := (hcells q hq).1
    rcases hu with h | ((h | h | h) | h | h) | ⟨i, hi, h⟩ | ⟨i, hi, ⟨hT, h1, h2, h3⟩ | h⟩ | ⟨hT, h⟩
    · exact hW h
    · exact hst topologyLabel _ 24 (by decide +kernel) (by decide) hq h
    · exact hst poolLabel _ 16 (by decide +kernel) (by decide) hq h
    · exact hst globalPanicCountLabel _ 8 (by decide +kernel) (by decide) hq h
    · exact hW (.inr (.inl h))
    · exact hc h
    · rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact (hcells q hq).2 h
      · exact (hth (by omega)).cellRo i hi q h (hRoT hq)
    · have hr := ((hth hT).ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h1 hi
      rw [hr.2.2.1 h2] at h3
      exact hW (.inl ⟨hT, .inr (.inl (.inl ⟨i, h1, hi, .inl (by rw [← hX.thr]; exact h3)⟩))⟩)
    · rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact hc (by rw [hX.cellE]; exact h)
      · exact hW (.inl ⟨by omega, .inr (.inr ⟨i, h1, hi, h⟩)⟩)
    · exact hW (.inl ⟨hT, .inr (.inl h)⟩)
  have hin : ∀ i < 16, InRange (addrOf workerIdTlsIndexLabel) 16 (addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi ↦ inRange_of_lt _ hi
  refine ⟨fun i hi ↦ (hro _ (hin i hi)).1, hl.noWrap _ (List.mem_append_left _ hmem), hw, fun i hi ↦ ⟨?_, hused (hin i hi)⟩, ?_, ?_⟩
  · obtain ⟨-, r1, r2, r3, r4, r5, r6⟩ := hro _ (hin i hi)
    refine ⟨r1, r2, r3, r4, r5, r6, fun l hl' j hj hx ↦ hl.got _ (List.mem_append_left _ hmem) l hl' j hj ?_⟩
    rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hx]
    exact hin i hi
  · show c.X.cell = c.X.tb + BitVec.ofNat 64 c.X.dtp + addrOf workerIdDtpoffLabel
    have e : c.X.tb + BitVec.ofNat 64 c.X.dtp = tb := by
      have h : c.X.tb + BitVec.ofNat 64 c.X.dtp + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := hit
      rw [← BitVec.add_sub_cancel (c.X.tb + BitVec.ofNat 64 c.X.dtp) (addrOf inTaskDtpoffLabel), h, BitVec.add_sub_cancel]
    rw [e, hcell0]
  · exact hnw

/-- **`WorkerIdx` in a loaded image**, whose thread-locals are off the linked file's objects. -/
theorem WorkerIdx.of_image (hl : ImageLink proveImageAll tb) (hX : DispAt c.X c.σ c.lines c.m0.dmem) (hth : 2 ≤ c.X.T → c.X.There c.σ c.lines c.m0.dmem)
    (h0 : c.X.tbs 0 = tb) (hoff : ScratchDtpoff c.X.off) (hit : c.X.it = tb + addrOf inTaskDtpoffLabel)
    (hro : ∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → (c.m0.dmem.get? q).isSome ∧ ¬ c.σ.own q ∧ ¬ scratchRet c.m0 (c.S + proveFrame) q ∧
      ¬ InRange (reg c.m0 .rdi) 48 q ∧ ¬ InRange (reg c.m0 .rdx) psSize q ∧ ¬ InRegions c.h.blocks q ∧ ¬ c.X.W c.lines c.m0.dmem q)
    (hw : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0) : WorkerIdx c := by
  have hmem : (addrOf workerIdTlsIndexLabel, 16) ∈ proveImageAll.fixed := List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨_, (show workerIdTlsIndexLabel ∈ proveImageAll.tls by decide +kernel), rfl⟩))
  have hcellM : (tb + addrOf workerIdDtpoffLabel, 8) ∈ proveImageAll.cells tb := List.mem_map.mpr
    ⟨(workerIdDtpoffLabel, 8), (show (workerIdDtpoffLabel, 8) ∈ proveImageAll.locals by decide +kernel), rfl⟩
  have hscrM : (tb + addrOf scratchDtpoffLabel, scratchCellBytes) ∈ proveImageAll.cells tb := List.mem_map.mpr
    ⟨(scratchDtpoffLabel, scratchCellBytes), (show (scratchDtpoffLabel, scratchCellBytes) ∈ proveImageAll.locals by decide +kernel), rfl⟩
  have hcells := hl.cellsOff _ (List.mem_append_left _ hmem)
  have hcell0 : c.X.cell = tb + addrOf workerIdDtpoffLabel := by rw [hX.cellE, h0]
  refine .of_link hl.link (by rw [hcell0]; exact hl.cellsNoWrap _ hcellM) (fun q hq ↦ ⟨by rw [hcell0]; exact hcells _ hcellM q hq, fun h ↦ hcells _ hscrM q hq ?_⟩) hX hth h0 hit hro hw
  unfold scratchCell at h
  rwa [h0, show BitVec.ofNat 64 c.X.off = addrOf scratchDtpoffLabel from hoff] at h

end

#guard_axioms WorkerIdx.of_link
#guard_axioms WorkerIdx.of_image

end ProverX64V3Clmul.KeccakGkr.Prove
