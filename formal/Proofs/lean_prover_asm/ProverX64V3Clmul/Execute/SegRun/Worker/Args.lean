module

public import ProverX64V3Clmul.Execute.SegRun.Worker.LoopB

/-!
# The segment worker (x86-64): `Prediction::args`' precondition

Inside a segment the prediction and its arguments are as at the entry (`Mid.predAt`,
`Mid.argsAt`), as `Prediction::args`' precondition reads them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] in
theorem Call.ha_mem : (c.ha.ptr, 48 * c.p.args.length) ∈ c.reads := by
  simp [Call.reads, workerReads]

section
variable (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
  {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d) (h2 : cc < c.hi)
include he h h2

/-- **A word of a region the worker reads**, at any address `R.1 + o`. -/
theorem Mid.wordAt {R : Region} (hR : R ∈ c.reads) {a : BitVec 64} {o n v : Nat}
    (ha : a = R.1 + BitVec.ofNat 64 o) (ho : o + n ≤ R.2) (hw : WordAt c.m0.dmem a n v) :
    WordAt d.dmem a n v := by
  subst ha
  exact h.word he h2 hR ho hw

/-- A `Vec`'s header in a region the worker reads. -/
theorem Mid.vecHdr {R : Region} (hR : R ∈ c.reads) {a : BitVec 64} {o : Nat}
    (ha : a = R.1 + BitVec.ofNat 64 o) (ho : o + 24 ≤ R.2) {hv : VecHdr} {len : Nat}
    (hw : VecHdrAt c.m0.dmem a hv len) : VecHdrAt d.dmem a hv len := by
  subst ha
  refine ⟨h.wordAt he h2 hR rfl (by omega) hw.1, h.wordAt he h2 hR (o := o + 8) ?_ (by omega)
    hw.2.1, h.wordAt he h2 hR (o := o + 16) ?_ (by omega) hw.2.2.1, hw.2.2.2⟩
  · rw [addr_add]
  · rw [addr_add]

/-- **The prediction is as at the entry.** -/
theorem Mid.predAt : PredAt d.dmem c.E.pr c.hc c.hd c.p := by
  have hP := he.pred
  have z : c.E.pr = c.E.pr + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  refine ⟨h.vecHdr he h2 Call.pr_mem z (by simp [predBytes]) hP.cursors, fun i hi ↦ ?_,
    h.wordAt he h2 Call.pr_mem (o := 24) rfl (by simp [predBytes]) hP.fp,
    h.wordAt he h2 Call.pr_mem (o := 28) rfl (by simp [predBytes]) hP.nextFree,
    h.vecHdr he h2 Call.pr_mem (o := 32) rfl (by simp [predBytes]) hP.dcurs, fun i hi ↦ ?_,
    h.wordAt he h2 Call.pr_mem (o := 80) rfl (by simp [predBytes]) hP.pc,
    h.wordAt he h2 Call.pr_mem (o := 84) rfl (by simp [predBytes]) hP.stream,
    h.wordAt he h2 Call.pr_mem (o := 88) rfl (by simp [predBytes]) hP.stride,
    h.wordAt he h2 Call.pr_mem (o := 92) rfl (by simp [predBytes]) hP.dnf⟩
  · exact h.wordAt he h2 Call.hc_mem (o := 8 * i) rfl (by simp only; omega) (hP.cursor i hi)
  · exact h.wordAt he h2 Call.hd_mem (o := 8 * i) rfl (by simp only; omega) (hP.dcur i hi)

/-- **A cell in a region the worker reads is as at the entry.** -/
theorem Mid.cellAt {R : Region} (hR : R ∈ c.reads) {o : Nat} (ho : o + 32 ≤ R.2) {x : Cell}
    (hw : CellAt c.m0.dmem (R.1 + BitVec.ofNat 64 o) x) :
    CellAt d.dmem (R.1 + BitVec.ofNat 64 o) x :=
  cellAt_of_same hw fun i hi ↦ h.read he h2 (.inl ⟨R, hR, by
    rw [addr_add]; exact inRange_of_lt _ (by simp only [cellBytes] at hi; omega)⟩)

/-- **The prediction's arguments are as at the entry.** -/
theorem Mid.argsAt : ArgsAt d.dmem (c.E.pr + 56#64) c.ha c.p.args := by
  have hA := he.args
  refine ⟨h.vecHdr he h2 Call.pr_mem (o := 56) rfl (by simp [predBytes]) hA.hdr, fun i hi ↦ ?_,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact h.cellAt he h2 Call.ha_mem (o := 48 * i) (by simp only; omega) (hA.cell i hi)
  · exact h.wordAt he h2 Call.ha_mem (o := 48 * i + 32) rfl (by simp only; omega) (hA.off i hi)
  · exact h.wordAt he h2 Call.ha_mem (o := 48 * i + 40) rfl (by simp only; omega) (hA.ratio i hi)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
