module

public import ProverX64V3Clmul.Ntt.Gathered.ScrGrow

/-!
# `GatheredPass::run`'s task closure: the job's facts at the claim's end

`Ok.job_post`: a claim that ends with its scratch free (`Ok.release`) leaves the runtime, the live blocks and the
memory as `KeepsLiveJob` asks. The memory after it is the claim's effect `e` on the window, up to worker `0`'s
`SCRATCH` cell (`CellSame`), outside the claim's frame (`RtFrame`); every block newly live is a scratch line
(`NewLiveIn` with no `extra`), so the frame leaves out no block.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt (rtNow_iff)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base)

public section

namespace GCtx

variable [Host] {x : GCtx} (hx : x.Ok)
include hx

/-- **The job's facts at the claim's end**, for the memory `e` its effect gives: `e` is the claim's memory in the
window (`hwin`) and the entry's outside it (`he`). -/
theorem Ok.job_post {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len : Nat} {d : MachineData}
    (h : x.RunG D l len 0 d) {e : DataMem} (hwin : ∀ p, InRange x.w (8 * x.len) p → d.dmem.get? p = e.get? p)
    (he : SameOutside x.m0.dmem e (InRange x.w (8 * x.len))) :
    ∃ σ' lines', (∃ d', CellSame (x.tbs 0) x.off d' e ∧
        SameOutside d' d.dmem (RtFrame x.S x.σ0 σ' x.T x.lines lines' x.m0)) ∧
      HoleKept x.m0 d ∧ RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ' lines' x.m0 d ∧
      JobHeap σ' x.T x.tbs x.off lines' (fun _ ↦ []) d.dmem ∧ NewLiveIn x.σ0 σ' x.T x.lines lines' [] := by
  obtain ⟨σ', l', hst, -, hnl, hh⟩ := (rtNow_iff hx.scr).mpr ⟨l, len, h.rtIn⟩
  have hnone : ∀ p, ¬ NewLive x.σ0 σ' x.T x.lines (x.scr.linesW l') p := by
    rintro p ⟨b, hb, hn, hne, -⟩
    rcases hnl b hb hn with h' | ⟨i, hi, h'⟩
    · exact List.not_mem_nil h'
    · exact hne i hi h'
  refine ⟨σ', x.scr.linesW l', ⟨writeBytes e x.cell0
    (fun i ↦ (d.dmem.get? (x.cell0 + BitVec.ofNat 64 i)).getD 0) scratchCellBytes, fun p hp ↦ ?_, fun p hp ↦ ?_⟩,
    fun p hp hu ↦ hh p hp hu, hst, fun _ hb ↦ absurd hb List.not_mem_nil, hnl⟩
  · -- off the cell, the memory of the effect
    rw [get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right (show ¬ (p - x.cell0).toNat < scratchCellBytes from hp)]
  · rw [get?_writeBytes _ _ _ _ _ (by decide)]
    by_cases hc : InRange x.cell0 scratchCellBytes p
    · -- the cell's bytes, as the claim left them
      obtain ⟨ep, -⟩ := inRange_base hc
      rw [ite_eq_left (show (p - x.cell0).toNat < scratchCellBytes from hc), ep]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.kept _ (hx.cell_map hc))
      rw [hv]
      rfl
    · rw [ite_eq_right (show ¬ (p - x.cell0).toNat < scratchCellBytes from hc)]
      by_cases hw : InRange x.w (8 * x.len) p
      · exact hwin p hw
      · refine (h.wr p fun hr ↦ ?_).trans (he p hw).symm
        rcases hr with hr | hr | hr | hr
        · exact hp (.inl hr)
        · exact hc hr
        · exact hw hr
        · exact hp (.inr ⟨hr, hnone p⟩)

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
