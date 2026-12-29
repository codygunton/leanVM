module

public import ProverAsm.Contract.Prove.ColdStatics
public import ProverX64V3Clmul.Runtime.DispKit.InitInvPart
public import ProverX64V3Clmul.Runtime.DispKit.ColdHead
import ProverAsm.Heavy

/-!
# A dispatch's head in a process with no pool, `TOPOLOGY` detected

`headInvU_of_cold`: the facts that the path through `POOL`'s setup asks at a head (`HeadInvU`), from the cold state
(`ColdAt`) with `TOPOLOGY` detected:
it was so at the head, or the head's own call of `TOPOLOGY`'s setup did it (`TopoHead.cold`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage

public section

private theorem scr_in : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by decide +kernel

private theorem top_in : Obj.static (topologyLabel, 24) ∈ setupObjs := by decide +kernel

private theorem pool_in : Obj.static (poolLabel, 16) ∈ setupObjs := by decide +kernel

private theorem panic_in : Obj.static (globalPanicCountLabel, 8) ∈ setupObjs := by decide +kernel

private theorem it_in : Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs := by decide +kernel

private theorem scr_it : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ≠ .cell (inTaskDtpoffLabel, 1) :=
    by decide +kernel

variable [Kraken.Labels] {I : Image} {K : DispSite} {c : DispCtx} {σ : RtState} {tb : BitVec 64} {off : Nat}
    {line : BitVec 64 × Nat} {d : MachineData}

/-- **The head's facts in a process with no pool, `TOPOLOGY` detected.** -/
theorem headInvU_of_cold (h : ColdAt I c.rt σ tb off line d) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hc : HeadCold I K c σ tb off line d)
    (hit : WordAt d.dmem c.X.it 1 0) (ht : TopologyAt c.X.T d.dmem) : HeadInvU K c σ line d := by
  have hpool : (addrOf poolLabel, 16) ∈ imageRegions I tb := Obj.region (setupObj_in hI pool_in)
  have htop : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI top_in)
  have hpan : (addrOf globalPanicCountLabel, 8) ∈ imageRegions I tb := Obj.region (setupObj_in hI panic_in)
  have hscr : ∀ q, InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q → ¬ K.Stk c q ∧ q ≠ c.X.it := fun q hq ↦
    ⟨(hc.obj h hl hI scr_in (hc.scr h hq)).2.2.2.1, fun e ↦
      obj_disjoint hl (setupObj_in hI scr_in) (setupObj_in hI it_in) scr_it (hc.scr h hq) (e ▸ hc.itSelf)⟩
  have hcw : WordAt d.dmem c.X.cell 8 c.X.w0 := by rw [hc.cell, hc.w0]; exact h.worker
  have hT0 : 0 < c.X.T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := ht
    exact h1
  have ntop : NoWrap (addrOf topologyLabel) 24 := hl.noWrap htop
  have npool : NoWrap (addrOf poolLabel) 16 := hl.noWrap hpool
  have hito := hc.obj h hl hI it_in hc.itSelf
  exact
    { fr := hc.fr
      stkMapped := hc.mapped
      stackX := fun q hs hx ↦ (hc.sharedOk h hl hI hx).2.2.2 hs
      stkOwn := fun q hs ↦ (hc.stk q hs).1
      stkGot := fun l hl' i hi hs ↦ (hc.stk _ hs).2.2.2 l hl' i hi (inRange_self _)
      rt := h.run
      pub :=
        { topo := ht
          inTask := hit
          cellW := hcw
          w0 := by rw [hc.w0]; exact hT0
          topoNw := by unfold NoWrap topoBytes at *; omega
          poolNw := by unfold NoWrap poolStaticBytes at *; omega
          panicNw := hl.noWrap hpan
          itStatics := (hc.itOff hl hI).1
          itCell := (hc.itOff hl hI).2
          itOwn := hito.2.1
          itGot := hito.2.2.1 }
      tls := hc.tls h
      scr := hscr
      own := fun q hq ↦ ⟨(hc.sharedOk h hl hI hq).2.1, fun _ ↦ (hc.sharedOk h hl hI hq).2.2.1⟩
      mapped := fun q hq ↦ (hc.sharedOk h hl hI hq).1
      lineApart := fun q hq ↦ hc.lineOff h hI hq
      vt := hc.vtAt h hl hI
      uninit := h.once
      noPanic := h.panic
      poolMap := (h.image _ hpool).1
      poolNw := npool
      poolGot := hl.got hpool
      poolOff := fun q hq ↦ hc.poolOff h hl hI hq }

end

#guard_axioms headInvU_of_cold

end ProverX64V3Clmul.DispKit
