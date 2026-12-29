module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.OwnDef
public import ProverX64V3Clmul.Execute.SegRun.Top.SafeDef

/-!
# Part of `Go` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go`:
`InTab`, `call_frame`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- The `Mem`'s g-power table's bytes, which the part replaces. -/
@[expose] def InTab [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := InRange (c.ma + 48#64) 648 p

variable [Host] {c : Ctx} {σ σ1 σ' : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d d1 d' : DataMem}

/-- **The frame's byte `R + o` across a callee** from RSP `R - 8` that writes `G` for its caller:
unchanged off `G` (above the callee's stack, mapped, not the runtime's). -/
theorem call_frame (hso : Sofar c σ1 lv tb d1) {m m' : MachineData} (hd : m.dmem = d1)
    (hrsp : rspOf m = c.R - 8#64) {G : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem fun p ↦ σ1.own p ∨
      scratch m (c.S + WalkMem.walkFrame) p ∨ G p ∨ (m.dmem.get? p).isNone) {o : Nat}
    (ho : o < 2448) (hG : ¬ G (c.R + BitVec.ofNat 64 o)) :
    m'.dmem.get? (c.R + BitVec.ofNat 64 o) = m.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  subst hd
  have hst := hso.frame_stack (frame_in (c := c) o ho)
  refine hs _ fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hso.rtPre.2.2.2.1 _ hst h
  · exact frame_notCallee hso hrsp ho (scratchRet_of_scratch h)
  · exact hG h
  · exact isSome_isNone (hso.stack_mapped hst) h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
