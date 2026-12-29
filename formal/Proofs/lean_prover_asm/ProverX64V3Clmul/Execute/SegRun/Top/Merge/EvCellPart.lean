module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStorePart

/-!
# Part of `EvCell` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCell`:
`heldMem`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Event)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem

public section

section
variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab xb rs : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : List Event} {m mo : Mem GPow} {st : MachineState} {hm : MemHdrs} {o : BitVec 64}

/-- **The `Mem` in the events' state**: its headers, and the objects' other blocks. -/
theorem EvMid.heldMem [ObPin] (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless mo) ++ rs ∧
      MemHeld σ st.data.dmem c.ma hm (gless mo) tb := by
  obtain ⟨_, _, _, _, _, _, -, -, -, hobj⟩ := h.model
  obtain ⟨hm, hs, _, hc, _, rh, hk, hM, -, -, -, -, -, -, hbl, -⟩ := hobj
  refine ⟨hm, hs.block 40 ++ (hc.block 4 ++ (rowSetBlocks rh ++ hk.block lanesBytes)), ?_, hM⟩
  rw [hbl]
  simp only [List.append_assoc]

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
