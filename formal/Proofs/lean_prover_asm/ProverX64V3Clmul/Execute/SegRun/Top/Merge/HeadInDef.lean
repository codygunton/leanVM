module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteWrDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.FreesDef
public import ProverX64V3Clmul.Execute.SegRun.Launch.KeepDef
public import Elf.X64.Sym.LoadBytes
public import ProverX64V3Clmul.Execute.WalkMem.E5.ReadDef
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOffDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStepDef

/-!
# Part of `HeadIn` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadIn`:
`DropPost`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **What the outputs' drops leave** at directive `i` (`drop_glue::<Out>`): their blocks are no longer
the function's; the callees' environment and the objects, which hold `w` and the steps `es`, as they
were; the function's other blocks by name, the outputs' `Vec` (`192`, `24`) among them, which the
tail frees. -/
structure DropPost [Host] (c : Ctx) (yp : WalkState GPow) (n i : Nat) (w : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c i σ (bl ++ own) tb st
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem
  objs : ObjsHeld c σ tb st.data.dmem w es bl
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  held : ∃ h buf, OwnHeld c yp own (fun _ ↦ False) h buf st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 h.ob.toNat ∧
    WordAt st.data.dmem (c.R + 192#64) 8 h.cap ∧ h.cap = segmentCount n c.threads

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
