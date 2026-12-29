module

public import ProverX64V3Clmul.Execute.ExecOnce.ContractTailDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.FrameDef
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full

/-!
# Part of `Objs` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Prep.Objs`:
`new0_inv`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)

public section

variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {nb : List Region} {σ' : RtState}
  {g : Nat → BitVec 64} {m : MachineData}

section Mem
variable {hm : MemHdrs} {nh : GPowHdr}

omit [Host] in
/-- `GPow::new(0)` is sound. -/
theorem new0_inv : (GPow.new 0).Inv := (ProverAsm.Model.Hints.GPow.Inv.new (by decide)).1

end Mem

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
