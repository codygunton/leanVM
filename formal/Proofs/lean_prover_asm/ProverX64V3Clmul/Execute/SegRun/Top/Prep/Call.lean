module

public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.Segments.E1
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.AllocA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRo
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Step

/-!
# `segments::run`'s dispatch's preparation (x86-64): a leaf and a call at part (b)'s templates

Past `Prediction::own`'s call every template of part (b) has the base's regions and `memcpy`'s GOT
slot only (`pc` with no window of its own, `pc_regions`).

- `Leaf`: what a walk's leaf that writes only the frame below the pushes (`lim`) leaves: `Sofar`,
  `Go`, the frame off `lim`, memory kept mapped (`leaf_of`); a call leaf's RSP (`leaf_rsp`);
- `pc_call`: a call leaf from one such template to the next, for a callee whose return is an
  `RtPost` with its result `G` in the ranges `clim` or in outer memory `Gx`, or a stop;
- `memcpy_ret`: `memcpy`'s return as an `RtPost` that leaves the runtime as it was.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx}

/-- **RSP at a call leaf**: `R - 8`. -/
theorem leaf_rsp {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = c.R - 8#64 := by
  show st1.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt c.k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (show (A.envAt c.k g st.data).regions[0]? = _ from h0),
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
