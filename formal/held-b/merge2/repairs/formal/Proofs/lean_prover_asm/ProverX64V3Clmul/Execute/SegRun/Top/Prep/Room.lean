module

public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.NoNew
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtPost
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Heavy
public import ProverAsm.Model.Execute.Arms
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Model.Execute.Emit
public import ProverAsm.Model.Hints.Equiv
public import ProverAsm.Model.Segments.CountBound
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRo
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.WordMove
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.KitFixups
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Heap
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.PlaceValueTables
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.RowPush
public import ProverX64V3Clmul.Field.Inv.Call
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import ProverX64V3Clmul.Shim.Spec

/-!
# `segments::run`'s dispatch (x86-64): room for the segments' counts

`CountsBy x`: every cell's count at `x` is at most `cellBumps` per step taken, and the steps are
within the limit. Count-free memory has it (`CountsBy.of_zero`), and a serial piece keeps it
(`CountsBy.reaches`). At the loop's head it gives the counts a dispatch starts from
(`CountsBy.roomIn`): memory's at the launch, and the predicted arguments', which are cells of
memory at iteration 2.

OPEN: `CountsBy` at each head. At the entry it is `execute_once`'s (its memory starts count-free);
across a merge it is part (d)'s, by the merged run being the serial one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverAsm.Model.Execute (WalkState Plan cellBumps maxSteps walkStep walkStep_cnt_le
  walkStep_steps)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Reaches CountsAtMost Prep prep execDriver execInterp
  walkThen_cases checks_cases predict_args predictArgs_count_le)

/-- **Every cell's count is at most `cellBumps` per step**, the steps within the limit. -/
@[expose] public def CountsBy (x : WalkState GPow) : Prop :=
  CountsAtMost (cellBumps * x.2.1.steps) x.1 ∧ x.2.1.steps ≤ maxSteps

public section

variable {plan : Plan} {x t : WalkState GPow}

/-- **A serial piece keeps it.** -/
theorem CountsBy.reaches (h : Reaches (execInterp plan) x t) (hx : CountsBy x) : CountsBy t := by
  induction h with
  | refl => exact hx
  | @step x t u _ hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    obtain ⟨h1, h2⟩ := walkStep_steps hs'
    refine ih ⟨fun k ↦ ?_, by omega⟩
    have hk : (t.1.cells k).count ≤ (x.1.cells k).count + cellBumps := walkStep_cnt_le hs' k
    rw [h1, Nat.mul_succ]
    exact Nat.le_trans hk (Nat.add_le_add_right (hx.1 k) _)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
