module

public import ProverAsm.FieldE.Batch
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Hints.Equiv
public import ProverAsm.Model.Hints.Index
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Model.Trace.Trace
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsB
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full

/-!
# `segments::run`'s dispatch's preparation (x86-64): the objects at the launch

`objsHeld_go`: from the objects at `Ready` (`FxOk.objs`), with `GPow::new(0)` in the `Mem` in blocks
`nh` handed out since, the objects hold `yp` with the placeholder table (`ObjsHeld`), owning
`Ready`'s blocks but the table's, and `nh`'s. Its parts:

- `Mid.lvReg`, `Mid.constOff`: the bytes of the `Mem` and of the call's blocks, and the read-only
  data none of them holds;
- `Mid.group`: the links' static empty group, apart from the stack, the objects and every live
  block: at `Ready` by `SegRunPre.empty` and `SegRunPre.emptyLive`, and no call hands out a byte
  of it;
- `Mid.memFull`, `Mid.memHeld`: the `Mem` in memory (`MemFullAt.withG`) and held (`MemHeld`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr VecHdrAt BlocksLive)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt OffTable ConstsOff ConstByte TableMem tableLabel tableBytes vtableLabel lookupLabels inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt MemHeld memRegions memBytes EmptyGroupOk links_words rowSetBlocks lanesBytes)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')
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
