module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.NoNew
public import Elf.X64.Sym.Cfg.RtPost
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.CallTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Hints.Contract

/-!
# `segments::run`'s dispatch's preparation (x86-64): the invariant of part (b)

Past `Prediction::own`'s call every cut of part (b) holds `Mid c r nb σ' g m`: its shared ghosts
(`PG`), `Go` from `Ready` (`r`, `Fx`: the runtime `r.σ`, memory `r.d`), and `Sofar` with the blocks
`nb` part (b) took since, live, pairwise apart and apart from the call's own `r.lv`.

- `Mid.leaf`, `Mid.call`: the invariant past a leaf that writes the frame, and past a callee's
  return (`RtPost`);
- `call_safe`, `Leaf.win`: the bytes each keeps; `Mid.block_off`: a block taken is off the
  template's regions, so a callee may write it (`pc_call`'s `Gx`);
- `pc_next`: a leaf at the next template with `Mid`;
- `CopyAt`, `pagesBlk`: the pages' pointers copied to a block, and that block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt inRange_off inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre runRoData)
open ProverX64V3Clmul.Execute.SegRun (RunAt)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')
@[expose] public section
/-- **What part (b) fixes at `Ready`**: the runtime and memory there, the call's blocks, `TABLE`;
`IN_TASK`'s address, the bounds' pointer, the `Mem`'s pages' pointer and count, the segments' count;
`Prediction::own`'s four `u32`; the g-power table and its blocks. -/
structure Fx where
  σ : RtState
  d : DataMem
  lv : List Region
  tb : Option GPowHdr
  it : BitVec 64
  bp : BitVec 64
  pt : BitVec 64
  pages : Nat
  segs : Nat
  ow : List Nat
  gh : GPowHdr
  t : GPow
end
public section
section
variable [Kraken.Labels]
end
variable [Host] {c : Ctx} {r : Fx}
section Mid
variable {nb : List Region} {σ' : RtState} {g : Nat → BitVec 64} {m : MachineData}
end Mid
/-- **A safe byte across a callee** from RSP `R - 8`, off its result `G`. -/
theorem call_safe {σ1 σ2 : RtState} {m1 m2 : MachineData} (hrsp : rspOf m1 = c.R - 8#64)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G Rel m1 m2)
    {p : BitVec 64} (hs : Safe c σ1 m1.dmem p) (hG : ¬ G p) :
    m2.dmem.get? p = m1.dmem.get? p :=
  hpost.2.2.2.1 p fun h ↦ by
    rcases h with h | h | h | h
    · exact hs.1.1 h
    · exact hs.2 (scratchRet_of_scratch (scratch_callee hrsp h))
    · exact hG h
    · exact isSome_isNone hs.1.2 h
/-- **A window of the frame across a callee** from RSP `R - 8`, off its result `G`. -/
theorem call_win {σ1 σ2 : RtState} {lv : List Region} {tb : Option GPowHdr}
    {m1 m2 : MachineData} (hso : Sofar c σ1 lv tb m1.dmem) (hrsp : rspOf m1 = c.R - 8#64)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G Rel m1 m2)
    {o n : Nat} (hon : o + n ≤ 2448) (hG : ∀ i < n, ¬ G (c.R + BitVec.ofNat 64 (o + i)))
    {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 o) n p) :
    m2.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call_frame hso rfl hrsp hpost.2.2.2.1 (by omega) (hG i hi)
end
end ProverX64V3Clmul.Execute.SegRun.Top.Prep
