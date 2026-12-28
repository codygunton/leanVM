module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler

/-!
# `segments::run`'s dispatch's preparation (x86-64): what part (b) keeps of `Ready`

`Go c σ d σ' d'`: the runtime at `σ'`, memory `d'` were reached from `Ready`'s (`σ`, `d`) by part
(b)'s code and callees: memory stays mapped; a safe byte of `d` (`Safe`: data memory, not the
runtime's, off the call's stack) stays but in the `Mem`'s table (`Mem + 48`, `648` bytes: the
g-power table's `GPow::new(0)` is put there); the runtime owns only what it owned or unmapped
bytes; the live blocks stay live, and a new one holds only bytes that were the runtime's or
unmapped; the frame's bytes no code of the part writes (`KeepO`) stay.

- `Go.refl`, `Go.write` (the part's own writes: the frame's, a new block's, the `Mem`'s table's),
  `Go.call` (a callee's `RtPost`, its result `G` in the frame);
- what it keeps of `Ready`: a live block's bytes (`Go.live_eq`), the frame's words (`Go.word`),
  the callees' environments (`Go.runEnv`, `Go.argsEnv`: `segments::run`'s precondition puts what
  they read off the `Mem`, `runFoot_offTab`), the prediction (`Go.pred`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off inRange_off0 TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre segRunRoRegions runRoData)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')
public section

/-- **The frame's bytes part (b) writes in no walk and no callee**: `R + o` outside the closure's
environment (`448`, `704`, `1704` to `1719`), the outputs' `Vec` (`528`), `par_lo` (`768`), the
pages' `Vec` (`776`), the captures and `GPow::new`'s table (`1024` to `1671`) and the table's copy
(`1744` to `2391`). -/
@[expose] def KeepO (o : Nat) : Prop :=
  o < 448 ∨ (456 ≤ o ∧ o < 528) ∨ (552 ≤ o ∧ o < 704) ∨ (712 ≤ o ∧ o < 768) ∨
    (800 ≤ o ∧ o < 1024) ∨ (2392 ≤ o ∧ o < 2448)

/-- The `Mem`'s g-power table's bytes, which the part replaces. -/
@[expose] def InTab [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := InRange (c.ma + 48#64) 648 p
variable [Host] {c : Ctx} {σ σ1 σ' : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d d1 d' : DataMem}

/-- **From `Ready`'s runtime `σ` and memory `d`** to `σ'`, `d'` along part (b). -/
structure Go [Host] (c : Ctx) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem) :
    Prop where
  kept : Kept d d'
  safe : ∀ p, Safe c σ d p → ¬ InTab c p → d'.get? p = d.get? p
  own : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone
  live : ∀ x ∈ σ.live, x ∈ σ'.live
  fresh : ∀ x ∈ σ'.live, x ∉ σ.live →
    0 < x.2 ∧ ∀ p, InRange x.1 x.2 p → σ.own p ∨ (d.get? p).isNone
  frame : ∀ o, KeepO o → d'.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)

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
section Env
variable {yp : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
end Env
end
end ProverX64V3Clmul.Execute.SegRun.Top.Prep
