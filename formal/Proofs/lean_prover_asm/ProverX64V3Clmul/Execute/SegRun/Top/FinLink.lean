module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Pool.FinishCall.AtSite
public import ProverX64V3Clmul.Pool.FinishCall.Finish
import ProverAsm.Heavy

/-!
# `segments::run` at `finish` (x86-64): `AtFin` to `finish_spec`

At the cut `AtFin` (directive `3625`, `.LBB485_567`, asm line 198287 of the pin), `finish`'s
precondition `FinishPre` is assembled by `FinishCall.finishPre_of` from:

- the cut's facts `SegRun.AtCut` (`AtFin.cut`): `HeadPre`, `FixOuts`, and from `FixOuts.outLow`
  the bound `L < 2 ^ 55`;
- the runtime's state (`RtAt`, from `Sofar.rtPre`);
- the frame's words (`AtFin.slots`, `HeadSlots`): `steps` at `272` (`la`), the run's state at `120`
  (`ra`), the `RowSet` at `992` (`ra + 48`) and the pair mask at `984`;
- `steps`' header (`AtFin.lanesHdr`, from `ObjsHeld`);
- the dispatching thread's pool environment (`PoolSite`) and the rest by dispatch (`FixRest`,
  `CntRest`, `FinRest`): explicit hypotheses.

**The pair mask.** The prologue stores `2 ^ 55 - 2` at `R + 984` (asm lines 194641-194643:
`movabsq $36028797018963952, %rax; leaq 14(%rax), %rax; movq %rax, 984(%rsp)`; template
`Serial.headW`'s `⟨0, 992, 8, .lit 36028797018963966⟩`, `Top/Serial/Base.lean`, carried as
`HeadSlots.mask` to every cut); no other instruction of `segments::run` writes it. `finish` reads it
in its parts (asm lines 199318-199319, `.LBB485_743`: `movq 16(%rsp), %rcx; andq 984(%rsp), %rcx`,
`FinishCall.tA_S`), where `L & (2 ^ 55 - 2) = 2 (L / 2)` for `L < 2 ^ 55` (`FinishCall.and_mask55`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Pool.FinishCall (FinishPre FinishPost FixRest CntRest FinRest finishPre_of finish_spec)
open ProverX64V3Clmul.Runtime (PoolSite)

@[expose] public section

section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState}

/-- **`steps`' header at `AtFin`**: the Keccak steps' `Vec` at `la` (`ObjsHeld`). -/
theorem AtFin.lanesHdr (h : AtFin c s t yp p n es' bl own σ tb st) :
    ∃ h0 len0, VecHdrAt st.data.dmem c.la h0 len0 := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -⟩ := hobj
  exact ⟨hk, _, hv⟩

/-- **The runtime's state at `AtFin`**, from `Sofar.rtPre`. -/
theorem AtFin.rtAt (h : AtFin c s t yp p n es' bl own σ tb st) : RtAt c.rt σ st.data.dmem := by
  have hp := h.base.sofar.rtPre
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.1⟩

/-- **`FinishPre` at `AtFin`**: from the cut's facts (`SegRun.AtCut`, as `AtFin.cut` gives them),
the thread's pool environment (`PoolSite`), `steps`' header (`AtFin.lanesHdr`) and the rest by
dispatch (`FixRest`, `CntRest`, `FinRest`); the frame's words and the runtime's state from `AtFin`.
`finish`'s stack is `S`, the run's state `ra`, `steps` `la`, the `RowSet` `ra + 48`. -/
theorem AtFin.finishPre (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    (hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma c.ra L c.threads fx sb
      st.data.dmem)
    {S Sw Sd Sa Sr Sm Sap Sf : Nat} {cell tot tbk : BitVec 64} {seg : Nat → BitVec 64} {P w0 : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {h0 : VecHdr} {len0 : Nat}
    {B0 : List UInt8} {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0)
    (F : FixRest S Sw Sd c.R it cell base L c.threads σ tbs off lines fx sb st.data.dmem)
    (C : CntRest S Sa c.R it base c.ra tot seg L P c.threads σ tbs off lines cell st.data.dmem)
    (N : FinRest S Sw Sd Sr Sm Sap Sf c.R it cell base c.ra tot seg L P c.threads σ tbs off lines fx
      c.la h0 len0 B0 ln nl tbk (c.ra + 48#64) st.data.dmem) :
    FinishPre c.rt S Sw Sd Sa Sr Sm Sap Sf c.R it cell base c.ra tot seg L P c.threads w0 σ tbs off
      lines fx sb c.la h0 len0 B0 ln nl tbk (c.ra + 48#64) st.data.dmem := by
  obtain ⟨_, hs⟩ := h.slots
  have wMask : WordAt st.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) := by
    rw [show (2 ^ 55 - 2 : Nat) = 36028797018963966 by norm_num]
    exact hs.mask
  exact finishPre_of hcut.head hcut.outs PS h.rtAt hs.la wMask hs.ra hs.rows hhdr F C N

/-- **`finish` from `AtFin`** (`L567` to `L752`): under `finish_spec`'s contracts, with `FinishPre`
from `AtFin.finishPre`, the machine stops or reaches `FinishPost`. -/
theorem AtFin.finish (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hdk : DfKept)
    (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    (hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma c.ra L c.threads fx sb
      st.data.dmem)
    {S Sw Sd Sa Sr Sm Sap Sf : Nat} (hwake : FutexWakeSpec Sw) {cell : BitVec 64} {off : Nat}
    (hdrain : DrainSpecRaceFree c.rt Sd cell off) {kf kc : Nat}
    (htrF : Placed ProverX64V3Clmul.Execute.ExecuteRunClosure02.code kf)
    (htrC : Placed ProverX64V3Clmul.Execute.FinishClosure2Closure0.code kc) (hS : 208 ≤ Sd)
    (halloc : RustAllocSpec c.rt Sa) (hres : ReserveSpecFor coreReserveSym 200 8 true c.rt Sr)
    (hcpy : MemcpySpec Sm) {tbk : BitVec 64}
    (happ : ProverX64V3Clmul.Trace.Append.RowSetAppendSpec c.rt Sap Sw Sd tbk) (hfree : FreeSpec c.rt Sf)
    {tot : BitVec 64} {seg : Nat → BitVec 64} {P w0 : Nat} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {h0 : VecHdr} {len0 : Nat} {B0 : List UInt8}
    {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0)
    (F : FixRest S Sw Sd c.R it cell base L c.threads σ tbs off lines fx sb st.data.dmem)
    (C : CntRest S Sa c.R it base c.ra tot seg L P c.threads σ tbs off lines cell st.data.dmem)
    (N : FinRest S Sw Sd Sr Sm Sap Sf c.R it cell base c.ra tot seg L P c.threads σ tbs off lines fx
      c.la h0 len0 B0 ln nl tbk (c.ra + 48#64) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ FinishPost c.k c.rt S Sw Sd Sa Sr Sm Sap c.R it
      cell base c.ra tot seg L P c.threads w0 σ tbs off lines fx c.la h0 len0 B0 ln nl tbk st.data.dmem
      st') st :=
  finish_spec hp hdk hwake hdrain htrF htrC hS halloc hres hcpy happ hfree
    (h.finishPre hcut PS hhdr F C N) h.base.at'.1 h.base.at'.2 h.base.df

end

end

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finishPre
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish

end ProverX64V3Clmul.Execute.SegRun.Top
