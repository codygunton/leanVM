module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinLink
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Runtime.PoolSiteReady
public import ProverX64V3Clmul.Pool.FinishCall.OfContracts
public import ProverX64V3Clmul.Trace.Append.OfContracts
import ProverAsm.Heavy

/-!
# `segments::run`'s runtime callees from the runtime's contracts

- `rustAlloc_run`: the merge's `__rust_alloc` (`Top/Merge/`: `mergeHead_toSteps`, `steps_walk` and
  what they use take it as `hRA`), at its budget `c.S + walkFrame`;
- `AtFin.finish_of_contracts`: `AtFin.finish` with every callee discharged: the runtime's functions
  and `drain` from `RuntimeContracts`, `RowSet::append` by its proof (`append_spec_of_contracts`),
  and the workers' `SCRATCH` cells off the GOT slots from where the run got its workers (`CellsFrom`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Pool.FinishCall (FinishPre FinishPost FrameSite FinishRoSite AppRo FixRest CntRest FinRest
  StepsSite StepsApart OutsSite QuietBase AppBs stepsBytes bytesAt_stepsBytes stepsBytes_length finishPre_of finish_spec)
open ProverX64V3Clmul.Runtime (PoolSite TlsLayout SlotsOffLive CellsFrom)
open ProverX64V3Clmul.Hints (GPowHdr OffTable TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre FinishRoAt AppendRoAt segRunRoRegions
  appendRoRegions mem_appendRoRegions_vt mem_appendRoRegions_tls segRunRoRegions_of_append)
open ProverX64V3Clmul.Trace.Append (Tbl)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState}

/-- **The merge's `__rust_alloc`** from the runtime's contracts at `S0 ≤ c.S`: `walk::<Mem>`'s frame
holds its 16 bytes. -/
theorem rustAlloc_run {S0 ka off : Nat} {tbk cell : BitVec 64}
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S) :
    RustAllocSpec c.rt (c.S + ProverX64V3Clmul.Execute.WalkMem.walkFrame) :=
  ProverAsm.Runtime.X64.OfContracts.rustAlloc_of_contracts hpa hc (by
    show S0 + 16 ≤ c.S + 2688
    omega)

/-- **`finish` from `AtFin`** under the runtime's contracts (`RuntimeContracts`, at `S0` and the
workers' `SW`) and the placed code alone: `AtFin.finish` with the futex wake, `drain`,
`__rust_alloc`, `do_reserve_and_handle`, `memcpy`, `free` and `RowSet::append` from them. -/
theorem AtFin.finish_of_contracts (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hdk : DfKept)
    (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    (hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma c.ra L c.threads fx sb
      st.data.dmem)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (htb : OffTable tb finishRoRegions)
    {S0 SW Sw Sd Sa Sr Sm Sap Sf : Nat} {tbk cell : BitVec 64} {off : Nat}
    (hrt : RuntimeContracts c.rt S0 SW tbk cell off) (hSw : S0 ≤ Sw) (hSd : S0 ≤ Sd) (hSdW : Sd ≤ SW)
    (hSa : S0 + 16 ≤ Sa) (hSr : S0 + 128 ≤ Sr) (hSm : S0 ≤ Sm) (hSf : S0 ≤ Sf) (hSap : S0 + 128 ≤ Sap)
    {ka kr kfg kf kc kap kg kd ks kk : Nat}
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kfg)
    (htrF : Placed ProverX64V3Clmul.Execute.ExecuteRunClosure02.code kf)
    (htrC : Placed ProverX64V3Clmul.Execute.FinishClosure2Closure0.code kc) (hS : 208 ≤ Sd)
    (hpap : Placed ProverX64V3Clmul.Execute.RowSetAppend.code kap)
    (hpg : Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code kg)
    (hpd : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code ks)
    (hpk : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code kk)
    {seg : Nat → BitVec 64} {w0 : Nat} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {h0 hc : VecHdr} {len0 P : Nat} {B0 : List UInt8}
    {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hL : TlsLayout c.threads it cell tbs off) (hcf : CellsFrom c.threads cell tbs off)
    (hol : ProverX64V3Clmul.Runtime.OffLive σ c.threads it cell tbs off)
    (hra : ∀ q, InRange c.ra SegRun.runBytes q → ¬ ProverX64V3Clmul.Runtime.Statics q ∧ ¬ InRange cell 8 q)
    (hEr : 2 ≤ c.threads → ∀ pp wq, PoolAt pp wq c.threads st.data.dmem →
      ∀ q, PoolMem pp wq c.threads st.data.dmem q → c.E.reads (c.virt st.data.dmem) q)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) (hcnt : VecHdrAt st.data.dmem (c.ra + 24#64) hc P)
    (F : FixRest (finS c) Sw Sd c.R it cell base L c.threads σ tbs off lines fx sb st.data.dmem)
    (C : CntRest (finS c) Sa c.R it base c.ra hc.ptr seg L P c.threads σ tbs off lines cell
      st.data.dmem)
    (St : StepsSite σ st.data.dmem h0 len0 B0) (O : OutsSite base L ln nl c.la h0 st.data.dmem)
    (hsrc : SrcIn own L ln nl) (hlo : LinesOffLv c.threads lines (bl ++ own))
    (N : FinRest (finS c) Sw Sd Sr Sm Sap Sf c.R it cell base c.ra hc.ptr seg L P c.threads σ tbs off
      lines fx c.la h0 len0 ln nl tbk (c.ra + 48#64) own st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ FinishPost c.k c.rt (finS c) Sw Sd Sa Sr Sm Sap
      c.R it cell base c.ra hc.ptr seg L P c.threads w0 σ tbs off lines fx c.la h0 len0 B0 ln nl tbk
      st.data.dmem st') st :=
  have ⟨hwake, halloc, hres, hcpy, hfree⟩ :=
    ProverX64V3Clmul.Pool.FinishCall.callees_of_contracts hpa hpr hpf hrt.1 hSw hSa hSr hSm hSf
  have happ := ProverX64V3Clmul.Trace.Append.append_spec_of_contracts hpap hpg hpr hpf hpd hps hpk hrt
    hSap hSw hSd hSdW (by omega)
  h.finish hp hdk hcut hpre htb hwake (hrt.2.1 Sd hSd hSdW).1 htrF htrC hS halloc hres hcpy happ hfree
    PS hL hcf.cellsGot hol hra hEr hhdr hcnt F C St O hsrc hlo N

end

#guard_axioms rustAlloc_run
#guard_axioms AtFin.finish_of_contracts

end ProverX64V3Clmul.Execute.SegRun.Top
