import ProverX64V3Clmul.Execute.SegRun.Top.ColdWalk
import ProverX64V3Clmul.Pool.SegRun.Dispatch
import ProverX64V3Clmul.Pool.FinishCall.Finish
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# P.05: the statements of `cold_setup`, `seg_dispatch` and `finish_to_append`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.P05.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegRun.Top
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall (FrameFit SiteG wakeSt_stk)
open ProverX64V3Clmul.Pool.SegRun
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)

/-- **P.05: the pool's setup in the segments' dispatch, 2006 to 2028.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Cold setup given the entry and pool initialization contracts."

`PoolInitEnds` is the contract of the pool's setup with the direction flag clear at its return, a part of `LibDf`. It is in the place of `PoolInitSpec` and `DfKept`, that no step of the process sets the flag, which is false for a C library that copies backwards.

The statement covers this. The run can also end inside the setup, at one of the ends that `PoolInitEnd` names for the call that this run made (`PoolEndIn`). -/
def cold_setup : Prop :=
  ∀ [Host] {I : Image} {c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx} {σ : RtState} {tb : BitVec 64} {off Si Sd : Nat} {line : BitVec 64 × Nat} {d : DataMem} {k : Nat},
    NativeRustcX64.Placed code k → PoolInitEnds c.rt Si tb off → ColdSite I c σ tb off line d → FrameFit (c.S + WalkMem.walkFrame) c.R →
    c.R.toNat % 16 = 0 → Si ≤ c.S + WalkMem.walkFrame → 8 ≤ c.S + WalkMem.walkFrame → WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 →
    WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat → ∀ {st : MachineState}, st.pc = Host.addrOf (k + 2006) →
    reg st.data .rsp = c.R → st.data.df = false → st.data.dmem = d →
    Eventually (step1 Host.exe) (fun st' ↦ PoolEndIn tb off st st' ∨
      (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
          SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st

theorem cold_setup_eq : Deployment.P05.Target.cold_setup = type_of% @ProverX64V3Clmul.Execute.SegRun.Top.cold_setup_named := rfl

theorem cold_setup_holds : Deployment.P05.Target.cold_setup := @ProverX64V3Clmul.Execute.SegRun.Top.cold_setup_named

end

section

open ProverX64V3Clmul ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.SegRun
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Pool.FinishCall.Fix (headS cTopo cIn tSum)
open ProverX64V3Clmul.Trace (eval_load ult_apply add_ofNat_apply add_ofNat_zero writesIn get?_of_unwritten apart_of_not_inRange apart_symm)

/-- **P.05: the segments' dispatch, from 2006.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Dispatch under the pass context and runtime budget."

The statement covers this. It has two more premises: the job's precondition (`JobPreWide`) and, for two threads or more, that the job runs (`JobRunsIn`), where the claims stop only at a failed allocation (`AllocAbort`).
The dispatch has no stop of its own: the only other end is a failed allocation inside a claim. `seg_dispatch_in` proves this for any set of the claims' stops for which `StopsOk` holds. -/
def seg_dispatch : Prop :=
  ∀ [Host] {k : Nat} {F : SiteG} {rt : Runtime}, NativeRustcX64.Placed code k → rt.budget ≤ F.Sd → F.PassCtx rt → WordAt F.d F.it 1 0 →
    WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat → ∀ {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop},
    WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n → F.JobPreWide (segJob n J Rd Wr W) →
    ∀ {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop},
    (2 ≤ F.T → ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → F.JobRunsIn rt (segJob n J Rd Wr W) 16 e End AllocAbort) → ∀ {st : MachineState},
    st.pc = Host.addrOf (k + 2006) → reg st.data .rsp = F.R → st.data.df = false → st.data.dmem = F.d →
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      (st'.pc = Host.addrOf (k + 2019) ∧ F.T < 2 ∧ reg st'.data .rsp = F.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        Kept F.d st'.data.dmem ∧ SameOutside F.d st'.data.dmem (InRange F.it 1)) ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ 2 ≤ F.T ∧ SegOut F rt (segJob n J Rd Wr W) End (reg st.data .rbx) st'.data)) st

theorem seg_dispatch_holds : Deployment.P05.Target.seg_dispatch := by
  intro _ k F rt hp hb h h1 h2 n J Rd Wr W hn hj End hrun st hpc hrsp hdf hmem
  exact ProverX64V3Clmul.Pool.SegRun.seg_dispatch_in hp hb h h1 h2 hn hj ProverX64V3Clmul.Execute.SegRun.Top.Prep.allocAbort_ok hrun hpc hrsp hdf hmem

end

section

open ProverX64V3Clmul ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFew)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallPre AppendCallSite rowSetAppendSym)

/-- **P.05: `finish` up to the call of `RowSet::append`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Finish to append under the placed worker and call premises."

The statement covers this. It also takes the facts on `finish`'s memory (`FinPre`, `FixPre`, `CntPre`, `SrcPcs`). The only other end is a failed allocation. Only
where the lanes' list does not fit (`¬ LanesFit`) the end can be any allocation failure's entry (`FailStop`), so also a capacity overflow; `once_closed` (P.08) has no such end for an input within `eventsFit`. `reserve_core_if` proves the contract of
`do_reserve_and_handle` here from its placed code. `finish_to_append_in` proves this for any set of stops with the failed allocations. -/
def finish_to_append : Prop :=
  ∀ [Host] {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64},
    NativeRustcX64.Placed Execute.SegmentsRun.code k →
    NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt → NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc →
    ClaimDrains rt F.Sd F.cell F.off → 208 ≤ F.Sd → rt.budget ≤ F.Sd → ReserveStopFew (ProverX64V3Clmul.Runtime.FailStop (¬ F.LanesFit)) (fun n ↦ F.LanesFit → n < 2 ^ 52) coreReserveSym 200 8 rt F.Sr →
    MemcpySpec rt F.Sm →
    RustAllocSpec rt F.Sa → F.FinPre rt → F.FixPre sb → F.CntPre rs → F.SrcPcs → ∀ {st : MachineState}, st.pc = Host.addrOf (k + 3625) →
    reg st.data .rsp = F.R → st.data.df = false → st.data.dmem = F.d →
    Eventually (step1 Host.exe) (fun st' ↦ ProverX64V3Clmul.Runtime.FailStop (¬ F.LanesFit) st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ F.CalledAl k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st

theorem finish_to_append_eq : Deployment.P05.Target.finish_to_append = type_of% @ProverX64V3Clmul.Pool.FinishCall.finish_to_append_abort := rfl

theorem finish_to_append_holds : Deployment.P05.Target.finish_to_append := @ProverX64V3Clmul.Pool.FinishCall.finish_to_append_abort

end

#guard_axioms cold_setup_eq
#guard_axioms cold_setup_holds
#guard_axioms seg_dispatch_holds
#guard_axioms finish_to_append_eq
#guard_axioms finish_to_append_holds

end Deployment.P05.Target
