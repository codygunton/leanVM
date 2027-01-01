import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
import ProverAsm.Heavy

/-!
# P.08: the statements of `once_closed` and `once_in`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.P08.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.DispKit (Runs SetupStops SetupStopIn ColdStopIn setupStops_cold setupStops_tied eventually_tied)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

/-- **P.08: `execute_once`, from the placed code and the library.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Execute once with both interpreters supplied. This does not prove publication."

The statement covers this: the contracts of `segments::run` and of `walk` are no premises. The text is the contract `ExecuteOnceSharedIn` of a call, written out. The call can also end at a failed
allocation (`AllocAbort`). Only where `eventsFit x.adv` is false, so where some instruction's hints look at more than `2 ^ 30 - 8` cells, it can end at the other stops of a dispatch too (`LimitStop`). And only if there is no pool yet it can end
inside a setup that this call makes, at a named end of it (`SetupStopIn`). `once_closed_limit` proves the contract for any set of stops that has these.

`LibDf` asks only that `bcmp` and the two setups return with the direction flag clear. It is in the place of `DfKept`, that no step of the process sets the flag, which is false for a C library that copies backwards. -/
def once_closed : Prop :=
  ∀ [Host] {rt : Runtime} {S : Nat} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop}
    {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow},
    Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k → Placed SegmentsRun.code ks → Placed ExecuteMemMem.code km → OnceCode →
    SegRun.Top.SegRunPlaced → ExtraPlaced → PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0 →
    ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off → ProverX64V3Clmul.Shim.StartProgram x program → ValidInput x →
    SerialRun x program m1 y es → RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off → DispKit.LibDf rt Sl tb off →
    EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off → Sl + 6128 ≤ Sc → Sc + SegRun.workerFrame ≤ Sw →
    Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame →
    ∀ {σ : RtState} {H : BitVec 64 → Prop} {program' : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {seg : Bool} {m : MachineData},
    ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H x program' bl seg m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H program' seg m st.data) ∨
      SegRun.Top.LimitStop x.adv st ∨ (PoolUninit m0.dmem ∧ SetupStopIn (rt.withBudget Sl) tb off ⟨m, Kraken.label! executeOnceLabel⟩ st))
      ⟨m, Kraken.label! executeOnceLabel⟩

theorem once_closed_eq : Deployment.P08.Target.once_closed = type_of% @ProverX64V3Clmul.Execute.ExecOnce.once_closed_ends := rfl

theorem once_closed_holds : Deployment.P08.Target.once_closed := @ProverX64V3Clmul.Execute.ExecOnce.once_closed_ends

end

section

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_laws callRepr_name)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

/-- **P.08: `execute_once`, from the contracts of both interpreters.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Execute once under the published observation and call premises."

The statement covers this. The contracts of `segments::run` (`SegRunAtOnce`) and of `walk` (`WalkMemIn`) are premises. The call can also end at a stop
of `Stp`.

`BcmpSpecDf` and `SetupsDf` ask only that `bcmp` and the two setups return with the direction flag clear. They are the parts of `LibDf`, at the stacks of the three calls, and in the place of `DfKept`, that no step of the process sets the flag, which is false for a C library that copies backwards. -/
def once_in : Prop :=
  ∀ [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop}
    {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow}, Placed code k →
    PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0 → OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off →
    ProverX64V3Clmul.Shim.StartProgram x program → ValidInput x → SerialRun x program m1 y es → ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off →
    (∀ st, Cs st → Stp st) → (∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) → StopsOk Cs → St + 8 ≤ S + segRunFrame →
    Sp + 8 ≤ S + segRunFrame → TopologyInitSpec rt St tb → PoolInitSpec rt Sp tb off → Sd + drainFrame ≤ S + segRunFrame → rt.budget + 656 ≤ Sd →
    DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off → LoneLib rt tb → BcmpSpecDf rt.budget → OnceCode →
    rt.budget + onceCallRoom ≤ S + segRunFrame → EnvLookupSite rt (S + segRunFrame) off →
    KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 → ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off → Placed DropGlue.RowSet.rsCode kr → Placed ExecuteMemMem.code km →
    SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0 →
    (∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) →
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt
      (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0

theorem once_in_eq : Deployment.P08.Target.once_in = type_of% @ProverX64V3Clmul.Execute.ExecOnce.once_in_libDf := rfl

theorem once_in_holds : Deployment.P08.Target.once_in := @ProverX64V3Clmul.Execute.ExecOnce.once_in_libDf

end

#guard_axioms once_closed_eq
#guard_axioms once_closed_holds
#guard_axioms once_in_eq
#guard_axioms once_in_holds

end Deployment.P08.Target
