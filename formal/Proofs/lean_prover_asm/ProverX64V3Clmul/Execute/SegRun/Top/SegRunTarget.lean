import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Joins
import ProverX64V3Clmul.Execute.SegRun.Top.FitStops
import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkFromMem
import ProverAsm.Heavy

/-!
# P.06: the statements of `segRun_libs`, `segRun_of_libs` and `walkFrom_of_mem`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`). `segRun_of_libs` has two landed statements, one for the calls with few shared reads and one for all.
-/

namespace Deployment.P06.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegRun.Top ProverX64V3Clmul.Execute.SegRun.Top.Serial
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr tableLabel gpowNewFrame)
open ProverX64V3Clmul.Execute.ExecOnce (topoEnv)
open ProverX64V3Clmul.Execute.SegRun (workerFrame ownFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)

/-- **P.06: `segments::run`, from its entry.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Segment entry to the epilogue or stop under library contracts."

The statement covers this. It also takes the call's precondition (`StartPre`), the state of the pool (`PoolRest`) and the bounds at the start
(`LoopBy`, `ShortBy`).

The run can also end in two ways. In the segments (`FitStop`): where the model's run of the call's plan fits (`CallFits`), only at a failed allocation (`AllocAbort`), so at no capacity overflow and at no panic of a claim; else at any stop of a
dispatch (`JoinStop`). And inside a setup that this run calls, at a named end of it (`SetupStopIn`). `segRun_libs_fit` proves this for any set of stops that has these. -/
def segRun_libs : Prop :=
  ∀ [Host] {c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx} {off S : Nat} {tls cell : BitVec 64} {S0 Sd : Nat}, CallLib c tls cell off Sd →
    LaunchLib c off S → Leave.StartPre c → Contracts c.rt S0 tls cell off →
    S0 ≤ c.S → PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem → LoopBy c.x0 → ShortBy c.x0 →
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', Calls c tls cell off Sd S c' ∧ AtRet c' st') ∨ FitStop (CallFits c) st' ∨
      SetupStopIn c.rt tls off ⟨c.m0, Host.addrOf c.k⟩ st') ⟨c.m0, Host.addrOf c.k⟩

theorem segRun_libs_eq : Deployment.P06.Target.segRun_libs = type_of% @ProverX64V3Clmul.Execute.SegRun.Top.segRun_libs_ends := rfl

theorem segRun_libs_holds : Deployment.P06.Target.segRun_libs := @ProverX64V3Clmul.Execute.SegRun.Top.segRun_libs_ends

end

section

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegRun.Top
open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit fixedKit rowsHeld)

/-- **P.06: `segments::run`'s contract for `execute_once`.** The text was not fixed in advance.

The row says: "Supply segment contracts at the two execute_once calls."

The statement covers this: one contract for both calls. The callees' contracts at each call are a premise.

`execute_once` calls with few shared reads (`TightAt`). For these the contract is `SegRunAtTight`, and its stops are named: where the model's run of the program's plan fits (`RunFits`; `runFits_start` proves it for
a valid input whose run halts), and the code and the library that the merge calls are there, the segments stop only at a failed allocation (`FitStop`). For a call with any shared reads (`SegRunAtOnce`) the stops are all of a
dispatch (`JoinStop`): the plan that such a call reads may have names of any length. -/
def segRun_of_libs : Prop :=
  ∀ [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr off Sd Sc : Nat} {σs : RtState} {ms : MachineData}
    {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop} [CallShape] {tb : BitVec 64} {S0 k : Nat}
    {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {H0 : BitVec 64 → Prop},
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code k → (∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0) → drainFrame + 232 ≤ S + WalkMem.walkFrame →
    ProverAsm.Statement.ValidInput x → ProverX64V3Clmul.Shim.StartProgram x program → SetupStops Stp rt tb off →
    Sr ≤ S → Contracts rt Sr tb (tb + addrOf workerIdDtpoffLabel) off →
    (OnceLibsAt FewKit rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE →
      (∀ st, FitStop (RunFits (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) ∧
        Merge.MergePlaced ∧ LibSpecs rt rt.budget) st → Stp st) → SegRunAtTight Stp rt tb off S0 S x program σs H0 ms) ∧
    (OnceLibs rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE → (∀ st, Prep.JoinStop st → Stp st) → SegRunAtOnce Stp rt tb off S0 S x program σs H0 ms)

theorem segRun_of_libs_holds : Deployment.P06.Target.segRun_of_libs := fun hp hal hroom hv hsp h2 hS hc ↦
  ⟨fun hlib h1 ↦ ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs_fit hp hal hroom hv hsp h1 h2 hS hc hlib,
    fun hlib h1 ↦ ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs hp hal hroom hv hsp h1 h2 hS hc hlib⟩

end

section

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegRun.Top ProverX64V3Clmul.Execute.SegRun.Top.Serial
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem

/-- **P.06: a call of `walk::<Mem>`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Serial walk with the memory specification and walk invariant."

The statement covers this. It also takes that the model's walk gives no error, and then only a failed allocation stops the call. -/
def walkFrom_of_mem : Prop :=
  ∀ [Host] {c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx}, WalkMemSpecIn c.K c.rt c.S → ∀ (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop), WalkIn stop x →
    (∃ r, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok r) →
    WalkFrom c x stop ProverX64V3Clmul.Runtime.AllocAbort

theorem walkFrom_of_mem_eq : Deployment.P06.Target.walkFrom_of_mem = type_of% @ProverX64V3Clmul.Execute.SegRun.Top.Serial.walkFrom_of_mem := rfl

theorem walkFrom_of_mem_holds : Deployment.P06.Target.walkFrom_of_mem := @ProverX64V3Clmul.Execute.SegRun.Top.Serial.walkFrom_of_mem

end

#guard_axioms segRun_libs_eq
#guard_axioms segRun_libs_holds
#guard_axioms segRun_of_libs_holds
#guard_axioms walkFrom_of_mem_eq
#guard_axioms walkFrom_of_mem_holds

end Deployment.P06.Target
