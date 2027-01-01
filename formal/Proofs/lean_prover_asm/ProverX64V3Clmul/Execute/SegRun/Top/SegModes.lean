module

public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesOnPath
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# What a theorem says of a stop in `segments::run` (x86-64)

**`SegMode`**: how much a theorem on a run of Prove says of a stop in `segments::run`. `any`: any stop of a dispatch (`JoinStop`: a failed allocation, a capacity overflow, or a claim's panic raised again by
`resume_unwind`). `alloc`: a failed allocation and nothing else. Each is true of the runs of the input's plan. They differ where a theorem says that no stop is before a state: with `any` it excludes more.

`SegMode.passStops`: the passes of the published run's calls have these stops. `PassStops.narrow`: so they have them where the model's run gives no error (`RunFits`), with a kit for few shared reads
(`FewKit`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove (SerialRun)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Statement (Input ValidInput)
open ProverX64V3Clmul.Execute.ExecOnce (seedState)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **How much is said of a stop in `segments::run`**: nothing more (`any`), or that it is a failed allocation (`alloc`). -/
inductive SegMode
  | any
  | alloc

/-- **The stops `Sg` of `segments::run`, as far as the mode allows them.** -/
def SegMode.Stops [Kraken.Labels] : SegMode → (MachineState → Prop) → MachineState → Prop
  | .any, Sg, st => Sg st
  | .alloc, _, st => AllocAbort st

end

public section

section
variable [Kraken.Labels] {Sg Sg' : MachineState → Prop} {st : MachineState}

/-- A failed allocation is allowed in each mode. -/
theorem SegMode.ofAbort (md : SegMode) (hA : ∀ st, AllocAbort st → Sg st) (h : AllocAbort st) : md.Stops Sg st := by
  cases md with
  | any => exact hA st h
  | alloc => exact h

/-- What a mode allows is one of the stops. -/
theorem SegMode.Stops.sub {md : SegMode} (h : md.Stops Sg st) (hA : ∀ st, AllocAbort st → Sg st) : Sg st := by
  cases md with
  | any => exact h
  | alloc => exact hA st h

theorem SegMode.Stops.map {md : SegMode} (h : md.Stops Sg st) (hS : ∀ st, Sg st → Sg' st) : md.Stops Sg' st := by
  cases md with
  | any => exact hS st h
  | alloc => exact h

/-- In each mode they may be the stops of a dispatch's claims. -/
theorem SegMode.stopsOk (md : SegMode) : StopsOk (md.Stops JoinStop) := by
  cases md with
  | any => exact joinStop_ok
  | alloc => exact allocAbort_ok

end

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {off Sc : Nat}

/-- **The passes with all stops of a dispatch.** -/
theorem PassStops.wide {c : Ctx} {S : Nat} (F : Serial.LaunchLib c off S) (hst : ∀ st, JoinStop st → Stp st) : PassStops JoinStop Stp c S :=
  ⟨F.runs, fun h ↦ hst _ (.inl h.1), fun _ h ↦ hst _ (.inl (ProverX64V3Clmul.Runtime.FailStop.atAlloc h)), fun h ↦ hst _ (.inl h.atAlloc)⟩

/-- **The passes of a run that fits**, with a kit for few reads: only a failed allocation. `hp`, `hR`: as in `KitStops.narrow`. -/
theorem PassStops.narrow [WalkMem.SitesLaw] {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (hf : RunFits plan x0) {c : Ctx} {S : Nat} (hk : FewKit c.K) (h1 : c.plan = plan) (h2 : c.x0 = x0)
    (hp : Merge.MergePlaced) (hR : LibSpecs c.rt c.rt.budget) (F : Serial.LaunchLib c off S) (hst : ∀ st, AllocAbort st → Stp st) : PassStops AllocAbort Stp c S := by
  subst h1 h2
  obtain ⟨_, hps⟩ := F.closure
  have hS : c.rt.budget + 1008 ≤ c.S + WalkMem.walkFrame := by
    have h1 := F.claimRoom
    have h2 := F.room
    omega
  have hb : Merge.BareMerge c := ⟨WalkMem.BareKit.short hk.1, WalkMem.memConflictBareHole_of_lib hp.mem hR (by omega), WalkMem.memSpreadBareHole_of_lib hp.mem hR hS⟩
  exact ⟨Prep.claimRuns_narrow hps F.code F.claimRoom F.table (WalkMem.BareKit.short hk.1) hk.2 hf.room, hst _,
    fun hc h ↦ hst _ (ProverX64V3Clmul.Runtime.FailStop.abort h fun ⟨_, he⟩ ↦ hf.noErr _ _ (he.run hc)), fun h ↦ hst _ (h.abort fun h ↦ h.2 hb)⟩

/-- **The stops of the passes of the input's plan**, from the program's first state, in each mode. `hser`: the serial run. -/
theorem SegMode.passStops [WalkMem.SitesLaw] {md : SegMode} {x : Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) {c : Ctx} {S : Nat} (hk : FewKit c.K)
    (h1 : c.plan = (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1)
    (h2 : c.x0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
    (hp : Merge.MergePlaced) (hR : LibSpecs c.rt c.rt.budget) (F : Serial.LaunchLib c off S) (hst : ∀ st, md.Stops JoinStop st → Stp st) : PassStops (md.Stops JoinStop) Stp c S := by
  cases md with
  | any => exact .wide F hst
  | alloc => exact .narrow (runFits_start hv hsp hser) hk h1 h2 hp hR F hst

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.SegMode.passStops
