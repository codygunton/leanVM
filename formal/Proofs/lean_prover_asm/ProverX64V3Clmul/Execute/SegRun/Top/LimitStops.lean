module

public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesOnPath
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `segments::run`'s internal stops occur only past the limit of the events (x86-64)

A claim of `segments::run` notes events in a list. The list overflows its capacity at `2 ^ 57` events. `eventsFit adv` says that no instruction's hints look at more than `2 ^ 30 - 8` cells, and then no
list gets there.

- `LimitStop adv`: a failed allocation; or, where `eventsFit adv` is false, any stop of a dispatch (`JoinStop`: also a capacity overflow, or a claim's panic raised again by `resume_unwind`);
- `limitStop_ok`: a dispatch's claims may have these stops;
- **`KitStops.limit`**: the runs of the input's plan, with a kit for few shared reads (`FewKit`), stop only so. **No premise on the input is added**: an input past the limit keeps the wide stops.

**`SegMode`**: how much a theorem on a run of Prove says of a stop in `segments::run`. `any`: any stop of a dispatch. `limit adv`: as `LimitStop`. `alloc`: a failed allocation and nothing else; for it
`eventsFit` is a premise (`SegMode.Ok`). `SegMode.passStops`: the passes of the published run's calls have these stops.

It does not say that such an input overflows a list, or that there is one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove (SerialRun)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (eventsFit)
open ProverAsm.Statement (Input ValidInput)
open ProverX64V3Clmul.Execute.ExecOnce (seedState)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- **A failed allocation, or a stop of a dispatch where some instruction's hints look at more cells than the limit.** -/
@[expose] public def LimitStop [Kraken.Labels] (adv : LeanVM.Prover.Exec.Advice) (st : MachineState) : Prop := AllocAbort st ∨ eventsFit adv = false ∧ JoinStop st

@[expose] public section

/-- **How much is said of a stop in `segments::run`**: nothing more (`any`); that it is a failed allocation, or `eventsFit adv` is false (`limit`); that it is a failed allocation (`alloc`). -/
inductive SegMode
  | any
  | limit (adv : LeanVM.Prover.Exec.Advice)
  | alloc

/-- **The stops `Sg` of `segments::run`, as far as the mode allows them.** -/
def SegMode.Stops [Kraken.Labels] : SegMode → (MachineState → Prop) → MachineState → Prop
  | .any, Sg, st => Sg st
  | .limit adv, Sg, st => AllocAbort st ∨ eventsFit adv = false ∧ Sg st
  | .alloc, _, st => AllocAbort st

/-- **What the mode asks of the run's advice `adv`**: `limit` is for the same; `alloc` asks that `eventsFit adv` is true. -/
def SegMode.Ok (adv : LeanVM.Prover.Exec.Advice) : SegMode → Prop
  | .any => True
  | .limit a => a = adv
  | .alloc => eventsFit adv = true

end

public section

/-- Within the limit it is a failed allocation. -/
theorem LimitStop.abort [Kraken.Labels] {adv : LeanVM.Prover.Exec.Advice} {st : MachineState} (h : LimitStop adv st) (hf : eventsFit adv = true) : AllocAbort st :=
  h.resolve_right fun h ↦ Bool.noConfusion (hf.symm.trans h.1)

/-- It is a stop of a dispatch. -/
theorem LimitStop.join [Kraken.Labels] {adv : LeanVM.Prover.Exec.Advice} {st : MachineState} (h : LimitStop adv st) : JoinStop st :=
  h.elim (fun h ↦ .inl h.1) And.right

/-- **They may be the stops of a dispatch's claims.** -/
theorem limitStop_ok [Kraken.Labels] {adv : LeanVM.Prover.Exec.Advice} : StopsOk (LimitStop adv) := by
  cases hf : eventsFit adv with
  | false => exact ⟨fun st h ↦ joinStop_ok.1 st h.join, .inr fun _ h ↦ .inr ⟨hf, .inr h⟩⟩
  | true => exact ⟨fun st h ↦ joinStop_ok.1 st h.join, .inl fun _ h ↦ (h.abort hf).2⟩

section
variable [Kraken.Labels] {Sg Sg' : MachineState → Prop} {st : MachineState}

/-- A failed allocation is allowed in each mode. -/
theorem SegMode.ofAbort (md : SegMode) (hA : ∀ st, AllocAbort st → Sg st) (h : AllocAbort st) : md.Stops Sg st := by
  cases md with
  | any => exact hA st h
  | limit _ => exact .inl h
  | alloc => exact h

/-- What a mode allows is one of the stops. -/
theorem SegMode.Stops.sub {md : SegMode} (h : md.Stops Sg st) (hA : ∀ st, AllocAbort st → Sg st) : Sg st := by
  cases md with
  | any => exact h
  | limit _ => exact h.elim (hA st) And.right
  | alloc => exact hA st h

theorem SegMode.Stops.map {md : SegMode} (h : md.Stops Sg st) (hS : ∀ st, Sg st → Sg' st) : md.Stops Sg' st := by
  cases md with
  | any => exact hS st h
  | limit _ => exact h.imp_right (And.imp_right (hS st))
  | alloc => exact h

/-- In each mode they may be the stops of a dispatch's claims. -/
theorem SegMode.stopsOk (md : SegMode) : StopsOk (md.Stops JoinStop) := by
  cases md with
  | any => exact joinStop_ok
  | limit _ => exact limitStop_ok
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
    (hmd : md.Ok x.adv) (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) {c : Ctx} {S : Nat} (hk : FewKit c.K)
    (h1 : c.plan = (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1)
    (h2 : c.x0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
    (hp : Merge.MergePlaced) (hR : LibSpecs c.rt c.rt.budget) (F : Serial.LaunchLib c off S) (hst : ∀ st, md.Stops JoinStop st → Stp st) : PassStops (md.Stops JoinStop) Stp c S := by
  cases md with
  | any => exact .wide F hst
  | alloc => exact .narrow (runFits_start hv hsp hser hmd) hk h1 h2 hp hR F hst
  | limit a =>
    obtain rfl : a = x.adv := hmd
    cases hf : eventsFit x.adv with
    | false =>
      rw [show SegMode.Stops (.limit x.adv) JoinStop = JoinStop from funext fun _ ↦ propext ⟨LimitStop.join, fun h ↦ .inr ⟨hf, h⟩⟩]
      exact .wide F fun st h ↦ hst st (.inr ⟨hf, h⟩)
    | true =>
      rw [show SegMode.Stops (.limit x.adv) JoinStop = AllocAbort from funext fun _ ↦ propext ⟨(LimitStop.abort · hf), .inl⟩]
      exact .narrow (runFits_start hv hsp hser hf) hk h1 h2 hp hR F fun st h ↦ hst st (.inl h)

/-- **The stops of the runs of the input's plan**, from the program's first state. `hser`: the serial run. -/
theorem KitStops.limit [WalkMem.SitesLaw] (hp : Merge.MergePlaced) (hR : LibSpecs rt rt.budget) {x : Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) (hst : ∀ st, LimitStop x.adv st → Stp st) :
    KitStops FewKit (LimitStop x.adv) Stp rt off Sc (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) := by
  cases hf : eventsFit x.adv with
  | false =>
    rw [show LimitStop x.adv = JoinStop from funext fun _ ↦ propext ⟨LimitStop.join, fun h ↦ .inr ⟨hf, h⟩⟩]
    exact .wide fun st h ↦ hst st (.inr ⟨hf, h⟩)
  | true =>
    rw [show LimitStop x.adv = AllocAbort from funext fun _ ↦ propext ⟨(·.abort hf), .inl⟩]
    exact .narrow hp hR (runFits_start hv hsp hser hf) fun st h ↦ hst st (.inl h)

theorem ClaimStops.limit {adv : LeanVM.Prover.Exec.Advice} (hst : ∀ st, LimitStop adv st → Stp st) : ClaimStops (LimitStop adv) Stp := ⟨limitStop_ok, fun _ h ↦ .inl h, hst⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.limitStop_ok
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.KitStops.limit
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.SegMode.passStops
