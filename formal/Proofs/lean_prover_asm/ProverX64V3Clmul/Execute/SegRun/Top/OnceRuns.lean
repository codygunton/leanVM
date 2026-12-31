module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunAtOnce
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Joins
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ShortEntry
import ProverAsm.Heavy

/-!
# `segments::run`'s contract at `execute_once`'s calls, from the callees' contracts (x86-64)

- `OnceFam`: the contexts of one call: they start with the ready state, and have what the passes and the dispatches take; the context after the pool's setup is one;
- `onceRuns_of_libs`: `OnceRuns`, by `segRun_joins` and `joins_of` for that family;
- `segRun_of_libs`: `SegRunAtOnce`, whatever the state of the process's pool; `segRun_of_libs_tight`: `SegRunAtTight`, with the kit for few shared reads (`FewKit`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit fixedKit rowsHeld)

@[expose] public section

/-- **The contexts of the call `e`**: they start with the ready state, and have what the passes and the dispatches take. `Sc`: a claim's stack. -/
def OnceFam [Host] (cell : BitVec 64) (off Sd Sc : Nat) (σs : RtState) (ms : MachineData) (H : BitVec 64 → Prop) (e c : Ctx) : Prop :=
  (∃ M, ReadyCtx cell off σs ms e c H M) ∧ CallLib c (e.σ0.tls 0) cell off Sd ∧ LaunchLib c off Sc

/-- **The stops of `segments::run`**: those of its claims, `J`, may be a dispatch's, take the failed allocations and are the caller's. -/
structure ClaimStops [Kraken.Labels] (J Stp : MachineState → Prop) : Prop where
  ok : StopsOk J
  alloc : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → J st
  sub : ∀ st, J st → Stp st

/-- **For the runs of the plan `plan` from the state `x0`**, each call `c` with the callees' contracts has its claims' stops in `J` and its own in `Stp`. `Sc`: a claim's stack. -/
def PlanStops [Host] (J Stp : MachineState → Prop) (rt : Runtime) (off Sc : Nat) (plan : ProverAsm.Model.Execute.Plan) (x0 : WalkState GPow) : Prop :=
  ∀ (c : Ctx) (R : BitVec 64 → Prop) (tls cell : BitVec 64) (Sd : Nat), c.K = fixedKit R rowsHeld → c.rt = rt → c.plan = plan → c.x0 = x0 → CallLib c tls cell off Sd →
    LaunchLib c off Sc → Prep.ClaimRuns J c Sc ∧ RunStops Stp c

/-- **For the runs of the plan `plan` from the state `x0` with a kit that satisfies `A`**, each call `c` with the callees' contracts has its claims' stops in `J` and its own in `Stp`. `Sc`: a claim's stack. -/
def KitStops [Host] (A : MemWalkKit → Prop) (J Stp : MachineState → Prop) (rt : Runtime) (off Sc : Nat) (plan : ProverAsm.Model.Execute.Plan) (x0 : WalkState GPow) : Prop :=
  ∀ (c : Ctx) (tls cell : BitVec 64) (Sd : Nat), A c.K → c.rt = rt → c.plan = plan → c.x0 = x0 → CallLib c tls cell off Sd →
    LaunchLib c off Sc → Prep.ClaimRuns J c Sc ∧ RunStops Stp c

/-- **What the callees give each call of `segments::run` by `execute_once`**. `KE`: the workers' kit's entries. -/
def OnceLibs [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off Sd Sc : Nat) (σs : RtState) (ms : MachineData)
    (KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Prop :=
  ∀ (R H : BitVec 64 → Prop) (e : Ctx), e.K = fixedKit R rowsHeld → e.KSreads = R → e.KSentries = KE R → e.rt = rt → e.S = S →
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code e.k → OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e →
    CallLib e (e.σ0.tls 0) cell off Sd ∧ LaunchLib e off Sc

/-- **`OnceLibs` for the calls whose kit satisfies `A`**, with the reads `R`. -/
def OnceLibsAt [Host] (A : MemWalkKit → Prop) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off Sd Sc : Nat) (σs : RtState) (ms : MachineData)
    (KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Prop :=
  ∀ (R H : BitVec 64 → Prop) (e : Ctx), A e.K → e.K.reads = R → e.KSreads = R → e.KSentries = KE R → e.rt = rt → e.S = S →
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code e.k → OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e →
    CallLib e (e.σ0.tls 0) cell off Sd ∧ LaunchLib e off Sc

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr off Sd Sc : Nat} {cell : BitVec 64} {σs : RtState} {ms : MachineData}
  {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **With the stops of a dispatch** (`JoinStop`): each allocation failure, and `resume_unwind`. -/
theorem PlanStops.wide {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (h1 : ∀ st, Prep.JoinStop st → Stp st) : PlanStops Prep.JoinStop Stp rt off Sc plan x0 :=
  fun _ _ _ _ _ _ _ _ _ L F ↦ ⟨F.runs, .wide L fun st h ↦ h1 st (.inl h)⟩

theorem KitStops.wide {A : MemWalkKit → Prop} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (h1 : ∀ st, Prep.JoinStop st → Stp st) : KitStops A Prep.JoinStop Stp rt off Sc plan x0 :=
  fun _ _ _ _ _ _ _ _ L F ↦ ⟨F.runs, .wide L fun st h ↦ h1 st (.inl h)⟩

/-- At a fixed kit. -/
theorem PlanStops.kit {J : MachineState → Prop} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (h : PlanStops J Stp rt off Sc plan x0) :
    KitStops FixedKit J Stp rt off Sc plan x0 := fun c tls cell Sd ⟨R, hK⟩ ↦ h c R tls cell Sd hK

theorem ClaimStops.wide (h1 : ∀ st, Prep.JoinStop st → Stp st) : ClaimStops Prep.JoinStop Stp := ⟨Prep.joinStop_ok, fun _ h ↦ .inl h.1, h1⟩

/-- At a fixed kit. -/
theorem OnceLibs.fixed (h : OnceLibs rt S cell off Sd Sc σs ms KE) : OnceLibsAt FixedKit rt S cell off Sd Sc σs ms KE :=
  fun R H e a0 a1 ↦ h R H e (a0.of_reads a1)

/-- **`onceRuns_of_libs_at` for the calls whose kit satisfies `A`**, for the calls with the plan `plan` and the first state `x0` (`hT`). -/
theorem onceRuns_of_libs_for {A : MemWalkKit → Prop} {tb : BitVec 64} {J : MachineState → Prop} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (hJ : ClaimStops J Stp) (hT : KitStops A J Stp rt off Sc plan x0)
    (h2 : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp rt tb off) (hS : Sr ≤ S)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hc : Contracts rt Sr tb cell off) (hlib : OnceLibsAt A rt S cell off Sd Sc σs ms KE) :
    OnceRunsFor A (fun p s ↦ p = plan ∧ s = x0) (fun s ↦ LoopBy s ∧ ShortBy s) Stp rt S cell off σs ms KE := by
  intro R H e a0 a1 a2 a3 a4 a5 hp hF hE
  obtain ⟨L, F⟩ := hlib R H e a0 a1 a2 a3 a4 a5 hp hE
  have ht : e.σ0.tls 0 = tb := hE.ready.elim fun _ K ↦ BitVec.add_left_inj _ |>.mp (K.ready.st.cellEq.symm.trans hcell)
  have hG : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → CallLib c (e.σ0.tls 0) cell off Sd := fun h ↦ h.2.1
  have keep : ∀ c : Ctx, PassKeeps c fun s ↦ LoopBy s ∧ ShortBy s := fun c ↦ by
    intro s y w hw hb hs
    exact ⟨hs.1.pass hw hb, hs.2.pass hw hb⟩
  have hP : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → Prep.ClaimRuns J c Sc ∧ RunStops Stp c := fun h ↦ h.1.elim fun _ hr ↦
    hT _ _ _ _ (hr.from.kit ▸ a0) (hr.from.rt.trans a4) (hr.from.plan.trans hF.1) (hr.from.start.trans hF.2) h.2.1 h.2.2
  have K : Joins (OnceFam cell off Sd Sc σs ms H e) (fun s ↦ LoopBy s ∧ ShortBy s) Stp :=
    joins_of_at hJ.ok hJ.alloc (fun h ↦ (hP h).1) hG (fun h ↦ h.2.2) (fun s (h : LoopBy s ∧ ShortBy s) ↦ h.1) (fun h K ↦
      ⟨h.1.elim fun _ hr ↦ ⟨_, hr.setup hE.pre.rt.2.2.1 (fun b hb ↦ (hE.pre.live b hb).1) hE.writes K⟩, h.2.1.cold K, h.2.2.cold K⟩) hJ.sub fun {c} h hw ↦ by
      have hr : c.rt = rt := (h.1.elim fun _ hr ↦ hr.from.rt).trans a4
      rw [hr, ht]
      exact h2 (h.1.elim fun _ hr ↦ hr.pool_cold hw)
  exact ⟨OnceFam cell off Sd Sc σs ms H e, fun c h ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.join.lib.placed, h.2.1.join.lib.layout, h.2.1.finish.reads⟩,
    segRun_joins_at hG K (fun _ h ↦ h) (fun {c} _ ↦ keep c) (fun h ↦ (hP h).2) ⟨hE.ready, L, F⟩ hE.pre (by rw [a4, ht]; exact hc)
      (a5 ▸ hS) hE.pool hE.loop⟩

/-- **`onceRuns_of_libs` for each stop set `J`** of the claims, for the calls with the plan `plan` and the first state `x0` (`hT`). -/
theorem onceRuns_of_libs_at {tb : BitVec 64} {J : MachineState → Prop} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (hJ : ClaimStops J Stp) (hT : PlanStops J Stp rt off Sc plan x0)
    (h2 : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp rt tb off) (hS : Sr ≤ S)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hc : Contracts rt Sr tb cell off) (hlib : OnceLibs rt S cell off Sd Sc σs ms KE) :
    OnceRunsAt (fun p s ↦ p = plan ∧ s = x0) (fun s ↦ LoopBy s ∧ ShortBy s) Stp rt S cell off σs ms KE :=
  fun R H e a1 ↦ onceRuns_of_libs_for hJ hT.kit h2 hS hcell hc hlib.fixed R H e ⟨R, a1⟩ (by rw [a1]; rfl)

/-- **The runs of `segments::run`**, from its callees' contracts. `h1`, `h2`: the stops of a dispatch and of the pool's setup are the caller's; `hc`, `hS`: the C library, at
the dispatcher's thread pointer `tb` (`hcell`). -/
theorem onceRuns_of_libs {tb : BitVec 64} (h1 : ∀ st, Prep.JoinStop st → Stp st) (h2 : SetupStops Stp rt tb off) (hS : Sr ≤ S)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hc : Contracts rt Sr tb cell off) (hlib : OnceLibs rt S cell off Sd Sc σs ms KE) :
    OnceRuns (fun s ↦ LoopBy s ∧ ShortBy s) Stp rt S cell off σs ms KE :=
  fun R H e a1 a2 a3 a4 a5 hp hE ↦ onceRuns_of_libs_at (.wide h1) (.wide h1) (fun _ ↦ h2.poolEnds) hS hcell hc hlib R H e a1 a2 a3 a4 a5 hp ⟨rfl, rfl⟩ hE

/-- **`segRun_of_libs` for each stop set `J`** of the claims, at the program's plan and first state (`hT`). -/
theorem segRun_of_libs_at [CallShape] {tb : BitVec 64} {S0 k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {H0 : BitVec 64 → Prop} {J : MachineState → Prop}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hroom : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (hJ : ClaimStops J Stp)
    (hT : PlanStops J Stp rt off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (h2 : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp rt tb off) (hS : Sr ≤ S)
    (hc : Contracts rt Sr tb (tb + addrOf workerIdDtpoffLabel) off)
    (hlib : OnceLibs rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE) : SegRunAtOnce Stp rt tb off S0 S x program σs H0 ms :=
  segRun_atOnce_at hp hal hroom ⟨loopBy_seed, ShortBy.start hv hsp⟩ (onceRuns_of_libs_at hJ hT h2 hS rfl hc hlib)

/-- **`segRun_of_libs_at` for the calls with few shared reads** (`SegRunAtTight`). -/
theorem segRun_of_libs_tight [CallShape] {tb : BitVec 64} {S0 k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {H0 : BitVec 64 → Prop} {J : MachineState → Prop}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hroom : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (hJ : ClaimStops J Stp)
    (hT : KitStops FewKit J Stp rt off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (h2 : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp rt tb off) (hS : Sr ≤ S)
    (hc : Contracts rt Sr tb (tb + addrOf workerIdDtpoffLabel) off)
    (hlib : OnceLibsAt FewKit rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE) : SegRunAtTight Stp rt tb off S0 S x program σs H0 ms :=
  segRun_atTight hp hal hroom ⟨loopBy_seed, ShortBy.start hv hsp⟩ (onceRuns_of_libs_for hJ hT h2 hS rfl hc hlib)

/-- **`segments::run`'s contract at `execute_once`'s calls**, warm and cold, from its callees' contracts (`hlib`). `hal`: the constant pools' alignment in the image;
`hv`, `hsp`: the input and the program of the run, which bound the streams. -/
theorem segRun_of_libs [CallShape] {tb : BitVec 64} {S0 k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {H0 : BitVec 64 → Prop}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hroom : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (h1 : ∀ st, Prep.JoinStop st → Stp st) (h2 : SetupStops Stp rt tb off) (hS : Sr ≤ S)
    (hc : Contracts rt Sr tb (tb + addrOf workerIdDtpoffLabel) off)
    (hlib : OnceLibs rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE) : SegRunAtOnce Stp rt tb off S0 S x program σs H0 ms :=
  segRun_of_libs_at hp hal hroom hv hsp (.wide h1) (.wide h1) (fun _ ↦ h2.poolEnds) hS hc hlib

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceRuns_of_libs_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceRuns_of_libs
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceRuns_of_libs_for
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs_tight
