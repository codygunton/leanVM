module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunAtOnce
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Joins
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ShortEntry
import ProverAsm.Heavy

/-!
# `segments::run`'s contract at `execute_once`'s calls, from the callees' contracts (x86-64)

- `OnceFam`: the contexts of one call: they start with the ready state, and have what the passes and the dispatches take; the context after the pool's setup is one;
- `onceRuns_of_libs`: `OnceRuns`, by `segRun_joins` and `joins_of` for that family;
- `segRun_of_libs`: `SegRunAtOnce`, whatever the state of the process's pool.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

@[expose] public section

/-- **The contexts of the call `e`**: they start with the ready state, and have what the passes and the dispatches take. `Sc`: a claim's stack. -/
def OnceFam [Host] (cell : BitVec 64) (off Sd Sc : Nat) (σs : RtState) (ms : MachineData) (H : BitVec 64 → Prop) (e c : Ctx) : Prop :=
  (∃ M, ReadyCtx cell off σs ms e c H M) ∧ CallLib c (e.σ0.tls 0) cell off Sd ∧ LaunchLib c off Sc

/-- **What the callees give each call of `segments::run` by `execute_once`**. `KE`: the workers' kit's entries. -/
def OnceLibs [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off Sd Sc : Nat) (σs : RtState) (ms : MachineData)
    (KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Prop :=
  ∀ (R H : BitVec 64 → Prop) (e : Ctx), e.K = fixedKit R rowsHeld → e.KSreads = R → e.KSentries = KE R → e.rt = rt → e.S = S →
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code e.k → OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e →
    CallLib e (e.σ0.tls 0) cell off Sd ∧ LaunchLib e off Sc

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr off Sd Sc : Nat} {cell : BitVec 64} {σs : RtState} {ms : MachineData}
  {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **The runs of `segments::run`**, from its callees' contracts. `h2`: the stops of a failed allocation and of the pool's setup are the caller's; `hc`, `hS`: the C library, at
the dispatcher's thread pointer `tb` (`hcell`). -/
theorem onceRuns_of_libs {tb : BitVec 64} (h2 : SetupStops Stp rt tb off) (hS : Sr ≤ S)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hc : Contracts rt Sr tb cell off) (hlib : OnceLibs rt S cell off Sd Sc σs ms KE) :
    OnceRuns (fun s ↦ LoopBy s ∧ ShortBy s) Stp rt S cell off σs ms KE := by
  intro R H e a1 a2 a3 a4 a5 hp hE
  obtain ⟨L, F⟩ := hlib R H e a1 a2 a3 a4 a5 hp hE
  have ht : e.σ0.tls 0 = tb := hE.ready.elim fun _ K ↦ BitVec.add_left_inj _ |>.mp (K.ready.st.cellEq.symm.trans hcell)
  have hG : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → CallLib c (e.σ0.tls 0) cell off Sd := fun h ↦ h.2.1
  have keep : ∀ c : Ctx, PassKeeps c fun s ↦ LoopBy s ∧ ShortBy s := fun c ↦ by
    intro s y w hw hb hs
    exact ⟨hs.1.pass hw hb, hs.2.pass hw hb⟩
  have J : Joins (OnceFam cell off Sd Sc σs ms H e) (fun s ↦ LoopBy s ∧ ShortBy s) Stp :=
    joins_of hG (fun h ↦ h.2.2) (fun s (h : LoopBy s ∧ ShortBy s) ↦ h.1) (fun h K ↦
      ⟨h.1.elim fun _ hr ↦ ⟨_, hr.setup hE.pre.rt.2.2.1 (fun b hb ↦ (hE.pre.live b hb).1) hE.writes K⟩, h.2.1.cold K, h.2.2.cold K⟩) fun {c} h ↦ by
      have hr : c.rt = rt := (h.1.elim fun _ hr ↦ hr.from.rt).trans a4
      rw [hr, ht]
      exact h2
  have noErr : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → ∀ err, ¬ c.Run' c.x0 (.error err) := fun {c} h err ↦ h.1.elim fun _ hr ↦ by
    show ¬ ProverAsm.Model.Segments.Loops (ProverAsm.Model.Segments.execDriver c.plan) (ProverAsm.Model.Segments.segMachine c.plan) c.threads c.x0 _
    rw [hr.from.plan, hr.from.num, hr.from.start]
    exact hE.fits.noErr _ err
  exact ⟨OnceFam cell off Sd Sc σs ms H e, fun c h ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.join.lib.placed, h.2.1.join.lib.layout, h.2.1.finish.reads⟩,
    segRun_joins hG J (fun _ h ↦ h) (·.2.2.bare) (fun {c} _ ↦ keep c) noErr h2.alloc ⟨hE.ready, L, F⟩ hE.pre (by rw [a4, ht]; exact hc)
      (a5 ▸ hS) hE.pool hE.loop⟩

/-- **`segments::run`'s contract at `execute_once`'s calls**, warm and cold, from its callees' contracts (`hlib`). `hal`: the constant pools' alignment in the image;
`hv`, `hsp`: the input and the program of the run, which bound the streams; `hN`: the model's run gives no error and has room. -/
theorem segRun_of_libs {tb : BitVec 64} {S0 k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {H0 : BitVec 64 → Prop}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hroom : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (hN : RunFits (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (ProverX64V3Clmul.Execute.ExecOnce.seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (h2 : SetupStops Stp rt tb off) (hS : Sr ≤ S)
    (hc : Contracts rt Sr tb (tb + addrOf workerIdDtpoffLabel) off)
    (hlib : OnceLibs rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE) : SegRunAtOnce Stp rt tb off S0 S x program σs H0 ms :=
  segRun_atOnce hp hal hroom ⟨loopBy_seed, ShortBy.start hv hsp⟩ hN (onceRuns_of_libs h2 hS rfl hc hlib)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceRuns_of_libs
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs
