import ProverX64V3Clmul.Execute.ExecOnce.CallPublication
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow

/-!
# `execute_as`: the two calls of `execute_once`, and the stops of a run

`restart_any` goes through `execute_as` for any stops and any results of `execute_once`. `stops_by_pool` removes from a contract's stops what the run itself excludes: a stop that no run from the start reaches, and, where the
pool was set up, a stop inside a setup.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End (ProgramRepr EntryTypes HeapBlock)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame ExecLoaded)
open ProverX64V3Clmul.DispKit (SetupStopIn)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.DispKit (SetupsEnd SetupStopOf Runs PoolStopFrom eventually_runsBy)
open ProverX64V3Clmul.Shim.ExecuteWith (once_called second_called)

/-- **The restart for any stops `Stp` and any results `R`** of `execute_once`. -/
theorem restart_any [Host] {Trace Block : Type} {Stp : MachineState → Prop} {V : ExecVocab} {PR : ProgramRepr} {C : ProverAsm.Model.Orch.Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block}
    {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc k : Nat} {x : Input} {Z : BitVec 64 → Prop} {σ₀ : RtState} {m₀ : MachineData}
    (hp : Placed ExecuteExecuteWith.code k) (hrun : ∀ program, ProverAsm.Contract.Prove.EntryImage.OnceRuns C R x program) (hone : ExecuteOnceSharedIn Stp V PR R XR rt Sc x Z σ₀ m₀) (hS : Sc + 672 ≤ S)
    {σ : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (hIn : ProverX64V3Clmul.Shim.ExecuteWith.In V Z σ₀ m₀ PR rt S σ H x program bl m) :
    Eventually (step1 Host.exe) (fun first ↦ first.pc = Kraken.label! executeOnceLabel ∧ ExecuteOncePre V Z σ₀ m₀ PR rt Sc σ H x program bl true first.data ∧
      Eventually (step1 Host.exe) (fun back ↦ Stp back ∨ ∃ σ1 H1, back.pc = Host.addrOf (k + 19) ∧ ProverX64V3Clmul.Shim.ExecuteWith.OnceAt V Z σ₀ m₀ XR rt σ H m (R program true) 328 σ1 H1 (fun _ ↦ 0) back.data ∧
        Eventually (step1 Host.exe) (fun out ↦
          let tag := ProverAsm.Model.End.fieldOf back.data.dmem (ProverX64V3Clmul.Shim.ExecuteWith.base m + 328#64) 0
          (tag ≠ 2 ^ 64 - 1 ∧ ProverX64V3Clmul.Shim.ExecuteWith.Done V C XR rt S σ H x program m out) ∨
          tag = 2 ^ 64 - 1 ∧ ProverX64V3Clmul.Shim.ExecuteWith.AtSecondOnce V Z σ₀ m₀ PR R XR rt S Sc σ H x program bl m k σ1 H1 out) back) first) ⟨m, Kraken.label! executeWithLabel⟩ := by
  have hS' : Sc + ProverX64V3Clmul.Shim.ExecuteWith.frameSize ≤ S := hS
  rw [show Kraken.label! executeWithLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine (once_called hp (Nat.le_trans (Nat.le_add_left _ _) hS') hIn).mono fun first hF ↦ ⟨hF.pc, hF.pre hS' hIn, ?_⟩
  have e1 := hone σ H program bl true first.data (hF.pre hS' hIn)
  rw [show (⟨first.data, Kraken.label! executeOnceLabel⟩ : MachineState) = first by rw [← hF.pc]] at e1
  refine e1.mono fun back h ↦ ?_
  rcases h with ⟨a1, a2, σ1, H1, a3⟩ | h
  · obtain ⟨g', hA⟩ := hF.back_left hS' hIn a1 a2 a3
    exact .inr ⟨σ1, H1, hA.pc, hA.p, second_called hp (hrun program) hS' hIn hA⟩
  · exact .inl h

/-- **The stops of a run from `s0`, by the pool's state**: from a contract for each choice of the setups' ends. -/
theorem stops_by_pool [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {d : DataMem} {s0 : MachineState} {P : (MachineState → Prop) → Prop}
    (h : ∀ Et Ep : MachineState → Prop, (PoolUninit d → SetupsEnd Et Ep rt tb off) → P fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) :
    ∃ Stp, P Stp ∧ ∀ st, Runs Host.exe s0 st → Stp st → AllocAbort st ∨ PoolUninit d ∧ SetupStopIn rt tb off s0 st := by
  by_cases hu : PoolUninit d
  · exact ⟨_, h (TopologyInitEnd AtStop) (PoolStopFrom tb off s0) fun _ ↦ .wide, fun st hr h ↦ (h.resolve_right fun hn ↦ hn hr).imp_right fun h ↦ ⟨hu, h⟩⟩
  · exact ⟨_, h (fun _ ↦ False) (fun _ ↦ False) fun h ↦ absurd h hu, fun st hr h ↦ (h.resolve_right fun hn ↦ hn hr).imp_right fun h ↦ (h.elim (fun ⟨_, _, _, _, h⟩ ↦ h.1) fun ⟨_, _, _, _, _, h⟩ ↦ h.1).elim⟩

/-- The run that reaches an end is a run from the start. -/
theorem runs_of [Host] {s0 : MachineState} {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) Q s0) : Eventually (step1 Host.exe) (fun st ↦ Q st ∧ Runs Host.exe s0 st) s0 :=
  eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h

/-- **`execute_once`'s contract for a program whose serial run halts**, with its stops by the setups' ends, where the advice fits (`eventsFit`): then no capacity overflow. -/
theorem once_known_ends [Host] {Et Ep : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc S k ks km : Nat} {rt : Runtime} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hf : eventsFit x.adv = true)
    (hpl : Placed ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : ExecOnce.OnceCode) (h : SegRunPlaced) (hx : ProverX64V3Clmul.Execute.ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es) (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off)
    (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : ExecOnce.EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off) (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw)
    (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) (hN : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ ProverX64V3Clmul.DispKit.SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st) ∨ ¬ ProverX64V3Clmul.DispKit.Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem)
      (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (ExecOnce.serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Unit ProverAsm.Contract.Prove.PagesOf) (rt.withBudget Sl)
      (S + segRunFrame + ExecOnce.frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := fun σ' H' program' bl' seg m' hm' ↦
  (ExecOnce.once_limit_exact (Block := Unit) (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk
    henv h1 h2 h3 s0 hN σ' H' program' bl' seg m' hm').mono fun _ h ↦ h.imp_right (·.imp_left fun h ↦ by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact Bool.noConfusion (h.1.symm.trans hf))



end ProverX64V3Clmul.Execute.ExecOnce
