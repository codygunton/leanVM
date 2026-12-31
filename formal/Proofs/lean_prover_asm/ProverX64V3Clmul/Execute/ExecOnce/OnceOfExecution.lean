module

public import ProverX64V3Clmul.Execute.ExecOnce.ExecLoadedOf
public import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
public import ProverX64V3Clmul.Execute.ExecOnce.OnceCodeOf
public import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Heavy

/-!
# `execute_once` where the statement's executor halts (x86-64)

`once_of_execution`: `once_closed_in` with the serial run from the statement's execution (`serialRun_of_execute`) and the placed code from one list of placed functions
(`execCode_of_inventory`). `loaded` is `ExecLoaded` at the entry of `cpu::prove`: `ExecLoaded.of_first` or `ExecLoaded.of_later`, and `ExecLoaded.at_cpu`.

It says nothing of an input on which the statement's executor fails.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverX64V3Clmul.Execute.SegRun.Top (segRunCode)

public section

/-- **`execute_once` meets its contract in the published run's call of `cpu::prove`**, for the run that the statement's executor has. The other premises are `once_closed_in`'s. -/
theorem once_of_execution [CallShape] [Host] {Block : Type} {rt : Runtime} {S : Nat} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}
    {t : LeanVM.Semantics.Execution x.prog} {fns : List (Kraken.Label × List Directive)}
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok t)
    (hfns : onceCode ++ segRunCode ++ extraCode ⊆ fns.map Prod.snd) (hplaced : ∀ f ∈ fns, ∃ k, Placed f.2 k)
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) :
    ∃ m y es, SerialRun x program m y es ∧ y.1.unwrittenReads = #[] ∧
      OnceStops (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
        (pagedRepr Block) (rt.withBudget Sl) tb off (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  obtain ⟨m, y, es, hser, hr⟩ := serialRun_of_execute hv hsp hex
  obtain ⟨c1, c2, c3⟩ := execCode_of_inventory hfns hplaced
  exact ⟨m, y, es, hser, hr, once_closed_in_on hpl hps hkm c1 c2 c3 hs loaded hsp hv hser hRC hdk henv h1 h2 h3⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_of_execution
