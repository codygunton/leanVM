module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRun
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `execute_once` to the interpreter's call, in a run of `cpu::prove` that starts with the pool set up (x86-64)

**`seed_ready`**: `seed_at_run` where the only stop is a failed allocation (`AllocAbort`): no setup is called.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput SliceAt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Plan WalkState planNew maxCells Compiled)
open ProverAsm.Model.End (HeapBlock ProgramRepr shimRepr_name elemsBlocks elemBlocks programBlocks)
open ProverAsm.Model.End.Repr (shimRepr shimRepr_laws)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkMemPre)
open ProverX64V3Clmul.Shim (WitnessIn)
open LeanVM.Parameters (E)

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState}
  {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **`seed_at_run` for a pool that is set up at the entry of `cpu::prove`** (`hu`): the interpreter's call, or a failed allocation. -/
theorem seed_ready {Sl Sw Sc k ks ke : Nat} {seg : Bool} (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hb : TablesBuilt m0.dmem) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hu : ¬ PoolUninit m0.dmem)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m) :
    ∃ (wb : List HeapBlock) (P : PoolSt), WitnessIn shimRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧
      (∀ b ∈ wb, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m) ∧ P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧
      Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
        (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
          ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
        EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
          (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
          x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
          (DispatchWr σ tb P m.dmem T)
          (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧ TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data)
          S T k ke ks seg r t st) ⟨m, Host.addrOf k⟩ :=
  seed_at_run hpl hks hke hcode hs loaded hb hsp hv hmf hRC hdk henv h1 h2 h3 (fun _ h ↦ h) (fun _ h ↦ h) allocAbort_ok (.of_ready (fun _ h ↦ h) hu) h

end

#guard_axioms seed_ready

end ProverX64V3Clmul.Execute.ExecOnce
