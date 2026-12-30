module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRun
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `execute_once` to the interpreter's call, its stops in the run (x86-64)

**`seed_tied`**: `seed_at_run` for any pool. A stop is a failed allocation (`AllocAbort`), or a stop inside a setup that this run calls (`SetupStopIn`).
**`seed_cold`**: the same with the wider set `ColdStop`.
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
open ProverX64V3Clmul.DispKit (ColdStop SetupStopIn setupStops_abort eventually_tied)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkMemPre)
open ProverX64V3Clmul.Shim (WitnessIn)
open LeanVM.Parameters (E)

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState}
  {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **The run from the call `m` of `execute_once`** ends at the interpreter's call, at a failed allocation, or at a stop inside a setup that this run calls. -/
theorem seed_tied {Sl Sw Sc k ks ke : Nat} {seg : Bool} (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hb : TablesBuilt m0.dmem) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m) :
    ∃ (wb : List HeapBlock) (P : PoolSt), WitnessIn shimRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧
      (∀ b ∈ wb, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m) ∧ P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧
      Eventually (step1 Host.exe) (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off ⟨m, Host.addrOf k⟩ st) ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
        (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
          ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
        EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
          (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
          x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
          (DispatchWr σ tb P m.dmem T)
          (CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data)
          S T k ke ks seg r t st) ⟨m, Host.addrOf k⟩ := by
  have hset := setupStops_abort (G := fun st ↦ AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off ⟨m, Host.addrOf k⟩ st) (rt := rt.withBudget Sl) (tb := tb) (off := off)
    (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h
  obtain ⟨wb, P, hw, hwb, hP, he⟩ := seed_at_run hpl hks hke hcode hs loaded hb hsp hv hmf hRC hdk henv h1 h2 h3 hset.alloc (fun _ h ↦ h) allocAbort_ok (.of_setups hset.alloc hset) h
  refine ⟨wb, P, hw, hwb, hP, (eventually_tied (s := ⟨m, Host.addrOf k⟩) (he.mono fun st a ↦ ?_)).mono fun _ ↦ Or.symm⟩
  exact a.elim .inr .inl

/-- **The same with the stops `ColdStop`.** -/
theorem seed_cold {Sl Sw Sc k ks ke : Nat} {seg : Bool} (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hb : TablesBuilt m0.dmem) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m) :
    ∃ (wb : List HeapBlock) (P : PoolSt), WitnessIn shimRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧
      (∀ b ∈ wb, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m) ∧ P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧
      Eventually (step1 Host.exe) (fun st ↦ ColdStop st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
        (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
          ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
        EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
          (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
          x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
          (DispatchWr σ tb P m.dmem T)
          (CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data)
          S T k ke ks seg r t st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨wb, P, hw, hwb, hP, he⟩ := seed_tied hpl hks hke hcode hs loaded hb hsp hv hmf hRC hdk henv h1 h2 h3 h
  exact ⟨wb, P, hw, hwb, hP, he.mono fun _ ↦ .imp_left fun a ↦ a.elim (fun a ↦ .inl a.1) fun a ↦ .inr a.setupStop⟩

end

#guard_axioms seed_tied
#guard_axioms seed_cold

end ProverX64V3Clmul.Execute.ExecOnce
