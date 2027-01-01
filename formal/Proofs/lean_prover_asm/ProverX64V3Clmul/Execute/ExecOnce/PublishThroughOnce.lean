module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverAsm.Heavy

/-!
# The published run goes through the return of `execute_once` (x86-64)

**`publish_through_once`**: `publish_through_second` with a contract for the second call of `execute_once`, so that it is no cut. The run from `cpu::prove`'s call comes to its first call of
`execute_once`, at `c`, and *from each return of this call* with its postcondition it goes on to `prove_execution`'s entry with the published run, or to a stop of the second call.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.CpuProve (AtWith)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce)

public section

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- **From `cpu::prove`'s call through the return of `execute_once` to `prove_execution`'s entry.** The premises are those of `publish_to_execution_blocks`. `c`: the first call of `execute_once`,
with its precondition; from each return `r` of it with its postcondition, `prove_execution`'s entry for the published run, or a stop of the second call, which is made after `None`. -/
theorem publish_through_once [CallShape] {k k' : Nat} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith k m0 w ∧ AtFirstOnce k' w.data c ∧
      ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (callRepr.only (· = program)) rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 →
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun e ks) (pagedRepr Block) rt So σ0 H0 program true c.data r.data →
        Eventually (step1 Host.exe) (fun st ↦
          (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
            AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨ Stp st) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  refine (publish_through_second (N := fun e P ↦ e.mem.pages ≤ P) (Block := Block) (e := e) (ks := ks) hp hpw h hsh hb hmc hSo hS).mono fun c ⟨w, a1, a2, a3, rest⟩ ↦
    ⟨w, a1, a2, a3, fun r1 k1 k2 ⟨σ1, H1, k3⟩ ↦ (rest r1 k1 k2 σ1 H1 k3).bind fun st hst ↦ ?_⟩
  rcases hst with ⟨-, hst⟩ | ⟨-, g1, g2, g3⟩
  · exact .done _ (.inl hst)
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = Kraken.label! executeOnceLabel := g1
  exact (hone σ1 H1 program bl false d g2).bind fun r2 h2 ↦ h2.elim (fun ⟨b1, b2, b3⟩ ↦ (g3 r2 b1 b2 b3).mono fun _ h ↦ .inl h) fun h ↦ .done _ (.inr h)

end

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.publish_through_once
