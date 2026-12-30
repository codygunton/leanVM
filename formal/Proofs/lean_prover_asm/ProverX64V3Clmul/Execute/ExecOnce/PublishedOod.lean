module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePast
public import ProverAsm.Contract.Prove.Handoff.DropOod
import ProverAsm.Heavy

/-!
# The published run of `leanvm_prover_prove` to the end of `ood_sample` (x86-64)

**`PublishedEnd.ood`**: each state of `PublishedEnd` goes on to 3748 (`OodAt`), or to one of the other ends of `PastEnd`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Commit.X64.Keep (stack_eqs)

public section

/-- **From `PublishedEnd` to 3748.** The premises are among those of `prove_published`. -/
theorem PublishedEnd.ood [Host] {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off Sw So cd S : Nat}
    {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : LeanVM.Semantics.Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {st : MachineState}
    (h : PublishedEnd C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S Hm x Rp st) (K : RunCode cd) (L : ProveLink)
    (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) :
    Eventually (step1 Host.exe) (PastEnd (OodAt b.rt (execStack b + 8) cd tb x) C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S Hm x Rp) st := by
  have b1 := B.build
  have b3 := B.worker
  obtain ⟨-, e2, -, e4⟩ := stack_eqs b.rt.budget
  have hS8 : execStack b = b.S - 3968 := rfl
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  exact h.past fun F R D ↦ D.toOod F R L.commit L.claim K.commit K.main B.contracts (.of_kept B.df hlib.2.2.2.1) (by omega) (by omega)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.PublishedEnd.ood
