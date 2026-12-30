module

public import ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# `execute_with` from its first call of `execute_once` on (x86-64)

`AtFirstOnce.rest`: from each return of the first call with its postcondition to `execute_with`'s return, or to a stop of the second call.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)

set_option linter.unusedSectionVars false

public section

section
variable {Trace Block : Type}
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}
 {st1 st2 : MachineState}

/-- **From the first call's return to `execute_with`'s**, or to a stop of the second call. -/
theorem AtFirstOnce.rest {Stp : MachineState → Prop} (h : AtFirstOnce k m0 st1) (hp : Placed code k) (hone : ExecuteOnceSharedIn Stp V PR R XR rt Sc x Z σz mz)
    (hrun : OnceRuns C R x program) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h1 : st2.pc = retOf st1.data)
    (h2 : rspOf st2.data = rspOf st1.data + 8#64) (h3 : ExecuteOncePost V R XR rt Sc σ0 H0 program true st1.data st2.data) :
    Eventually (step1 Host.exe) (fun st ↦ Done V C XR rt S σ0 H0 x program m0 st ∨ Stp st) st2 := by
  obtain ⟨g, hA⟩ := h.back hS H h1 h2 h3
  refine (after1_step (C := C) hp hone hrun hS H hA).bind fun st h ↦ ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  · exact (after2_step hp hrun (by omega) H h).mono fun _ h ↦ .inl h

end

end

end ProverX64V3Clmul.Shim.ExecuteWith

#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.rest
