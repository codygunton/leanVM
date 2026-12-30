module

public import ProverX64V3Clmul.Shim.ExecuteWithCalls
import all ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# `execute_with` from its second call of `execute_once` on (x86-64)

- `AtFirstOnce.slot`: where the first call's result is;
- `AtSecondOnce.rest`: from each return of the second call with its postcondition to `execute_with`'s return.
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

/-- The first call's result is in the frame's slot: its address is that call's `rdi`. -/
theorem AtFirstOnce.slot {st1 : MachineState} (h : AtFirstOnce k m0 st1) : reg st1.data .rdi = base m0 + BitVec.ofNat 64 328 := by
  show st1.data.regs.get64 _ = _
  rw [h.1.regs _ (.ptr 0 328) (by heavy_decide)]
  show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
  rw [base0 (entry_regions m0)]
  rfl

/-- At the second call of `execute_once` the program counter is at its label. -/
theorem AtSecondOnce.pc {σ1 : RtState} {H1 : BitVec 64 → Prop} {st1 : MachineState} (h : AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st1) : st1.pc = Kraken.label! executeOnceLabel := by
  obtain ⟨_, -, h, -⟩ := h
  exact h

/-- **From the second call's return to `execute_with`'s.** The second call has no segments, so its result is never `None`. -/
theorem AtSecondOnce.rest {σ1 : RtState} {H1 : BitVec 64 → Prop} {st1 : MachineState} (h : AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st1) (hp : Placed code k) (hrun : OnceRuns C R x program)
    (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    ∃ ks, R program true (.ok none) ks ∧ ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ1 H1 program false st1.data st2.data →
        Eventually (step1 Host.exe) (Done V C XR rt S σ0 H0 x program m0) st2 := by
  obtain ⟨ks, h1, -, -, h2, h3⟩ := h
  exact ⟨ks, h1, h2, fun st2 a b c ↦ (h3 st2 a b c).elim fun _ hA ↦ after2_step hp hrun hS H hA⟩

end

end

end ProverX64V3Clmul.Shim.ExecuteWith

#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtSecondOnce.rest
