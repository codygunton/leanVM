module

public import ProverEnd.EndPremises
public import ProverEnd.P0910OnLoadedStatement
public import ProverX64V3Clmul.Shim.P0910.BuildStatement
import ProverEnd.P0910OnLoaded
import ProverX64V3Clmul.Shim.P0910.Build
import ProverAsm.Heavy

/-!
# A caller that follows the calling convention exists (x86-64)

The end theorems from the entry of `leanvm_prover_prove` or of `cpu::prove` have the premise `CallRule`. Here is a state at each of the two entries that meets it, with the pinned code placed there and the state's other facts:

- **`entry_callRule`**: at `leanvm_prover_prove`'s entry, in a legal first call;
- **`program_callRule`**: at `cpu::prove`'s entry, in a call with the program in memory.

So the premise does not make these theorems empty. The host and its C library are a model.
-/

namespace ProverEnd

open NativeRustcX64 ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Runtime ProverAsm.Wave0.Build
open ProverAsm.Model.End.Repr (shimShape)
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverX64V3Clmul.Execute.ExecOnce

public section

/-- **A legal call at `leanvm_prover_prove`'s entry meets the calling rule**, on a host where the texts of P.09 and P.10 hold. -/
theorem entry_callRule : ∃ (_ : Host) (b : ProverX64V3Clmul.Shim.Ctx) (R M : BitVec 64 → Prop) (tb : BitVec 64) (off : Nat),
    Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k ∧ LegalCall b wInput R tb (tb + addrOf workerIdDtpoffLabel) off M none ∧ CallRule b.m0 ∧ BuildEach ∧ BuildOnLoaded := by
  obtain ⟨_, b, R, M, tb, off, _, _, _, _, _, _, _, _, _, h, -⟩ := entry_premises
  exact ⟨_, b, R, M, tb, off, h.prove, h.legal, ⟨h.legal.hyp.align, h.legal.hyp.df⟩, buildEach, buildOnLoaded⟩

/-- **A call at `cpu::prove`'s entry meets the calling rule.** -/
theorem program_callRule : ∃ (_ : Host) (kp : Nat) (rt : Runtime) (T : Nat) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock) (tb : BitVec 64) (off : Nat)
    (H : BitVec 64 → Prop) (m : MachineData),
    Placed ProverX64V3Clmul.Prove.CpuProve.code kp ∧ ProgramCall shimShape rt T σ wInput program bl tb off H m ∧ CallRule m := by
  obtain ⟨_, rt, T, _, _, _, _, kp, _, _, _, σ, program, bl, tb, off, H, m, _, _, _, h, -⟩ := program_premises
  exact ⟨_, kp, rt, T, σ, program, bl, tb, off, H, m, h.cpuProve, h.call, h.call.pre.2.1⟩

end

#guard_axioms entry_callRule
#guard_axioms program_callRule

end ProverEnd
