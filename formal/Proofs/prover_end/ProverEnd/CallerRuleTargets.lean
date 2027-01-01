import ProverEnd.CallerRule
import ProverEnd.P0910OnLoadedTarget
import ProverX64V3Clmul.Shim.P08.PublicationTarget
import ProverX64V3Clmul.Shim.P0910.BuildTarget
import ProverAsm.Heavy

/-!
# The premise on the caller in the texts of P.08, P.09 and P.10 is met (x86-64)

Each text holds on a host with a state at the entry that it speaks of, where the caller follows the calling convention (`CallRule`).
-/

namespace ProverEnd

open NativeRustcX64 ProverAsm.Runtime

/-- **P.09 and P.10**: both texts of P.09, which are also those of P.10, and the rule at a state at `leanvm_prover_prove`'s entry. -/
theorem p09_callRule : ∃ (_ : Host) (b : ProverX64V3Clmul.Shim.Ctx), Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k ∧ CallRule b.m0 ∧
    Deployment.P09.Target.p09 ∧ Deployment.P09.Target.p09OnLoaded := by
  obtain ⟨_, b, _, _, _, _, h1, -, h2, -⟩ := entry_callRule
  exact ⟨_, b, h1, h2, Deployment.P09.Target.p09_holds, Deployment.P09.Target.p09OnLoaded_holds⟩

/-- **P.08**: the text, and the rule at a state at `cpu::prove`'s entry. -/
theorem p08_callRule : ∃ (_ : Host) (kp : Nat) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProve.code kp ∧ CallRule m ∧
    Frozen.P08.P08Fixed ∧ Deployment.P08.Target.p08ExecutionPublication := by
  obtain ⟨_, kp, _, _, _, _, _, _, _, _, m, h1, -, h2⟩ := program_callRule
  exact ⟨_, kp, m, h1, h2, Frozen.P08.p08_fixed, Deployment.P08.Target.p08ExecutionPublication_holds⟩

end ProverEnd

#guard_axioms ProverEnd.p09_callRule
#guard_axioms ProverEnd.p08_callRule
