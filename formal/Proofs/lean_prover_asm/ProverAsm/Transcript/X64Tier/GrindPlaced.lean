module

public import ProverAsm.Transcript.X64Tier.Callees
public import ProverAsm.Transcript.X64Tier.Grind.DispatchProof
import ProverAsm.Heavy

/-!
# `ProverState::grind` with its window dispatch

`grind_spec`: `grind` meets its contract on the placed code, given its callees' contracts, the window's dispatch by
`dispatch_spec`. `grind_spec_of_runtime`: the callees' contracts from the runtime's.
-/

namespace ProverAsm.Transcript.X64Tier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

variable [Host] {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`grind` meets its contract** on the placed code, given its callees' contracts. -/
theorem grind_spec {k : Nat} (hp : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k)
    (hC : GrindCallees rt S tb cell off) : GrindSpec rt S tb cell off :=
  Grind.grind_of_dispatch hp rt S tb cell off hC
    (Grind.dispatch_spec hp hC.2.2.2.2.2.2.2.1 hC.2.2.2.1 hC.1 hC.2.2.2.2.2.2.1)

/-- **`grind` meets its contract** on the placed code, under the runtime's contracts. -/
theorem grind_spec_of_runtime {kg kd kn kc kr kf : Nat}
    (hpg : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + 80 ≤ S) (hSw : S ≤ Sw)
    (hcl : grindClaimStack ≤ S) : GrindSpec rt S tb cell off :=
  grind_spec hpg (Callees.grindCallees_of_runtime hpd hpn hpc hpr hpf hC hS0 hSw hcl)

end

#guard_axioms grind_spec
#guard_axioms grind_spec_of_runtime

end ProverAsm.Transcript.X64Tier
