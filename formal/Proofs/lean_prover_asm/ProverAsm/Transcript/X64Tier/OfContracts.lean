module

public import ProverAsm.Keccak.X64.FirstNonce
public import ProverAsm.Runtime.X64.OfContracts
public import ProverAsm.Transcript.X64Tier.AddRoot
public import ProverAsm.Transcript.X64Tier.AddScalar
public import ProverAsm.Transcript.X64Tier.Duplex
public import ProverAsm.Transcript.X64Tier.Grind.Spec
public import ProverAsm.Transcript.X64Tier.GrindClaim
public import ProverAsm.Transcript.X64Tier.IntoProof
import ProverAsm.Heavy

/-!
# The transcript's functions from the runtime's contracts

`add_scalar`, `add_root` and `into_proof` meet their contracts, and `grind`'s callees theirs
(`GrindCallees`), from the runtime's contracts and the placed code alone: `do_reserve_and_handle`
by `reserveFs_of_contracts`, `duplex`, `first_nonce` and `grind`'s closure by their proofs.
-/

namespace ProverAsm.Transcript.X64Tier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.OfContracts
open ProverAsm.Statement.TranscriptTier

public section

variable [Host] {k kd kr kf : Nat} {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`add_scalar`** from the runtime's contracts. -/
theorem addScalar_of_contracts (hp : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 80 ≤ S) : AddScalarSpec rt S :=
  AddScalar.add_scalar_spec hp rt S (Duplex.duplex_spec hpd) (reserveFs_of_contracts hpr hpf hc hS)

/-- **`add_root`** from the runtime's contracts. -/
theorem addRoot_of_contracts (hp : Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 80 ≤ S) : AddRootSpec rt S :=
  AddRoot.add_root_spec hp rt S (Duplex.duplex_spec hpd) (reserveFs_of_contracts hpr hpf hc hS)

/-- **`into_proof`** from the runtime's contracts. -/
theorem intoProof_of_contracts (hp : Placed ProverX64V3Clmul.Transcript.ProverStateIntoProof.code k)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 80 ≤ S) : IntoProofSpec rt S := by
  have hR := reserveFs_of_contracts hpr hpf hc hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩ := hc
  exact IntoProof.intoProof_spec hp rt S hR (hfree.up (by omega))

/-- **`grind`'s callees** from the runtime's contracts at a budget `S` between `S0 + 80` and the
workers' stack `Sw`, which `drain`'s contract needs. -/
theorem grindCallees_of_contracts {kn kc Sw : Nat}
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (h : RuntimeContracts rt S0 Sw tb cell off) (hS : S0 + 80 ≤ S) (hSw : S ≤ Sw)
    (hg : grindClaimStack ≤ S) : GrindCallees rt S tb cell off := by
  obtain ⟨hc, hdr, -⟩ := h
  have hR := reserveFs_of_contracts hpr hpf hc hS
  have h0 : S0 ≤ S := by omega
  have hFN := ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct hpn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwake, htls, hplt, -⟩ := hc
  exact ⟨hg, Duplex.duplex_spec hpd, hFN, GrindClaim.grind_claim_spec hpc hFN, htls.up h0, hplt,
    hwake.up h0, hdr S h0 hSw, hR⟩

end

#guard_axioms addScalar_of_contracts
#guard_axioms addRoot_of_contracts
#guard_axioms intoProof_of_contracts
#guard_axioms grindCallees_of_contracts

end ProverAsm.Transcript.X64Tier
