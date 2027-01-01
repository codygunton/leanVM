module

public import ProverAsm.Transcript.X64Tier.Callees
public import ProverAsm.Transcript.X64Tier.Grind.CallerNS

/-!
# `grind` with its stops told apart, from the runtime's contracts

`grind_stop_of_runtime`: the inputs of `grind_stop_ns` (`DuplexSpec`, `FirstNonceSpec`,
`TlsGetAddrSpec`, `PltJmp`, `DrainSpecMachine` for the dispatch with no stop, the allocator's
contracts, the pool's budget) come from exactly the premises that `grind_spec_of_runtime` takes:
the placed callees, `RuntimeContracts rt Sr Sw tb cell off`, `Sr + 80 ≤ Sg ≤ Sw`,
`grindClaimStack ≤ Sg`, `StaticsGot`, and `IN_TASK` none of the words only the threads' code reads.
The budget `rt.budget ≤ Sg` is `RuntimeContracts.contracts`' (`S0 ≤ S ≤ Sw`). Nothing else.
-/

namespace ProverAsm.Transcript.X64Tier.Callees

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Host] {rt : Runtime} {Sr Sw Sg : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`grind` from its entry, per path, from the runtime's contracts**: it returns as `GrindSpec` says, or
is at the entry of its reserve call (return address `kg + 499`) with the arms of `reserve_stop`. No
other stop. -/
theorem grind_stop_of_runtime {kg kd kn kc kr kf : Nat}
    (hpg : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt Sr Sw tb cell off) (hS0 : Sr + 80 ≤ Sg) (hSw : Sg ≤ Sw)
    (hcl : grindClaimStack ≤ Sg) (hA : Grind.StaticsGot) (hB : ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel))
    {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc} {sponge} {proof} {openings} {h} {m0}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hpre : GrindPre rt Sg tb cell σ T p wp sc sponge proof openings h m0) :
    Eventually (step1 Host.exe) (fun s =>
      Grind.Ret ⟨⟨rt, Sg, σ, sponge, proof, openings, h, m0⟩, tb, cell, T, p, wp, sc⟩ s ∨
      Grind.ReserveStopAtG ⟨⟨rt, Sg, σ, sponge, proof, openings, h, m0⟩, tb, cell, T, p, wp, sc⟩ kg kr kf s)
      ⟨m0, Host.addrOf kg⟩ := by
  have hc := hC.contracts (by omega : Sr ≤ Sg) hSw
  have hd : DrainSpecMachine rt Sg cell off := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hD, -⟩ := hc
    exact hD
  obtain ⟨-, hD, hFN, -, hT, hplt, -, -, -⟩ :=
    grindCallees_of_runtime hpd hpn hpc hpr hpf hC hS0 hSw hcl
  obtain ⟨⟨-, -, -, -, -, -, hM, -, hRe, -⟩, -⟩ := hC
  subst hoff
  exact Grind.grind_stop_ns (Grind.Entry.of_pre htb hpre) hpg hD hFN hT hplt
    (Grind.dispatch_spec_ns hpg hpc hpn hd hcl hc.1.1 hA hB) htb hpr hpf hM hRe hS0

end

#guard_axioms grind_stop_of_runtime

end ProverAsm.Transcript.X64Tier.Callees
