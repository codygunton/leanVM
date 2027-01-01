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
`grind_alloc_of_runtime`: from the same, `grind`'s contract with a failed allocation as its only stop, for a proof shorter than `2^61` bytes.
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

/-- **`GrindSpec` with its stop**: for a proof shorter than `2^61` bytes it is a failed allocation (`AllocStopIf`). -/
def GrindAllocSpec (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T p wp (sc : ProverAsm.Statement.Commit.X64.Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
    SpecOrAllocIf (proof.length < 2 ^ 61) (Kraken.label! grindSym)
      (GrindPre rt S tb cell σ T p wp sc sponge proof openings h)
      (GrindPost rt S tb cell σ T p wp sc sponge proof openings h)

theorem GrindAllocSpec.spec {S : Nat} (h : GrindAllocSpec rt S tb cell off) : GrindSpec rt S tb cell off :=
  fun σ T p wp sc sponge proof openings h' h1 h2 => (h σ T p wp sc sponge proof openings h' h1 h2).orStop

/-- **`GrindAllocSpec`, and the proof's block is no scratch's line** (`ProofOffLines`). A caller that holds the proof's block through later dispatches needs that: a dispatch may give back a line. -/
def GrindAllocOffSpec (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T p wp (sc : ProverAsm.Statement.Commit.X64.Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
    SpecOrAllocIf (proof.length < 2 ^ 61) (Kraken.label! grindSym)
      (GrindPre rt S tb cell σ T p wp sc sponge proof openings h)
      (fun m m' => GrindPost rt S tb cell σ T p wp sc sponge proof openings h m m' ∧ Grind.ProofOffLines T sc (reg m .rdi) m'.dmem)

theorem GrindAllocOffSpec.spec {S : Nat} (h : GrindAllocOffSpec rt S tb cell off) : GrindAllocSpec rt S tb cell off :=
  fun σ T p wp sc sponge proof openings h' h1 h2 m hm =>
    (h σ T p wp sc sponge proof openings h' h1 h2 m hm).mono fun _ h => h.imp_left fun h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`grind` meets its contract on the placed code, with its stop** (`GrindAllocOffSpec`), from the premises of `grind_spec_of_runtime`. The window's
dispatch has no stop (`dispatch_spec_ns`), so the only one is that of the proof's growth. -/
theorem grind_alloc_off_of_runtime {kg kd kn kc kr kf : Nat}
    (hpg : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt Sr Sw tb cell off) (hS0 : Sr + 80 ≤ Sg) (hSw : Sg ≤ Sw)
    (hcl : grindClaimStack ≤ Sg) (hA : Grind.StaticsGot) (hB : ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)) :
    GrindAllocOffSpec rt Sg tb cell off := by
  have hc := hC.contracts (by omega : Sr ≤ Sg) hSw
  have hd : DrainSpecMachine rt Sg cell off := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hD, -⟩ := hc
    exact hD
  obtain ⟨-, hD, hFN, -, hT, hplt, -, -, -⟩ :=
    grindCallees_of_runtime hpd hpn hpc hpr hpf hC hS0 hSw hcl
  obtain ⟨⟨-, -, -, -, -, -, hM, -, hRe, -⟩, -⟩ := hC
  intro σ T p wp sc sponge proof openings h htb hoff m0 hpre
  subst hoff
  have hl : Kraken.label! grindSym = Host.addrOf kg := hpg.label (j := 0) rfl
  rw [hl]
  have he := Grind.Entry.of_pre htb hpre
  exact Grind.entry_win he hpg hD hT hplt
    (Grind.loop_spec he hpg hFN (fun _ _ _ hA' kN => Grind.disp_step_ns he (Grind.dispatch_spec_ns hpg hpc hpn hd hcl hc.1.1 hA hB) htb hA' kN)
      (fun _ _ _ hJ kW => Grind.join_doneW he hpg hD hFN
        (Grind.HCallG.of_stop (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hpr hpf hM hRe hS0 _) id) hJ kW) 0)

/-- The same without `ProofOffLines`. -/
theorem grind_alloc_of_runtime {kg kd kn kc kr kf : Nat}
    (hpg : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt Sr Sw tb cell off) (hS0 : Sr + 80 ≤ Sg) (hSw : Sg ≤ Sw)
    (hcl : grindClaimStack ≤ Sg) (hA : Grind.StaticsGot) (hB : ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)) :
    GrindAllocSpec rt Sg tb cell off :=
  (grind_alloc_off_of_runtime hpg hpd hpn hpc hpr hpf hC hS0 hSw hcl hA hB).spec

end

#guard_axioms grind_stop_of_runtime
#guard_axioms grind_alloc_off_of_runtime
#guard_axioms grind_alloc_of_runtime

end ProverAsm.Transcript.X64Tier.Callees
