module

public import ProverAsm.Transcript.X64Tier.ObserveSite.Handoffs

/-!
# C3.07, the two handoffs of the WHIR prover to the transcript

`C307HandoffProvenance` restates the proposition of `ObserveSite.whir_handoffs`, and `handoffProvenance` proves it by that theorem.
-/

namespace Deployment.C3

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Contract.Whir.AddScalarSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Contract.GrindSite
open ProverAsm.Transcript.X64Tier.ObserveSite.Whir
open ProverAsm.Runtime.X64.ReserveStop

@[expose] public section

-- This replaces the frozen text of `C307HandoffProvenance` (targets/C3Live.lean) pending Cody's decision.
/-- **C3.07, the WHIR prover's two handoffs stop only on the path of a reserve call of their own.** -/
def C307HandoffProvenance [Host] : Prop :=
  ∀ k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp (sc : Scratches)
    sponge bytes openings heap ps (m : MachineData),
    Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr → Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf →
    Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks → Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code ka →
    Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg → Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code ko →
    Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd → Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn →
    Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc →
    RuntimeContracts rt Sr Sw tb cell off → Sr + 80 ≤ Sg → Sg ≤ Sw → grindClaimStack ≤ Sg →
    ProverAsm.Transcript.X64Tier.Grind.StaticsGot → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel) →
    Sr + 136 ≤ S → Sr + 80 ≤ Sa →
    sc.tbs 0 = tb → sc.off = off → S ≤ grindStack Sg + 8 →
    (∀ x, observeStack + 16 ≤ S → SitePre rt S σ sponge bytes openings heap x ps m →
      GrindReady rt Sg tb cell σ T p wp sc sponge bytes openings heap ps whirSite.frame m →
      Eventually (step1 Host.exe)
        (HandoffN kr kf (AtWhirReserve kr ks ka kg true)
          (fun s => s.pc = Host.addrOf (k + 3210) ∧
            GrindBack rt S Sg tb cell σ T p wp sc sponge bytes openings heap x ps m s.data) 2)
        ⟨m, Host.addrOf (k + 3193)⟩) ∧
    (∀ xs, addScalarStack Sa + 8 ≤ S →
      PolyPre rt S Sg tb cell σ T p wp sc sponge bytes openings heap xs ps m →
      Eventually (step1 Host.exe)
        (HandoffN kr kf (AtWhirReserve kr ks ka kg false)
          (fun s => s.pc = Host.addrOf (k + 7698) ∧
            PolyPost rt S Sg tb cell σ T p wp sc sponge bytes openings heap xs ps m s.data) (xs.length + 1))
        ⟨m, Host.addrOf (k + 7687)⟩)

theorem handoffProvenance [Host] : C307HandoffProvenance :=
  ProverAsm.Transcript.X64Tier.ObserveSite.whir_handoffs

end

#guard_axioms handoffProvenance

end Deployment.C3
