import ProverAsm.Transcript.X64Tier.ObserveSite.HandoffsStatement
import ProverAsm.Heavy

/-!
# C3.07: the corrected text against the landed one

`Deployment.C3.Target.C307HandoffProvenanceCorrected` is C3.07's corrected text, word for word the statement `Deployment.C3.C307HandoffProvenance`
(`ObserveSite/HandoffsStatement.lean`) under its file's opens, so `Deployment.C3.handoffProvenance` proves it. The text that was fixed first is
`Deployment.C3.Target.C307HandoffProvenance` (`ObserveSite/HandoffsTarget.lean`, from `drafts/targets/C3Live.lean:138`); the name of this one
differs from it for that reason.
-/

namespace Deployment.C3.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Contract.Whir.AddScalarSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Contract.GrindSite
open ProverAsm.Transcript.X64Tier.ObserveSite.Whir
open ProverAsm.Runtime.X64.ReserveStop

/-- **C3.07: the WHIR prover's two handoffs stop only on the path of a reserve call of their own.** The text was corrected on 31 December 2026.

**The reason.** The text that was fixed first can not be proved as it stands (`ObserveSite/HandoffsTarget.lean`, `handoffProvenance_frozen`
derives it from the landed end with two named hypotheses). It lacks the stacks of the two reserve calls, `Sr + 136 ≤ S` (`send`'s) and
`Sr + 80 ≤ Sa` (`add_scalar`'s), which its arithmetic premises do not imply (`hRoom`). And it asks the run to stop at the reserve entry it names,
with RAX `0` at the return on the refusal arm (`reserveStopFrom`), where a run whose allocator returns a block goes on to the next reserve call;
that it stops there is not given by the pinned code (`hDecided`).

**Where it is weaker than the first text.** It has the two stacks as premises, with `RuntimeContracts`, the ten placed functions, the grind's
stacks, `StaticsGot` and `IN_TASK` off `ThreadRo`. At a reserve entry its end (`HandoffN` with `AtWhirReserve`) is the arms of `reserve_stop`,
the block arm going on to the next reserve call, not a stop at the reserve entry with the refusal's null.

**Where it is stronger.** It asks less of the callees: the first text's premises `C307ReserveProvenance`, `ObserveSpec`, `SendSpec`,
`AddScalarSpec` and `GrindSpec` are not premises; the landed end derives the callees from `RuntimeContracts` and the placed code. Each run ends at
3210 or 7698 with the site's post (`GrindBack`, `PolyPost`), or at one of at most 2 or `xs.length + 1` reserve calls. -/
def C307HandoffProvenanceCorrected [Host] : Prop :=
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

theorem C307HandoffProvenanceCorrected_eq [Host] :
    Deployment.C3.Target.C307HandoffProvenanceCorrected = Deployment.C3.C307HandoffProvenance := rfl

theorem C307HandoffProvenanceCorrected_holds [Host] : Deployment.C3.Target.C307HandoffProvenanceCorrected :=
  Deployment.C3.handoffProvenance

#guard_axioms C307HandoffProvenanceCorrected_eq
#guard_axioms C307HandoffProvenanceCorrected_holds

end Deployment.C3.Target
