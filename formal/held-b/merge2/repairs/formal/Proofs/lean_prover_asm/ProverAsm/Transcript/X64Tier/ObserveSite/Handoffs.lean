module

public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirStop
public import ProverAsm.Transcript.X64Tier.ObserveSite.PolyClosed
public import ProverAsm.Transcript.X64Tier.Callees
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateObserve
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The two handoffs of the WHIR prover to the transcript, with their stops

`whir_handoffs`: in the placed `recursive_prover_with_prepared_basis`, the scalar and the proof of work at 3193 to 3210 (`site_stop_of_runtime`), and the final polynomial with its proof of work at 7687 to 7698 (`poly_stop_of_runtime`). Each reaches its good state, or enters `do_reserve_and_handle` from one of its own calls, with a live header at RDI and the cases of `reserve_stop`. A block goes on to the same question for the reserve calls still to come (`HandoffN`): two at 3193, `send` then `grind`; one for each scalar and `grind` at 7687. There is no other stop.

The callees' contracts come from `RuntimeContracts` and the placed code (`observe`'s from the placed `observe` and `duplex`: `observe_spec_placed`). The two stack bounds are for the reserve calls: `Sr + 136 ≤ S` for `send`'s (the allocator's `Sr`, the reserve's 80, `send`'s 48 and its return address), `Sr + 80 ≤ Sa` for `add_scalar`'s.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Contract.Whir.AddScalarSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Contract.GrindSite
open ProverAsm.Transcript.X64Tier.ObserveSite.Whir
open ProverAsm.Runtime.X64.ReserveStop

public section

/-- **The WHIR prover's two handoffs stop only on the path of a reserve call of their own.** -/
theorem whir_handoffs [Host] :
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
        ⟨m, Host.addrOf (k + 7687)⟩) := by
  intro k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp sc sponge bytes openings heap ps m
    hp hpr hpf hps hpa hpg hpo hpd hpn hpc hC hS0 hSw hcl hA hB hSr hSa80 htb hoff hSS
  have hO := Callees.observe_spec_placed hpo hpd
  refine ⟨fun x hSo h1 hg => ?_, fun xs hSa h1 => ?_⟩
  · exact (site_stop_of_runtime hp hO hps hpg hpd hpn hpc hpr hpf hC hS0 hSw hcl hA hB hSr htb hoff hSo hSS
      h1 hg).mono fun _ hs => HandoffN.map (fun _ h => h) _ _ hs
  · exact (poly_stop_of_runtime hp hpa hpg hpd hpn hpc hpr hpf hC hS0 hSw hcl hA hB hSa80 htb hoff hSa hSS
      h1).mono fun _ hs => HandoffN.map (fun _ h => h.elim id False.elim) _ _ hs

#guard_axioms whir_handoffs

end

end ProverAsm.Transcript.X64Tier.ObserveSite
