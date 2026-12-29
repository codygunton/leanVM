module

public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirGrind
public import ProverAsm.Transcript.X64Tier.ObserveSite.PolyCallees
public import ProverAsm.Transcript.X64Tier.CalleesStop

/-!
# The first WHIR site (3193 to 3210), from the runtime's contracts

`site_stop_of_runtime`: `site_stop_at` with its two callee contracts derived: `send`'s from `send_stop`
(`calleeStop_send`, the allocator's contracts out of `RuntimeContracts`) and `grind`'s from
`grind_stop_of_runtime` (`calleeStop_grind`, no stop but its reserve's). Premises: `ObserveSpec`, the placements,
`RuntimeContracts rt Sr Sw tb cell off`, the stack bounds, `StaticsGot` and `IN_TASK` none of the words only the
threads' code reads, as in `grind_spec_of_runtime`; `Sr + 136 ≤ S` for `send`'s reserve call.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (frameAt Scratches)
open ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.GrindSite
open ProverAsm.Statement.Transcript LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)
open ProverAsm.Runtime.X64.ReserveStop

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sg Sr Sw : Nat} {tb cell : BitVec 64} {off : Nat} {σ : RtState}
  {T : Nat} {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {ps : BitVec 64} {m : MachineData}

theorem site_stop_of_runtime {ks kg kd kn kc kr kf : Nat} (hp : Placed code k) (hO : ObserveSpec)
    (hps : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks)
    (hpg : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt Sr Sw tb cell off) (hS0 : Sr + 80 ≤ Sg) (hSw : Sg ≤ Sw)
    (hcl : grindClaimStack ≤ Sg) (hA : Grind.StaticsGot) (hB : ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel))
    (hSr : Sr + 136 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSo : observeStack + 16 ≤ S)
    (hSS : S ≤ grindStack Sg + 8) (h1 : SitePre rt S σ sponge proof openings h x ps m)
    (hg : GrindReady rt Sg tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) {ka : Nat} :
    Eventually (step1 Host.exe) (HandoffN kr kf (AtWhirReserve kr ks ka kg true)
      (GrindFin k rt S Sg tb cell σ T p wp sc sponge proof openings h x ps m) 2)
      ⟨m, Host.addrOf (k + 3193)⟩ := by
  obtain ⟨⟨-, -, -, -, -, -, hM, -, hRe, -⟩, -⟩ := id hC
  refine site_stop_at hp hO (fun σ sponge proof openings h bs =>
      calleeStop_send hps hpr hpf rt (S - 8) hM hRe le_rfl (by omega) σ sponge proof openings h bs)
    (fun σ T p wp sc sponge proof openings h htb hoff =>
      calleeStop_grind (fun _ => False) hpg
        (fun σ T p wp sc sponge proof openings h m0 htb hoff hpre =>
          Callees.grind_stop_of_runtime hpg hpd hpn hpc hpr hpf hC hS0 hSw hcl hA hB htb hoff hpre)
        σ T p wp sc sponge proof openings h htb hoff)
    htb hoff hSo hSS h1 hg
