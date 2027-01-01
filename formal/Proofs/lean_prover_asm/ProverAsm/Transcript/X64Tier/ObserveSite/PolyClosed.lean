module

public import ProverAsm.Transcript.X64Tier.ObserveSite.PolyCallees
public import ProverAsm.Transcript.X64Tier.CalleesStop

/-!
# The polynomial site (7687 to 7698), with no callee premise

`poly_stop_of_runtime`: `poly_stop` with `hA` from `add_scalar_stop_spec` and `hG` from
`grind_stop_of_runtime`, `W` false: from `PolyPre` the run reaches `PolyPost` at 7698, or the entry of a
reserve call of `add_scalar` (return `ka + 60`) or `grind` (`kg + 499`) with the arms of `reserve_stop`,
the block arm going on through the calls still to come (`HandoffN`). Its premises are
the placed callees, `RuntimeContracts`, the
stack bounds, `StaticsGot`, `IN_TASK`, and `Sr + 80 ≤ Sa` for `add_scalar`'s reserve call.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.GrindSite ProverAsm.Contract.Whir.GrindPoly ProverAsm.Contract.AddScalarSite
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Runtime.X64.ReserveStop
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile NativeRustcX64.Hasher
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sg Sa Sr Sw : Nat} {tb cell : BitVec 64} {off : Nat} {σ : RtState}
  {T : Nat} {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {xs : List E} {ps : BitVec 64} {m : MachineData}

theorem poly_stop_of_runtime {ks ka kg kd kn kc kr kf : Nat} (hp : Placed code k)
    (hpa : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code ka)
    (hpg : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt Sr Sw tb cell off) (hS0 : Sr + 80 ≤ Sg) (hSw : Sg ≤ Sw)
    (hcl : grindClaimStack ≤ Sg) (hA : Grind.StaticsGot)
    (hB : ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)) (hSa80 : Sr + 80 ≤ Sa)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSa : addScalarStack Sa + 8 ≤ S)
    (hSS : S ≤ grindStack Sg + 8)
    (h1 : PolyPre rt S Sg tb cell σ T p wp sc sponge proof openings h xs ps m) :
    Eventually (step1 Host.exe) (HandoffN kr kf (AtWhirReserve kr ks ka kg false)
      (fun s => (s.pc = Host.addrOf (k + 7698) ∧
        PolyPost rt S Sg tb cell σ T p wp sc sponge proof openings h xs ps m s.data) ∨ False)
      (xs.length + 1)) ⟨m, Host.addrOf (k + 7687)⟩ := by
  obtain ⟨⟨-, -, -, -, -, -, hM, -, hRe, -⟩, -⟩ := id hC
  exact poly_stop (W := fun _ => False) hp
    (fun σ sponge proof openings h x => calleeStop_add hpa hpr hpf rt Sa
      (Duplex.duplex_spec hpd) hM hRe hSa80 σ sponge proof openings h x)
    (calleeStop_grind (kr := kr) (kf := kf) (fun _ => False) hpg
      fun σ T p wp sc sponge proof openings h m0 htb' hoff' hpre' =>
        Callees.grind_stop_of_runtime hpg hpd hpn hpc hpr hpf hC hS0 hSw hcl hA hB htb' hoff' hpre')
    htb hoff hSa hSS h1

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
