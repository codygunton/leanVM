module

public import ProverAsm.Transcript.X64Tier.ObserveSite.PolyStop
public import ProverAsm.Transcript.X64Tier.AddScalar.Stop
public import ProverAsm.Transcript.X64Tier.Grind.Caller

/-!
# The callees of the polynomial site, as `CalleeStop`

`calleeStop_add`: `add_scalar_stop_spec` as the contract `poly_stop` takes (`CalleeStop`, return address
`ka + 60`, no other stop).

`calleeStop_grind`: `grind` from its entry, per path (the run returns as `GrindSpec` says, or is at the entry of
its reserve call, `Grind.ReserveStopAtG`, as `grind_stop_ns` and `grind_stop_of_runtime` give it, for every
call) as the contract `poly_stop` takes, return address `kg + 499`, `W` any predicate (no other stop).
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec ProverAsm.Contract.GrindSite ProverAsm.Contract.AddScalarSite
open ProverAsm.Runtime.X64.ReserveStop
open ProverAsm.Statement.Commit.X64 (Scratches)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

section
variable [Host]

/-- **`add_scalar`'s contract with its stops told apart**, as `poly_stop` takes it. -/
theorem calleeStop_add {ka kr kf Sr : Nat} (hp : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code ka)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (rt : Runtime) (Sa : Nat)
    (hD : DuplexSpec) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ Sa)
    (σ : RtState) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (x : E) :
    CalleeStop (AddScalarPre rt Sa σ sponge proof openings h x)
      (AddScalarPost rt Sa σ sponge proof openings h x) kr kf (ka + 60) (fun _ => False)
      (Kraken.Labels.label! addScalarSym) := by
  intro m hP
  rw [show Kraken.Labels.label! addScalarSym = Host.addrOf ka from hp.label (j := 0) rfl]
  refine (ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_stop_spec hp hr hpf rt Sa hD hmal hre hS
    σ sponge proof openings h x m hP).mono fun s hs => hs.elim Or.inl fun hs => Or.inr (Or.inl ?_)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  exact ⟨h1, h2, h3, _, h5.2.2.1, h6⟩

/-- **`grind`'s contract with its stops told apart**, as `poly_stop` takes it, from `grind` per path for
every call: `hS`, the shape of `grind_stop_ns` and `grind_stop_of_runtime`. -/
theorem calleeStop_grind {kg kr kf : Nat} {rt : Runtime} {Sg : Nat} {tb cell : BitVec 64} {off : Nat}
    (W : MachineState → Prop)
    (hp : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hS : ∀ σ T p wp (sc : Scratches) sponge proof openings h m0, sc.tbs 0 = tb → sc.off = off →
      GrindPre rt Sg tb cell σ T p wp sc sponge proof openings h m0 →
      Eventually (step1 Host.exe) (fun s =>
        Grind.Ret ⟨⟨rt, Sg, σ, sponge, proof, openings, h, m0⟩, tb, cell, T, p, wp, sc⟩ s ∨
        Grind.ReserveStopAtG ⟨⟨rt, Sg, σ, sponge, proof, openings, h, m0⟩, tb, cell, T, p, wp, sc⟩ kg kr kf s)
        ⟨m0, Host.addrOf kg⟩) :
    ∀ σ T p wp (sc : Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
      CalleeStop (GrindPre rt Sg tb cell σ T p wp sc sponge proof openings h)
        (GrindPost rt Sg tb cell σ T p wp sc sponge proof openings h) kr kf (kg + 499) W
        (Kraken.Labels.label! grindSym) := by
  intro σ T p wp sc sponge proof openings h htb hoff m hP
  rw [show Kraken.Labels.label! grindSym = Host.addrOf kg from hp.label (j := 0) rfl]
  refine (hS σ T p wp sc sponge proof openings h m htb hoff hP).mono fun s hs =>
    hs.elim (fun hs => Or.inl ⟨hs.1, hs.2.1, hs.2.2.1⟩) fun hs => Or.inr (Or.inl ?_)
  obtain ⟨σ1, h1, h2, h3, h4, h5, h6⟩ := hs
  exact ⟨h1, h2, h3, _, h5.2.2.1, h6.bind fun _ hs => .done _ ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
