module

public import ProverAsm.Transcript.X64Tier.AddScalar
public import ProverAsm.Runtime.X64.ReserveStop.Caller

/-!
# `add_scalar`, with each stop on the path of its reserve call

`add_scalar_stop_spec`: the placed `add_scalar` returns as `AddScalarPost` says, or the run is at the
entry of `do_reserve_and_handle` called from the proof's room test (`ReserveStopAt`): the reserve placed
at `kr` (its `finish_grow` at `kf`), return address `k + 60`, RDX `24`, RDI at the proof's `Vec`, the
reserve's precondition, and from there the arms of `reserve_stop` (`ReserveCases`): the length overflow
and the capacity of `2^63` or more stop at `handle_error` with alignment `0`; with a smaller capacity the
allocator is called, and at its return null stops with alignment `1`, a block goes on to
`add_scalar`'s return. Its premises are those of `add_scalar_spec`, with the allocator's contracts
(`MallocSpec`, `ReallocSpec`) and the placements of the reserve and `finish_grow` in place of
`ReserveSpec`.
-/

namespace ProverAsm.Transcript.X64Tier.AddScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.ReserveStop
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateAddScalar (code)

@[expose] public section

variable [Host]

/-- The run is at the entry of the reserve that `add_scalar` (placed at `k`) calls when the proof has no
room, with `c`'s proof `Vec`, and the arms of the reserve go on from there, the block arm to
`add_scalar`'s return. -/
def ReserveStopAt (c : Call) (k kr kf : Nat) (s : MachineState) : Prop :=
  s.pc = Host.addrOf kr ∧ retOf s.data = Host.addrOf (k + 60) ∧ reg s.data .rdx = 24#64 ∧
    reg s.data .rdi = c.ps + BitVec.ofNat 64 proofOff ∧
    ReservePreFor 1 1 false c.rt c.S c.σ c.h.proof s.data ∧
    ReserveCases kr kf c.h.proof (Ret c) s

/-- **`add_scalar` with the stops of its reserve call told apart**, from the entry. -/
theorem add_scalar_stop {k kr kf Sr : Nat} (hp : Placed code k)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {c : Call} (he : Entry c)
    (hD : DuplexSpec) (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hS : Sr + 80 ≤ c.S) :
    Eventually (step1 Host.exe) (fun st => Ret c st ∨ ReserveStopAt c k kr kf st)
      ⟨c.m0, Host.addrOf k⟩ := by
  refine entry_spec hp he hD (W := ReserveStopAt c k kr kf) ?_
  intro m hret hrdx hrdi _ _ hpre K
  have hpc : (⟨m, Kraken.label! reserveSym⟩ : MachineState).pc = Host.addrOf kr :=
    hr.label (j := 0) rfl
  exact .done _ (.inr ⟨hpc, hret, hrdx, hrdi, hpre,
    reserve_cases hr hpf hmal hre hS hpc hpre fun r hr' => K r hr'⟩)

/-- **`add_scalar_spec`'s contract with the stops told apart**: from a state meeting `AddScalarPre`, the
run returns as `AddScalarPost` says, or is at the entry of its reserve call (`ReserveStopAt`). -/
theorem add_scalar_stop_spec {k kr kf Sr : Nat} (hp : Placed code k)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (rt : Runtime) (S : Nat)
    (hD : DuplexSpec) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S)
    (σ : RtState) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap)
    (x : E) (m0 : MachineData) (hpre : AddScalarPre rt S σ sponge proof openings h x m0) :
    Eventually (step1 Host.exe) (fun st =>
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        AddScalarPost rt S σ sponge proof openings h x m0 st.data) ∨
      ReserveStopAt ⟨⟨rt, S, σ, sponge, proof, openings, h, m0⟩, x⟩ k kr kf st)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨⟨hdf, hal, ⟨hstack, hinv, hla, hscr, hgot, hoff⟩, hps, hdisj, hno, hgps⟩, hrc, hg, hx⟩ := hpre
  exact add_scalar_stop hp hr hpf (c := ⟨⟨rt, S, σ, sponge, proof, openings, h, m0⟩, x⟩)
    ⟨hdf, hal, hstack, hinv, hla, hscr, hgot, hoff, hgps, hps, hdisj, hno, hrc, hg, hx⟩ hD hmal hre hS

end

end ProverAsm.Transcript.X64Tier.AddScalar
