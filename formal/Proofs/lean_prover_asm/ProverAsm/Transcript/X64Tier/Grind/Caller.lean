module

public import ProverAsm.Transcript.X64Tier.Grind.Spec
public import ProverAsm.Runtime.X64.ReserveStop.Caller

/-!
# `grind`, with each stop of its reserve call on the path of that call

`hit_stop`: from the hit (`hit_doneW`, the hit path of `grind`: the duplex, the challenge saved as
the ground, the proof's growth if fewer than 24 bytes are free, the nonce appended without a second
observe), the run returns as `GrindPost`'s found case says (`Ret`), or it is at the entry of
`do_reserve_and_handle` (`ReserveStopAtG`: the reserve placed at `kr`, its `finish_grow` at `kf`,
return address `k + 499`, RDX `24`, RDI at the proof's `Vec`, the reserve's precondition on the runtime
after the hit path's dispatches) with the arms of `reserve_stop` (`ReserveCases`): the length overflow
and the capacity of `2^63` or more stop at `handle_error` with alignment `0`; with a smaller capacity the
allocator is called and at its return null stops with alignment `1`, a block goes on to `grind`'s return.

`grind_stop`: the same from the entry of `grind`: the miss path returns with AL `1` and the state as at
the entry (`miss_exit`, `Ret`); the only stop that is not a reserve's is `AtStop` from the window's
dispatch interface `DispatchSpec`.

The stop is a parameter all through: `hit_done`, `join_done` and `grind_spec` are the case `W = AtStop`
(`HCallG.of_spec`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec ProverAsm.Statement.Keccak
open ProverAsm.Runtime.X64.ReserveStop
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

@[expose] public section

variable [Host]

/-- The run is at the entry of the reserve that `grind` (placed at `k`) calls after the hit, with
`c`'s proof `Vec`, and the arms of the reserve go on from there, the block arm to `grind`'s return. -/
def ReserveStopAtG (c : Call) (k kr kf : Nat) (s : MachineState) : Prop :=
  ∃ σ1, s.pc = Host.addrOf kr ∧ retOf s.data = Host.addrOf (k + 499) ∧ reg s.data .rdx = 24#64 ∧
    reg s.data .rdi = c.ps + BitVec.ofNat 64 proofOff ∧
    ReservePreFor 1 1 false c.rt c.S σ1 c.h.proof s.data ∧
    ReserveCases kr kf c.h.proof (Ret c) s

/-- **The call of the reserve with the arms of `reserve_stop`**, from the allocator's contracts. -/
theorem HCallG.of_reserve_cases {k kr kf Sr : Nat} {c : Call}
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hS : Sr + 80 ≤ c.S) :
    HCallG (ReserveStopAtG c k kr kf) c k := by
  intro σ1 m hret hrdx hrdi _ _ hpre K
  have hpc : (⟨m, Kraken.label! reserveSym⟩ : MachineState).pc = Host.addrOf kr :=
    hr.label (j := 0) rfl
  exact .done _ (.inr ⟨σ1, hpc, hret, hrdx, hrdi, hpre,
    reserve_cases hr hpf hmal hre hS hpc hpre fun r hr' => K r hr'⟩)

variable {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The hit path of `grind`, per path**: from the hit, `grind` returns with the nonce sent, or the
run is at the entry of its reserve call with the arms of `reserve_stop`. -/
theorem hit_stop {kr kf Sr : Nat} (hp : Placed code k) (hD : DuplexSpec)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hS : Sr + 80 ≤ c.S) {x : UInt64}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st (rtRel c.R0)) :
    Eventually (step1 Host.exe) (fun s => Ret c s ∨ ReserveStopAtG c k kr kf s) st :=
  hit_doneW he hp hD (HCallG.of_reserve_cases hr hpf hmal hre hS) hA

/-- **`grind` from its entry, per path**: it returns as `GrindSpec` says (a nonce found, or none and
the state unchanged), or it is at the entry of its reserve call with the arms of `reserve_stop`, or it
is at `AtStop` from the window's dispatch interface (`DispatchSpec`, a hypothesis here). -/
theorem grind_stop {kr kf Sr : Nat} (hp : Placed code k) (hD : DuplexSpec) (hFN : FirstNonceSpec)
    (hT : TlsGetAddrSpec c.rt c.S c.tb) (hplt : PltJmp "__tls_get_addr")
    (hDS : DispatchSpec k c.rt c.S c.cell c.it c.sc.off) (htb : c.sc.tbs 0 = c.tb)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hS : Sr + 80 ≤ c.S) :
    Eventually (step1 Host.exe) (fun s => Ret c s ∨ ReserveStopAtG c k kr kf s ∨ AtStop s)
      ⟨c.m0, Host.addrOf k⟩ :=
  entry_win he hp hD hT hplt
    (loop_spec he hp hFN (fun _ _ _ hA kN => disp_step he hDS htb (fun _ h => .inr (.inr h)) hA kN)
      (fun _ _ _ hJ kW => join_doneW he hp hD hFN
        ((HCallG.of_reserve_cases hr hpf hmal hre hS).mono fun _ h => .inl h) hJ kW) 0)

end

end ProverAsm.Transcript.X64Tier.Grind
