module

public import ProverAsm.Transcript.X64Tier.Grind.Caller
public import ProverAsm.Transcript.X64Tier.Grind.DispatchProof

/-!
# `grind` with no stop but its reserve call's

`grind_stop_ns`: as `grind_stop` (Caller.lean), with the window's dispatch interface without its stop arm
(`DispatchSpecNS`, which `dispatch_spec_ns` proves from the pool's contract, with no stop for the
claims). The run returns as `GrindSpec` says, or is at the entry of its reserve call with the arms of
`reserve_stop`. No other stop.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec ProverAsm.Statement.Keccak
open ProverAsm.Runtime.X64.ReserveStop
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

@[expose] public section

variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **`grind` from its entry, every stop on the path of its reserve call.** -/
theorem grind_stop_ns {kr kf Sr : Nat} (hp : Placed code k) (hD : DuplexSpec) (hFN : FirstNonceSpec)
    (hT : TlsGetAddrSpec c.rt c.S c.tb) (hplt : PltJmp "__tls_get_addr")
    (hDS : DispatchSpecNS k c.rt c.S c.cell c.it c.sc.off) (htb : c.sc.tbs 0 = c.tb)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hS : Sr + 80 ≤ c.S) :
    Eventually (step1 Host.exe) (fun s => Ret c s ∨ ReserveStopAtG c k kr kf s)
      ⟨c.m0, Host.addrOf k⟩ :=
  entry_win he hp hD hT hplt
    (loop_spec he hp hFN (fun _ _ _ hA kN => disp_step_ns he hDS htb hA kN)
      (fun _ _ _ hJ kW => join_doneW he hp hD hFN
        (HCallG.of_reserve_cases hr hpf hmal hre hS) hJ kW) 0)

end

end ProverAsm.Transcript.X64Tier.Grind
