module

public import ProverAsm.Runtime.X64.Hrk.EntropyCall
import ProverAsm.Heavy

/-!
# `ioStopSource`, corrected: the entropy case, with room for the stderr case (C12.18)

The text of `ioStopSource` takes a trace from the entry of `hashmap_random_keys` or `__eprint` to `panic_fmt` or
`unwrap_failed`, with the returns of external calls inside it: a trace that a checked trace cannot hold
(`ProverX64V3Clmul.Runtime.StopSource.not_observedGotReturn`). The corrected statement is on the contract.

`IoStopSource s0 V e Stderr st` is a stop `st` that is one of two cases: the entropy leaf's (`EntropyStopIn`: an
invocation of `hashmap_random_keys` to which a run from `s0` can come, and the stop that a run of it reaches through a
failed call that comes BEFORE it, from a place of the pinned code, with its return and a run from the return to the
stop, `Seen.before`), or the stderr case `Stderr` (`__eprint`'s failed `write` to fd 2, an error number that is not
`EINTR` or `EBADF`), which another contract fills in.

`ioStopSourceBy`: the leaf returns, or it is at an `IoStopSource` (the entropy case) or at a state to which no run from `s0`
comes. It is `entropy_leaf` with `Stderr` unconstrained.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs)

@[expose] public section

/-- **A stop that is the failure of an entropy call that came before it, or the stderr case `Stderr`.** -/
def IoStopSource [Host] (s0 : MachineState) (V : Seen) (e : BitVec 64) (Stderr : MachineState → Prop)
    (st : MachineState) : Prop :=
  EntropyStopIn s0 V e st ∨ Stderr st

end

public section

variable [Host] {s0 : MachineState} {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64}
  {k kn kd ko ki kc : Nat}

/-- **`ioStopSource`, entropy case**: from an entry of `hashmap_random_keys`, with the image's bytes of the path's
constant, the function returns, or it is at an `IoStopSource` through a failed call that a run from `s0` made before the
stop, or no run from `s0` comes to the stop. -/
theorem ioStopSourceBy {Stderr : MachineState → Prop} (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) (σ : RtState) :
    SpecOr (fun st ↦ IoStopSource s0 V e Stderr st ∨ ¬ Runs Host.exe s0 st)
      (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem) (LeafPost rt S σ) := fun m hm ↦
  (entropy_leaf hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦ h.imp id (·.imp_left .inl)

end

#guard_axioms ioStopSourceBy

end ProverAsm.Runtime.Hrk
