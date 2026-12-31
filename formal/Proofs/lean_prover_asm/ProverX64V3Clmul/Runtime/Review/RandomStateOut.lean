module

public import ProverX64V3Clmul.Shim.StartK.RandomStateFalse
import ProverAsm.Heavy

/-!
# Review control: `RandomStateSpec` refuted with the return side condition closed

`not_randomStateSpec` (`Shim/StartK/RandomStateFalse.lean`) has two side conditions on the run. This file closes one.

- `eventually_stuck`: a state at an address with no directive does not move (`Executable.step` is `.done` there), so a run
  from it surely comes only to what holds of it.
- **`not_randomStateSpec_out`**: `not_randomStateSpec` with its second side condition (`hr`: the return point never leads
  to `unwrap_failed`) replaced by a fact on the state that the counterexample chooses: its return address has no directive
  and is not `unwrap_failed`'s.

**Open, and why.** The first side condition (`hu`) stays: from `unwrap_failed`'s entry no run comes to the return
address. `unwrap_failed` is checked code (`proverFunctions`), but its only callee, `core::panicking::panic_fmt`, and all
that follows (`rust_begin_unwind`, `__rust_end_short_backtrace`, `std::panicking::panic_handler`'s closure,
`panic_with_hook`, the C library's `_Unwind_RaiseException`, `abort`, `write`) are in neither `proverFunctions` nor
`proverFunctionsMore`, and the further sections `X` of `mkX64HostExt` are not checked against the file's bytes. So on a
checked-file host the code after `unwrap_failed` is arbitrary, and a host whose `panic_fmt` jumps back to the caller's
return address is not excluded by any premise of `BuildOnLoaded`. A review control; nothing depends on it.
-/

namespace ProverX64V3Clmul.Runtime.Review.RandomStateOut

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Shim.StartK
open ProverAsm.Runtime.Hrk (BadCall unwrapFailedLabel)

public section

variable [Host]

/-- A step from an address with no directive leaves the state as it is. -/
theorem stuck_step {s : MachineState} (hd : Host.exe.directivesAtAddress s.pc = []) {Q : MachineState → Prop}
    (hq : step1 Host.exe s Q) : Q s := by
  have e : Executable.step Host.exe s .done = .done s := by
    unfold Executable.step
    rw [hd]
    rfl
  unfold step1 at hq
  rw [e] at hq
  exact hq

/-- **A run from an address with no directive surely comes only to what holds there.** -/
theorem eventually_stuck {P : MachineState → Prop} {s : MachineState}
    (hd : Host.exe.directivesAtAddress s.pc = []) (h : Eventually (step1 Host.exe) P s) : P s := by
  revert hd
  induction h with
  | done _ hp => exact fun _ ↦ hp
  | step s mid hs _ ih => exact fun hd ↦ ih s (stuck_step hd hs) hd

/-- **`RandomStateSpec` is false on each host with the code**, given a state of its precondition with the keys not drawn,
the path's constant with other bytes (`BadCall`), a return address with no directive that is not `unwrap_failed`'s, and
the one open side condition `hu`: from `unwrap_failed` no run comes to that return address. -/
theorem not_randomStateSpec_out {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ : RtState}
    {m : MachineData} {k St kl kn kd kc : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.RandomRandomState.code k)
    (hpl : Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kl) (hpn : Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd) (hpo : Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSt : St + 16 ≤ S) (h848 : 848 ≤ S)
    (hdf : m.df = false) (hrt : RtPre rt S σ m) (hk : KeysPre SM tb σ m S) (hnd : ¬KeysDrawn tb m.dmem)
    (hb : BadCall m.dmem)
    (hu : ∀ st : MachineState, st.pc = Kraken.label! unwrapFailedLabel →
      ¬ Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m) st)
    (hout : Host.exe.directivesAtAddress (retOf m) = []) (hne : retOf m ≠ Kraken.label! unwrapFailedLabel) :
    ¬ RandomStateSpec rt S SM tb :=
  not_randomStateSpec hp hpl hpn hpd hpo htls hplt hSt h848 hdf hrt hk hnd hb hu fun st hst he ↦
    hne (by rw [← hst]; exact eventually_stuck (by rw [hst]; exact hout) he)

end

#guard_axioms eventually_stuck
#guard_axioms not_randomStateSpec_out

end ProverX64V3Clmul.Runtime.Review.RandomStateOut
