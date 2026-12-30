module

public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# A library call that returned an error, seen from a later state (x86-64)

`CallRefused E l e st`: the run to `st` made a call of the C library's function `l`, from the call that returns to `e`, and the call returned a code other than `0` in EAX. A stop that has it is tied to
the refusal, not only to an address.

`E` is the walk's set of ends: at the call the run was at none of them. With `E` "or a state that the run from `s0` does not come to" this says that the run from `s0` made the call.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs Returned)

@[expose] public section

variable [Host]

/-- **From `c`, a call of `l` that returns to `e`, the run came to its return `r` with a nonzero code in EAX, and from there to `st`.** -/
def RefusedFrom (l : Label) (e : Int64) (c st : MachineState) : Prop :=
  c.pc = Kraken.label! l ∧ retOf c.data = e ∧ ∃ r, Returned (fun _ m ↦ (reg m .rax).setWidth 32 ≠ 0#32) c.data r ∧ Runs Host.exe c r ∧ Runs Host.exe r st

/-- **The run to `st` made such a call**, at a state that is no end in `E`. -/
def CallRefused (E : MachineState → Prop) (l : Label) (e : Int64) (st : MachineState) : Prop := ∃ c, ¬ E c ∧ RefusedFrom l e c st

end

public section

variable [Host] {E : MachineState → Prop} {l : Label} {e : Int64} {st st' : MachineState}

theorem CallRefused.later (h : CallRefused E l e st) (hr : Runs Host.exe st st') : CallRefused E l e st' := by
  obtain ⟨c, h0, h1, h2, r, h3, h4, h5⟩ := h
  exact ⟨c, h0, h1, h2, r, h3, h4, h5.trans hr⟩

end

end ProverAsm.Runtime.X64.PoolInit
