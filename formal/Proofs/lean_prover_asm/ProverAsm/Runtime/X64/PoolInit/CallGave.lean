module

public import ProverAsm.Runtime.X64.PoolInit.CallRefused
import ProverAsm.Heavy

/-!
# A library call that returned a given kind of code, seen from a later state (x86-64)

`CallGave E C l e st` is `CallRefused` with the code named: the call of `l` that returns to `e` gives a code in EAX that meets `C`, and from its return a possible run comes to `st`. `AssertCause k E j st` says it for the three
assertions of the setup's closure at `k`: `646` after `pthread_attr_init`, `657` after the first `pthread_attr_setstacksize`, whose code is not `EINVAL` (`22`), `694` after `pthread_attr_destroy`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs Returned)

@[expose] public section

variable [Host]

/-- **From `c`, a call of `l` that returns to `e`, a possible run comes to its return `r` with a code in EAX that meets `C`, and from there one comes to `st`.** -/
def GaveFrom (C : BitVec 32 → Prop) (l : Label) (e : Int64) (c st : MachineState) : Prop :=
  c.pc = Kraken.label! l ∧ retOf c.data = e ∧ ∃ r, Returned (fun _ m ↦ C ((reg m .rax).setWidth 32)) c.data r ∧ Runs Host.exe c r ∧ Runs Host.exe r st

/-- **A possible run to `st` makes such a call**, at a state that is no end in `E`. -/
def CallGave (E : MachineState → Prop) (C : BitVec 32 → Prop) (l : Label) (e : Int64) (st : MachineState) : Prop := ∃ c, ¬ E c ∧ GaveFrom C l e c st

/-- **The call behind the assertion at directive `j`** of the closure at `k`. -/
def AssertCause (k : Nat) (E : MachineState → Prop) (j : Nat) (st : MachineState) : Prop :=
  (j = 646 ∧ CallGave E (· ≠ 0#32) "pthread_attr_init" (Host.addrOf (k + 443)) st) ∨
    (j = 657 ∧ CallGave E (fun v ↦ v ≠ 0#32 ∧ v ≠ 22#32) "pthread_attr_setstacksize" (Host.addrOf (k + 469)) st) ∨
    (j = 694 ∧ CallGave E (· ≠ 0#32) "pthread_attr_destroy" (Host.addrOf (k + 496)) st)

/-- **The library refused at directive `j`, the call known**: the run reaches `E`. -/
def RefusalSiteBy (k : Nat) (E : MachineState → Prop) (j : Nat) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + j) → (8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8) → AssertCause k E j st →
    Eventually (step1 Host.exe) E st

end

end ProverAsm.Runtime.X64.PoolInit
