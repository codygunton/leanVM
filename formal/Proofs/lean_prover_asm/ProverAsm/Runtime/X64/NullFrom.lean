module

public import ProverAsm.Runtime.X64.Reach

/-!
# A null answer as a fact of the state at the call's return

`NullFrom s0 l r`: at `r` the function `l` has just returned `0`, for a call that a possible run from `s0` makes. A proof carries it from
the call's return to the stop, where it is the cause that `StageStop` asks for (`NullFrom.answered`, `NullFrom.stop`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Host] {s0 : MachineState}

/-- **At `r` the function `l` has just returned `0`** in RAX, for a call that a possible run from `s0` makes and that returns to `r`'s
program counter. -/
@[expose] def NullFrom (s0 : MachineState) (l : Label) (r : MachineState) : Prop :=
  ∃ c, CallsAt s0 l r.pc c ∧ Reaches c r ∧ rspOf r.data = rspOf c.data + 8#64 ∧ reg r.data .rax = 0

/-- **A null answer is the cause of a stop that the run reaches from it.** -/
theorem NullFrom.answered {l : Label} {r st : MachineState} (h : NullFrom s0 l r) (hr : Reaches r st) :
    AnsweredVia s0 l r.pc (· = 0) (fun _ _ ↦ True) st := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  exact ⟨c, r, hc, h1, rfl, h2, h3, trivial, hr⟩

/-- **A named stop from a null answer**: the site is a call of the stage, and the run is at its exit. -/
theorem NullFrom.stop {l : Label} {r st : MachineState} {G : Stage} {exit : MachineState → Prop} (h : NullFrom s0 l r)
    (hs : LibSite.c l r.pc exit ∈ G.libs) (hr : Reaches r st) (he : exit st) : StageStop G s0 st :=
  .lib hs he (h.answered hr)

end

end ProverAsm.Runtime
