module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.Cuts
import ProverAsm.Heavy

/-!
# The stack from `execute_once`'s entry to `segments::run`'s callees (x86-64)

`onceRoom`: how much more stack than a runtime call `execute_once` needs below its return address, so that the parts of
`segments::run` have theirs: its own frame, `segments::run`'s with `walk::<Mem>`'s (`segRunFrame`), and `segRunRoom` for
the deepest of the parts. `call_budget`: a call of `execute_once` with that room gives each part its bound.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

@[expose] public section

/-- The room that `segments::run`'s parts need above a runtime call's stack, below `segRunFrame`: the greatest of the
sources' (`5144`), `walk::<Mem>`'s callees' (`3344`), and `bounded_dlog`'s in a dispatch (`3168`, which may use
`segments::run`'s own frame). -/
abbrev segRunRoom : Nat := 5144

/-- The room that `execute_once` needs above a runtime call's stack. -/
abbrev onceRoom : Nat := frameSize + segRunFrame + segRunRoom

end

public section

/-- **The stack at `execute_once`'s entry covers `segments::run`'s parts**: `b` is the runtime's budget, `s` the stack
its contracts are at, `So` the stack of the call of `execute_once`. -/
theorem call_budget {b s So : Nat} (hb : b ≤ s) (h : s + onceRoom ≤ So) :
    ∃ S, S + segRunFrame + frameSize = So ∧ s + 5144 ≤ S ∧ s + 3344 ≤ S ∧
      b + 3168 ≤ S + segRunFrame - (walkFrame + 8) := by
  have h1 : segRunFrame = 5136 := rfl
  have h2 : frameSize = 2896 := rfl
  have h3 : walkFrame = 2688 := rfl
  have h4 : onceRoom = 13176 := rfl
  exact ⟨So - (segRunFrame + frameSize), by omega, by omega, by omega, by omega⟩

end

#guard_axioms call_budget

end ProverX64V3Clmul.Execute.ExecOnce
