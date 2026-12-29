module

public import ProverX64V3Clmul.Execute.ExecOnce.Budget
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The stack of a dispatch in `segments::run` (x86-64)

`segments::run`'s deepest dispatch goes through `RowSet::append`: the call of `append` (8 bytes), its 6 pushes and `subq $168` (216), its call of `drain` (8):
232 bytes below `segments::run`'s own frame. Then `drain` (`drainFrame`), and `Sd` for a claim.

`stack_room`: the publication's stack bounds (`serial`, `setup`, `drain`, `worker`: `PublicationStack`) give a stack `S'` for `segments::run`'s callees that has
that room, and all others that the chain asks: the largest one, `S - 9728`. `worker_short`: `worker` itself is 160 bytes less than a claim takes
(`heap_base::<Segment>` and `GPow::find`, 80 each).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Runtime

public section

/-- **The stack that `segments::run`'s callees get, from the publication's bounds.** `S`: `cpu::prove`'s; `Sr`: a runtime call's; `Sd`: a claim's; `Si`: a
setup's;
`b`: the runtime's budget. In the result: the frames of `cpu::prove`, `execute_with`, `execute_once` and `segments::run`; a dispatch from `append`; a runtime
call and
the serial interpreter's 3344 bytes; `execute_once`'s other callees; a setup; its own dispatch; the closure of `Plan::new` and `drain` in a claim. -/
theorem stack_room {S Sr Sd Si b : Nat} (hb : b ≤ Sr) (serial : Sr + 1024 + 672 + 13176 ≤ S) (setup : Si + 1024 + 672 + 13176 ≤ S)
    (drain : Sd + drainFrame + 1024 + 672 + 13176 ≤ S) (worker : Sr + 2096 + 2800 + 3168 ≤ Sd) :
    ∃ S', S' + segRunFrame + frameSize + 1024 + 672 = S ∧ Sd + drainFrame + 232 ≤ S' + WalkMem.walkFrame ∧ Sr + 3344 ≤ S' ∧
      b + 1584 ≤ S' + segRunFrame ∧ Si + 8 ≤ S' + segRunFrame ∧ Sd + drainFrame ≤ S' + segRunFrame ∧ b + 656 ≤ Sd ∧ b + 48 ≤ Sd := by
  have h1 : segRunFrame = 5136 := rfl
  have h2 : frameSize = 2896 := rfl
  have h3 : WalkMem.walkFrame = 2688 := rfl
  have h4 : drainFrame = 128 := rfl
  exact ⟨S - 9728, by omega⟩

/-- **The bound `worker` is 160 bytes short**: at its least `Sd`, a claim with a runtime call of `Sr` bytes at its deepest point needs 160 more. -/
theorem worker_short (Sr : Nat) : ∃ Sd, Sr + 2096 + 2800 + 3168 ≤ Sd ∧ Sd + 160 = Sr + 3168 + 80 + 80 + 2800 + SegRun.workerFrame :=
  ⟨Sr + 8064, by unfold SegRun.workerFrame; omega⟩

end

#guard_axioms stack_room
#guard_axioms worker_short

end ProverX64V3Clmul.Execute.ExecOnce
