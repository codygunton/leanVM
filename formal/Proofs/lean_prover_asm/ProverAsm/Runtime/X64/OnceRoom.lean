module

public import Bridge.ProverAsm.Statement.Runtime.Machine
import ProverAsm.Heavy

/-!
# `Once::call`'s moves with a lower bound on the call's stack

`OnceBeginIn` and `OnceDoneIn` do not say that the call's stack is enough for the C library. The pinned code calls
`syscall` on that stack, when a caller waits. `BeginFrom b` and `DoneFrom b` are the two moves with at least `b` bytes:

- `BeginFrom.begin`, `DoneFrom.done`: they give the machine's moves, for every `b`;
- with `b = rt.budget` they are the moves with `rt.Takes S σ` for `rt.pre σ`, the condition of the other calls.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

variable [Kraken.Labels] {rt : Runtime} {b : Nat} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

@[expose] public section

/-- `OnceBeginIn` with at least `b` bytes of stack. -/
def BeginFrom (b : Nat) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : OnceRun → MachineState → Prop) : Prop :=
  let m := st.data
  ∃ (S : Nat) (σ : RtState) (f : Int64), st.pc = Kraken.label! onceCallLabel ∧
    ((b ≤ S ∧ rt.pre σ) ∧ OncePre rt S σ f m) ∧ WordAt m.dmem (reg m .rdi) 4 3 ∧
    (∀ q, InRange (reg m .rdx + 32#64) 8 q ∨ scratchRet m (S + onceFrame) q → Rd q) ∧
    (∀ q, scratch m (S + onceFrame) q → Wr q) ∧
    ∀ m1, OnceCallback rt S σ m m1 → OnceRunning m1.dmem (reg m .rdi) → post ⟨S, m, m1⟩ ⟨m1, f⟩

/-- `OnceDoneIn` with at least `b` bytes of stack. -/
def DoneFrom (b : Nat) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  let m := st.data
  ∃ (S : Nat) (σ : RtState) (f : Int64), st.pc = Kraken.label! onceCallLabel ∧
    ((b ≤ S ∧ rt.pre σ) ∧ OncePre rt S σ f m) ∧ WordAt m.dmem (reg m .rdi) 4 0 ∧
    (∀ q, InRange (reg m .rdx + 32#64) 8 q ∨ scratchRet m (S + onceFrame) q → Rd q) ∧
    (∀ q, scratch m (S + onceFrame) q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∀ g, calleeSaved g = true → m'.regs.get64 g = m.regs.get64 g) ∧ m'.df = false ∧
      Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (scratch m (S + onceFrame)) ∧ HoleKept m m') m st' → post st'

end

public section

theorem BeginFrom.begin {post : OnceRun → MachineState → Prop} (h : BeginFrom b rt Rd Wr st post) :
    OnceBeginIn rt Rd Wr st post := by
  obtain ⟨S, σ, f, h1, ⟨⟨_, h2⟩, h3⟩, h4⟩ := h
  exact ⟨S, σ, f, h1, ⟨h2, h3⟩, h4⟩

theorem DoneFrom.done {post : MachineState → Prop} (h : DoneFrom b rt Rd Wr st post) :
    OnceDoneIn rt Rd Wr st post := by
  obtain ⟨S, σ, f, h1, ⟨⟨_, h2⟩, h3⟩, h4⟩ := h
  exact ⟨S, σ, f, h1, ⟨h2, h3⟩, h4⟩

end

#guard_axioms BeginFrom.begin
#guard_axioms DoneFrom.done

end ProverAsm.Runtime
