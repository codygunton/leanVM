module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# What a function that may set the pool up leaves of the runtime

Some functions of the prover dispatch jobs, and the first dispatch sets the thread pool up. `RtPost`, the postcondition
of a call into the runtime, does not hold of them: it says that the threads are the same. Their contracts say two things
in its place: `CallPost`, the rest of `RtPost`, and `ThreadsStep`, on the threads.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **What a call that dispatches leaves of the runtime**: `RtPost` without its last part, which says that the threads
are the same. A dispatch may set the pool up, and that creates threads. `ThreadsStep` speaks of the threads instead. -/
def CallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) :
    Prop :=
  Saved m m' ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem

/-- A call into the runtime leaves that. -/
theorem RtPost.call [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState}
    {G : BitVec 64 → Prop} {m m' : MachineData} (h : RtPost rt S σ σ' G m m') : CallPost rt S σ σ' G m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **The runtime's threads across a call that dispatches**, from `m` (the runtime at `σ`) to `m'` (at `σ'`): the
dispatcher keeps its block of thread-local storage; if `POOL` was set up at `m`, all threads are the same and it stays
set up. -/
def ThreadsStep [Kraken.Labels] (σ σ' : RtState) (m m' : MachineData) : Prop :=
  σ'.tls 0 = σ.tls 0 ∧ (¬ PoolUninit m.dmem → SameThreads σ σ' ∧ ¬ PoolUninit m'.dmem)

section
variable [Kraken.Labels] {σ σ1 σ' : RtState} {m m1 m' : MachineData}

theorem ThreadsStep.refl : ThreadsStep σ σ m m := ⟨rfl, fun h ↦ ⟨⟨rfl, rfl⟩, h⟩⟩

/-- Two calls, one after the other. -/
theorem ThreadsStep.trans (h : ThreadsStep σ σ1 m m1) (h' : ThreadsStep σ1 σ' m1 m') : ThreadsStep σ σ' m m' :=
  ⟨h'.1.trans h.1, fun hu ↦
    have ⟨⟨a1, a2⟩, a3⟩ := h.2 hu
    have ⟨⟨b1, b2⟩, b3⟩ := h'.2 a3
    ⟨⟨b1.trans a1, b2.trans a2⟩, b3⟩⟩

end

end

end ProverAsm.Runtime
