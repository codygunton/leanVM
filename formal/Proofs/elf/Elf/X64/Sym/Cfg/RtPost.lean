module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The clauses of `RtPost`, by name

A proof takes a clause of `RtPost` with these lemmas, not by its position, so that a clause that the statement adds
changes this file and not the proofs. The module needs no symbolic executor.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}

theorem RtPost.inv (h : RtPost rt S σ σ' G m m') : rt.Inv σ' m'.dmem := h.2.1

theorem RtPost.apart (h : RtPost rt S σ σ' G m m') : LiveApart σ' m'.dmem := h.2.2.1

theorem RtPost.frame (h : RtPost rt S σ σ' G m m') :
    SameOutside m.dmem m'.dmem (fun p => σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) :=
  h.2.2.2.1

theorem RtPost.owns (h : RtPost rt S σ σ' G m m') :
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p := h.2.2.2.2.1

theorem RtPost.got (h : RtPost rt S σ σ' G m m') : GotSlots σ' m'.dmem :=
  h.2.2.2.2.2.1

/-- What a call does to the threads. -/
theorem RtPost.threadsKept (h : RtPost rt S σ σ' G m m') :
    ThreadsKept (fun p => scratch m S p ∨ G p) σ σ' m.dmem m'.dmem := h.2.2.2.2.2.2

/-- The threads' blocks and records that a call keeps. -/
theorem RtPost.threads (h : RtPost rt S σ σ' G m m') : SameThreads σ σ' := h.threadsKept.1

/-- The runtime after the call. -/
theorem RtPost.rtAt (h : RtPost rt S σ σ' G m m') : RtAt rt σ' m'.dmem := ⟨h.inv, h.apart, h.got⟩

/-- **`RtPost` of a call that may dispatch**: its last part is `SameThreads` in place of `ThreadsKept`. A worker that starts
takes its start block, so `σ'.start` may differ from `σ.start` after a dispatch. -/
def RtPostD (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  Saved m m' ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem ∧ SameThreads σ σ'

theorem RtPost.toD (h : RtPost rt S σ σ' G m m') : RtPostD rt S σ σ' G m m' :=
  ⟨h.1, h.inv, h.apart, h.frame, h.owns, h.got, h.threads⟩

theorem RtPostD.inv (h : RtPostD rt S σ σ' G m m') : rt.Inv σ' m'.dmem := h.2.1

theorem RtPostD.apart (h : RtPostD rt S σ σ' G m m') : LiveApart σ' m'.dmem := h.2.2.1

theorem RtPostD.frame (h : RtPostD rt S σ σ' G m m') :
    SameOutside m.dmem m'.dmem (fun p => σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) := h.2.2.2.1

theorem RtPostD.owns (h : RtPostD rt S σ σ' G m m') :
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p := h.2.2.2.2.1

theorem RtPostD.got (h : RtPostD rt S σ σ' G m m') : GotSlots σ' m'.dmem := h.2.2.2.2.2.1

theorem RtPostD.threads (h : RtPostD rt S σ σ' G m m') : SameThreads σ σ' := h.2.2.2.2.2.2

theorem RtPostD.rtAt (h : RtPostD rt S σ σ' G m m') : RtAt rt σ' m'.dmem := ⟨h.inv, h.apart, h.got⟩

end

end ProverAsm.Runtime
