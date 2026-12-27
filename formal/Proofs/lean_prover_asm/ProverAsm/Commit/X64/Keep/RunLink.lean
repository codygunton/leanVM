module

public import ProverAsm.Commit.X64.Keep.RunRep
import ProverAsm.Heavy

/-!
# The model's opener is the machine's open call

`RunRep` records in the model's state which claim has the call of `Once::call` open. The machine records it too:
`Running.once`, the argument `Option OnceRun` of `CodeSteps.At`. This module links the two.

- `OnLink`: a claim's record and its flag say the same, and the open call is on the builder's word. Each boundary of a
  sink call has it.
- `RunRep.held_of_running`: a claim that finds the word RUNNING, its own call not open, is told by `CodeSteps.seg` that
  the word is held. So it can wait (`OnceInit.once_wait`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **Claim `c`'s open call `on` on the machine is its flag in the model**, and the call is on the builder's word. -/
structure OnLink (m0 : MachineData) (s : DataMem × (Claim → RLoc)) (c : Claim) (on : Option OnceRun) : Prop where
  flag : Opens s c ↔ on ≠ none
  word : ∀ o, on = some o → reg o.m .rdi = lockWord m0

section
variable {m0 : MachineData} {s : DataMem × (Claim → RLoc)} {c c' : Claim} {on on' : Option OnceRun} {o : OnceRun}

theorem OnLink.idle (h : ¬Opens s c) : OnLink m0 s c none :=
  ⟨⟨fun h' ↦ absurd h' h, fun h' ↦ absurd rfl h'⟩, fun _ h ↦ by cases h⟩

theorem OnLink.opener (h : Opens s c) (hw : reg o.m .rdi = lockWord m0) : OnLink m0 s c (some o) :=
  ⟨⟨fun _ h ↦ (by cases h), fun _ ↦ h⟩, fun _ h ↦ by cases h; exact hw⟩

theorem OnLink.opens (h : OnLink m0 s c (some o)) : Opens s c :=
  h.flag.mpr fun h ↦ by cases h

end

section
variable [Host] {rt : Runtime} {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {lanes : Nat} {pin : JPins}
  {cx : Ctx} {a : BitVec 64} {w : Nat} {M M' : DataMem} {γ γ' : Ghost} {s : DataMem × (Claim → RLoc)} {c c' : Claim}

/-- **A RUNNING word that is not the claim's own is held by another claim**. The premise `hh` is what `CodeSteps.seg`
says of each other claim that has taken a step: it has returned, and its call is not open, or it is at a boundary, and
the word of its open call is held. -/
theorem RunRep.held_of_running (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s)
    (hr : OnceRunning M (lockWord m0)) (hc : ¬Opens s c) {held : BitVec 64 → Prop}
    (hh : ∀ c', s.2 c' ≠ runL0 c' → c' = c ∨ ¬Opens s c' ∨
      ∃ on', OnLink m0 s c' on' ∧ ∀ o, on' = some o → held (reg o.m .rdi)) : held (lockWord m0) := by
  obtain ⟨c', hc'⟩ := h.opener hr
  have hs : s.2 c' ≠ runL0 c' := fun e ↦ by
    unfold Opens at hc'
    rw [e] at hc'
    cases hc'
  rcases hh c' hs with rfl | h' | ⟨on', hl, ho⟩
  · exact absurd hc' hc
  · exact absurd hc' h'
  · cases on' with
    | none => exact absurd rfl (hl.flag.mp hc')
    | some o =>
      have hw := ho o rfl
      rwa [hl.word o rfl] at hw

end

end

#guard_axioms RunRep.held_of_running

end ProverAsm.Commit.X64.Keep
