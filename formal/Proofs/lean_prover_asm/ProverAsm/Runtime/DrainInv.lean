module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The job's invariant across a returning claim: the gap (untrusted, a CONDITIONAL negative test)

`drain` runs each claim from memory where the job's invariant `Inv` holds (`ClaimPre`). After a claim returns,
memory is the claim's effect up to `Same` outside `RtFrame` (`ClaimPost`): the scratch stack and the memory the
runtime may change but for the blocks the claim keeps. `DrainSpecRaceFree`'s premises frame `Inv` only against
the claims' footprints (`InvFrame`), the renaming (`InvSame`) and `Free` (`FreeFrame`), never against `RtFrame`.

`inv_gap` shows these premises do not give `Inv` after a returning claim: with the invariant "the byte `X` is
unmapped" (`X` unmapped at the claim's entry `m`), a claim that writes nothing (`eff` the identity, `Same`
equality, no footprint, no `Free`) and the runtime at a state with no live block, every one of those premises
holds, and mapping `X` (a byte of `RtMem`: unmapped; no `NewLive`: no live block) is a memory `ClaimPost`'s
first clause allows, from the witness `m.dmem` itself, that keeps mapped memory mapped, where `Inv` fails.

It is CONDITIONAL: a memory-level statement, not a run of a claim (the machine state's `Saved`, `HoleKept` and
the direction flag are not built), so it shows the premises' gap, not a run that reaches it.
-/

namespace ProverAsm.Runtime.DrainInv

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The runtime with nothing owned and no live block. -/
def σ0 : RtState := ⟨fun _ ↦ False, []⟩

/-- **The gap**: the invariant "`X` is unmapped" meets `InvFrame`, `InvSame` (equality) and `FreeFrame` (no
`Free`) for a claim that writes nothing, holds at `m`, and fails at `m.dmem` with `X` mapped, which agrees with
`m.dmem` outside `RtFrame` and keeps mapped memory mapped. -/
theorem inv_gap (S T : Nat) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (X : BitVec 64)
    (hX : m.dmem.get? X = none) (v : UInt8) :
    let Inv : DataMem → Prop := fun d ↦ (d.get? X).isNone
    let d' := m.dmem.insert X v
    InvFrame Inv (fun _ _ ↦ False) ∧ InvSame Eq Inv ∧
      FreeFrame (fun _ d ↦ d) Inv (fun _ _ ↦ True) (fun _ ↦ False) ∧ Inv m.dmem ∧
      SameOutside m.dmem d' (RtFrame S σ0 σ0 T lines lines m) ∧ Kept m.dmem d' ∧ ¬ Inv d' := by
  intro Inv d'
  have hget : ∀ p, d'.get? p = if X = p then some v else m.dmem.get? p := fun p ↦ by
    simp only [d', Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  refine ⟨fun d d₂ h _ hs ↦ ?_, fun d d₂ e h ↦ e ▸ h, ⟨fun d d₂ h _ hs ↦ ?_, fun _ _ _ _ _ _ ↦ trivial,
    fun _ d d₂ hs p _ ↦ (hs p id).symm⟩, by show (m.dmem.get? X).isNone; rw [hX]; rfl,
    fun p hp ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · show (d₂.get? X).isNone
    rw [hs X fun ⟨_, h'⟩ ↦ h']
    exact h
  · show (d₂.get? X).isNone
    rw [hs X id]
    exact h
  · -- outside `RtFrame`: `X` is in it (unmapped, and no live block is new), so `p ≠ X`
    have hne : X ≠ p := by
      rintro rfl
      exact hp (.inr ⟨.inr (.inl (by rw [hX]; rfl)), fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩)
    rw [hget p, ite_eq_right hne]
  · rw [hget p]
    split
    · rfl
    · exact hp
  · show ¬ (d'.get? X).isNone
    rw [hget X, ite_eq_left rfl]
    simp

end

end ProverAsm.Runtime.DrainInv
