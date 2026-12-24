module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The job's invariant across a returning claim (untrusted)

`drain` runs each claim from memory where the job's invariant `Inv` holds (`ClaimPre`). After a claim returns,
memory is the claim's effect up to `Same` outside `RtFrame` (`ClaimPost`): the scratch stack and the memory the
runtime may change but for the blocks the claim keeps. `DrainSpecRaceFree`'s premises frame `Inv` only against
the claims' footprints (`InvFrame`), the renaming (`InvSame`) and `Free` (`FreeFrame`), never against `RtFrame`.

`inv_gap` is a FRAME-INSUFFICIENCY test, not a full claim counterexample: these premises do not frame `Inv`
against `RtFrame`: with the invariant "the byte `X` is
unmapped" (`X` unmapped at the claim's entry `m`), a claim that writes nothing (`eff` the identity, `Same`
equality, no footprint, no `Free`) and the runtime at a state with no live block, every one of those premises
holds, and mapping `X` (a byte of `RtMem`: unmapped; no `NewLive`: no live block) is a memory `ClaimPost`'s
first clause allows, from the witness `m.dmem` itself, that keeps mapped memory mapped, where `Inv` fails.

It is a memory-level statement, not a run of a claim (the machine state's `Saved`, `HoleKept` and the
direction flag are not built): it shows the frame premises' gap, not a run that reaches it.

What does give `Inv` (or a disjoint claim's readiness) after a returning claim, with no intermediate `Kept`
beyond `ClaimPost`'s own (`Saved`): a property `Q` that reads only bytes `Rd` (it survives a change that keeps
mapped memory mapped and keeps `Rd`), with `Rd` off the claim's own `RtFrame` (of the same `σ`, `σ'`, `lines`,
`lines'` as its `ClaimPost`), its footprint, the renaming's blocks and pointer words (`frame_reads_return`). A byte
off the runtime's state at the claim's entry (`OffRt`), off its scratch stack and mapped is off that frame
(`notRtFrame_of_off`). `Grind.DispatchInv` discharges it for the grind job.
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

/-- **A property that reads only `Rd` survives a returning claim**: `ClaimPost` keeps mapped memory mapped
(`Saved`), and each byte of `Rd`, off the claim's `RtFrame`, its footprint `W c`, the renaming's blocks and pointer
words, reads after the claim as before it (the witness `d` is the effect up to `Same`, which agrees off the
renamed bytes, and the effect keeps what is off `W c`). -/
theorem frame_reads_return {S T : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {c : Claim} {m m' : MachineData}
    {Q : DataMem → Prop} {Rd : BitVec 64 → Prop} (hU : UpToBlocks eff Same B P)
    (hC : SameOutside m.dmem (eff c m.dmem) (W c)) (hP : ClaimPost S eff Same σ σ' T lines lines' c m m')
    (hQ : ∀ d d', Q d → Kept d d' → (∀ p, Rd p → d'.get? p = d.get? p) → Q d')
    (hsep : ∀ p, Rd p → ¬ RtFrame S σ σ' T lines lines' m p ∧ ¬ W c p ∧ (∀ d, ¬ B d p) ∧ ¬ P p)
    (hq : Q m.dmem) : Q m'.dmem := by
  obtain ⟨⟨d, hSd, hout⟩, hsv, -⟩ := hP
  refine hQ _ _ hq hsv.2 fun p hp ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsep p hp
  calc m'.dmem.get? p = d.get? p := hout p h1
    _ = (eff c m.dmem).get? p := hU.agree _ _ hSd p (h3 d) (h3 _) h4
    _ = m.dmem.get? p := hC p h2

/-- **A byte off the runtime's state at a claim's entry, off its scratch stack and mapped, is off its
`RtFrame`.** -/
theorem notRtFrame_of_off [Kraken.Labels] {S T : Nat} {σ σ' : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {m : MachineData} {p : BitVec 64}
    (hoff : OffRt σ T tbs off lines p) (hs : ¬ scratch m S p) (hm : (m.dmem.get? p).isSome) :
    ¬ RtFrame S σ σ' T lines lines' m p := by
  rintro (h | ⟨h | h | ⟨i, hi, hin⟩, -⟩)
  · exact hs h
  · exact hoff.1 h
  · rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · exact hoff.2.2 i hi (.inr hin)

end

end ProverAsm.Runtime.DrainInv
