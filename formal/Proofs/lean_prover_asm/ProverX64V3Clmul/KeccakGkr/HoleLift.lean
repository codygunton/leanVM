module

public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.HoleRt
import ProverAsm.Heavy

/-!
# A run's effect with the hole owned (x86-64)

`Frame` between the runtime `rt` and `holeRt rt d0`, the runtime that also owns the hole's bytes unmapped in `d0`
(`ProverX64V3Clmul.Runtime.HoleRt`): `Frame.holed` goes there from a run that left the hole alone (`HoleKept`), `Frame.unholed` goes back,
with these bytes still unmapped.
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' τ : RtState} {W G : BitVec 64 → Prop} {m m' : MachineData} {d0 : DataMem}

/-- **A run's effect, with the hole owned**, from its `HoleKept`. -/
theorem Frame.holed (h : Frame rt σ σ' W G m m') (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) (hk : HoleKept m m') :
    Frame (holeRt rt d0) (withHole σ d0) (withHole σ' d0) W G m m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hn' : ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := fun q h ↦ hk q h.1 (hn q h)
  have hlg := live_got_hole h3 h6 hn'
  exact ⟨fun p hp ↦ h1 p fun hx ↦ hp (hx.imp_left .inl), ⟨σ', rfl, h2, hn'⟩, hlg.1, fun p hp ↦ h4 p fun hx ↦ hp (hx.imp_left .inl),
    fun p hp ↦ hp.elim (fun hp ↦ (h5 p hp).imp_left .inl) fun hp ↦ .inl (.inr hp), hlg.2, h7⟩

/-- **Back**, and the hole's bytes are still unmapped. -/
theorem Frame.unholed (h : Frame (holeRt rt d0) (withHole σ d0) τ W G m m') (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    ∃ σ', τ = withHole σ' d0 ∧ Frame rt σ σ' W G m m' ∧ ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := by
  obtain ⟨h1, ⟨σ', rfl, h2, hn'⟩, h3, h4, h5, h6, h7⟩ := h
  have hlg := live_got_unhole h3 h6
  refine ⟨σ', rfl, ⟨fun p hp hm ↦ h1 p (fun hx ↦ ?_) hm, h2, hlg.1, fun p hp ↦ h4 p fun hx ↦ hp ?_, fun p hp ↦ ?_, hlg.2, h7⟩, hn'⟩
  · exact hx.elim (fun hx ↦ hx.elim (fun hx ↦ hp (.inl hx)) (not_holeFree hn hm)) fun hx ↦ hp (.inr hx)
  · exact hx.elim (fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inr (.inr (hn p hx)))) .inr
  · exact (h5 p (.inl hp)).elim (fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inl (hn p hx))) .inr

end

end ProverX64V3Clmul.KeccakGkr

#guard_axioms ProverX64V3Clmul.KeccakGkr.Frame.holed
#guard_axioms ProverX64V3Clmul.KeccakGkr.Frame.unholed
