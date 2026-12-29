module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.RegionsPart
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Bridge`:
`rtPost_mono`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints

public section

section
variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- `RtPostRel` with more given to the runtime, and more that it may release. -/
theorem rtPost_mono {G G' R R' : BitVec 64 → Prop} (h : RtPostRel rt n σ σ' G R m m')
    (hG : ∀ p, G p → G' p) (hR : ∀ p, R p → R' p) : RtPostRel rt n σ σ' G' R' m m' := by
  obtain ⟨⟨hs, hk⟩, hinv, hla, hso, ho, hgs⟩ := h
  refine ⟨⟨hs, fun p hp ↦ hk p fun h ↦ hp (h.imp_right (hR p))⟩, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_,
    fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

end

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
