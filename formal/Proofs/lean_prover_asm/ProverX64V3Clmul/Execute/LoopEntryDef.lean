module

public import ProverX64V3Clmul.Execute.Ends.BasicDef
public import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord

/-!
# Part of `LoopEntry` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.LoopEntry`:
`disjoint_append_iff`.
-/

namespace ProverX64V3Clmul.Execute.LoopEntry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **Two lists' regions pairwise apart** are, as one list, when each list's are and each region of
one is apart from each of the other's. -/
theorem disjoint_append_iff {l l' : List Region} :
    Disjoint (l ++ l') ↔ Disjoint l ∧ Disjoint l' ∧ ∀ r ∈ l, ∀ r' ∈ l', Apart r.1 r.2 r'.1 r'.2 := by
  unfold ProverAsm.Statement.TranscriptTier.Disjoint
  simp only [List.mem_append, List.pairwise_append]
  constructor
  · rintro ⟨hn, hl, hl', hx⟩
    exact ⟨⟨fun r hr ↦ hn r (.inl hr), hl⟩, ⟨fun r hr ↦ hn r (.inr hr), hl'⟩, hx⟩
  · rintro ⟨⟨hn, hl⟩, ⟨hn', hl'⟩, hx⟩
    exact ⟨fun r hr ↦ hr.elim (hn r) (hn' r), hl, hl', hx⟩

end

end ProverX64V3Clmul.Execute.LoopEntry
