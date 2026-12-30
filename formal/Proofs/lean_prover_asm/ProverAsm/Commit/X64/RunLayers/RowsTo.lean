module

public import ProverAsm.Commit.X64.RunLayers.Rows

/-!
# `run_layers`' fused closures: several rows of a group stored at once

A leaf of a group's last lanes stores the first halves of several rows whole: `Shape.RowsP.stepTo` steps the block's
invariant over them.
-/

namespace ProverAsm.Commit.X64.RunLayers

open ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- **Rows `J … J' - 1` stored**: their words of lanes `c … c + m - 1` of group `j` the schedule's,
the others as they were. -/
theorem Shape.RowsP.stepTo {s : Shape} {d0 d d' : DataMem}
    {j c m J J' : Nat} (h : s.RowsP d0 d j c m J) (hJ : J ≤ J')
    (hnew : ∀ i, J ≤ i → i < J' → ∀ l, c ≤ l → l < c + m → l < s.n →
      s.blkAt d' (i * s.q + j) l = (s.out d0 j l).getD i 0)
    (hrest : ∀ r < s.q, ∀ l < s.n, ∀ i < s.k, ¬(r = j ∧ J ≤ i ∧ i < J' ∧ c ≤ l ∧ l < c + m) →
      s.blkAt d' (i * s.q + r) l = s.blkAt d (i * s.q + r) l) :
    s.RowsP d0 d' j c m J' := by
  intro r hr l hl i hi
  by_cases hin : r = j ∧ J ≤ i ∧ i < J' ∧ c ≤ l ∧ l < c + m
  · obtain ⟨rfl, h0, h1, h2, h3⟩ := hin
    exact ⟨fun _ => hnew i h0 h1 l h2 h3 hl, fun hd => absurd (.inr ⟨rfl, h2, h3, h1⟩) hd⟩
  · have hd : (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J')) ↔
        (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J)) := by
      constructor
      · rintro (h1 | ⟨h1, h2, h3, h4⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2, h3, Nat.lt_of_not_le fun hJi => hin ⟨h1, hJi, h4, h2, h3⟩⟩
      · rintro (h1 | ⟨h1, h2, h3, h4⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2, h3, by omega⟩
    rw [hrest r hr l hl i hi hin, hd]
    exact h r hr l hl i hi

end

end ProverAsm.Commit.X64.RunLayers
