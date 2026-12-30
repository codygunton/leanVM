module

public import ProverAsm.Model.Segments.SegRoom

/-!
# What the model's row and g-power steps add to the segment's lists

`Uses 0 0`: a row turns pending counts into fixups (`row_uses`); a logarithm changes the cache alone (`gLogBelow_uses`); a g-power changes the cache or gives the
segment up (`gNote_uses`, `gPow_uses`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments

public section

variable {T : Type} (s : SegMem T)

/-- **A row** turns the pending counts into as many fixups. -/
theorem row_uses (n : Nat) : Uses 0 0 s (s.row n) :=
  ⟨.of_same rfl fun _ ↦ id, SegMem.step_of rfl rfl rfl rfl rfl rfl rfl, by
    show (s.seg.fixups ++ s.seg.pending.map _).size + (#[] : Array (Nat × Nat)).size ≤ _
    rw [Array.size_append, Array.size_map]
    exact Nat.le_refl s.counted, fun _ ↦ Nat.le_refl _, id⟩

variable [SharedGPowTable T]

/-- **A logarithm** changes the cache alone. -/
theorem gLogBelow_uses (x : K) (b : Nat) : Uses 0 0 s (s.gLogBelow x b).2 := by
  unfold SegMem.gLogBelow
  split
  · exact .refl s
  · split
    · exact .refl s
    · exact ⟨.of_same rfl fun _ ↦ id, SegMem.step_of rfl rfl rfl rfl rfl rfl rfl, Nat.le_refl s.counted, fun _ ↦ Nat.le_refl _, id⟩

variable [ProverAsm.Model.Execute.GPowTable T]

/-- `g_note` changes the cache, or gives the segment up. -/
theorem gNote_uses (k : Nat) : Uses 0 0 s (s.gNote k) := by
  unfold SegMem.gNote
  split
  · exact ⟨.of_same rfl fun _ ↦ id, SegMem.step_of rfl rfl rfl rfl rfl rfl rfl, Nat.le_refl s.counted, fun _ ↦ Nat.le_refl _, id⟩
  · exact .abandon s

/-- A cached g-power, or the segment given up. -/
theorem gPow_uses (k : Nat) : Uses 0 0 s (s.gPow k).2 := by
  unfold SegMem.gPow
  split
  · exact .refl s
  · exact .abandon s

end

end ProverX64V3Clmul.Execute.SegWalk

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.row_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.gLogBelow_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.gNote_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.gPow_uses
