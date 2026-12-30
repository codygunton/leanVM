module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Model
public import ProverAsm.Model.Segments.ListCount
import ProverAsm.Heavy

/-!
# Each growth of a segment's other lists asks for a valid layout (x86-64)

- `growFits_steps`: a list with at most thirty elements for each step, and `64` more, fits when it grows, if an element has at most `2 ^ 10` bytes. The row chunks (24 bytes), the lanes
  (200), the fixups (12), the pending counts (8) and a cell's links (4) are such lists (`segLists`, `segLanes`, the rows' count).
- `Spread.StackOk`: `spread`'s stack and the linked cells are together at most `2 ^ 32 + 1`, as each pass keeps (`StackOk.pop`, `StackOk.store`). So its growth fits
  (`StackOk.growFits`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open LeanVM.Parameters
open ProverX64V3Clmul.Runtime (GrowFits)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Execute (maxSteps linkedCount linkedCount_le_self)
open ProverAsm.Model.Segments ProverAsm.Model.Segments.SegMem

public section

/-- **A list that grows with the steps fits.** -/
theorem growFits_steps {size n : Nat} {h : VecHdr} (hs : size ≤ 2 ^ 10) (hn : n ≤ maxSteps) (hc : h.cap.toNat ≤ 30 * n + 64) : GrowFits size h := by
  have h1 : 30 * maxSteps + 64 ≤ 2 ^ 51 := by decide
  exact .of_lt hs (by omega)

namespace Spread

variable {T : Type} {s : SegMem T} {todo : List Nat}

/-- **`spread`'s stack `todo` in the state `s`**: each link is a `u32`, and the stack with the linked cells has at most `2 ^ 32 + 1` elements. -/
@[expose] def StackOk (s : SegMem T) (todo : List Nat) : Prop :=
  (∀ c, ∀ p ∈ s.seg.links c, p < 2 ^ 32) ∧ todo.length + linkedCount s.view (2 ^ 32) ≤ 2 ^ 32 + 1

/-- At the start the stack has one cell. -/
theorem StackOk.start (hl : ∀ c, ∀ p ∈ s.seg.links c, p < 2 ^ 32) (c : Nat) : StackOk s [c] :=
  ⟨hl, by have := linkedCount_le_self s.view (2 ^ 32); rw [List.length_singleton]; omega⟩

/-- The top is popped, and its links are taken. -/
theorem StackOk.pop {c : Nat} (h : StackOk s (c :: todo)) : StackOk (s.clearLinks c) todo ∧ ∀ p ∈ s.seg.links c, p < 2 ^ 32 := by
  refine ⟨⟨fun c' p hp ↦ ?_, ?_⟩, h.1 c⟩
  · change p ∈ setAt s.seg.links c [] c' at hp
    unfold setAt at hp
    split at hp
    · cases hp
    · exact h.1 c' p hp
  · change _ + linkedCount s.view _ ≤ _
    have := h.2
    rw [List.length_cons] at this
    omega

/-- A linked cell is written, and pushed if it was linked. -/
theorem StackOk.store (h : StackOk s todo) {p : Nat} (hp : p < 2 ^ 32) (v : E) :
    StackOk (s.store p v).2 (if (s.store p v).1 then p :: todo else todo) :=
  ⟨fun c q hq ↦ h.1 c q (by rwa [store_links] at hq),
    (spreadTo_count_lt v (ps := [p]) (todo := todo) (s := s) (u := 2 ^ 32) fun q hq ↦ by rw [List.mem_singleton] at hq; exact hq ▸ hp).2.trans h.2⟩

/-- **The growth of a full stack fits.** -/
theorem StackOk.growFits (h : StackOk s todo) {hd : VecHdr} (hf : hd.cap.toNat = todo.length) : GrowFits 4 hd :=
  .of_lt (by decide) (by have := h.2; omega)

end Spread

end

end ProverX64V3Clmul.Execute.SegWalk

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.growFits_steps
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Spread.StackOk.growFits
