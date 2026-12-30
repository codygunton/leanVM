module

public import ProverX64V3Clmul.Execute.SegWalk.ListsGrow
public import ProverX64V3Clmul.Execute.SegWalk.Room
import ProverAsm.Heavy

/-!
# The room of `Segment::spread` along its loop

`Fine E s todo rest`: the run `E` accepts each allocation failure's entry, or the segment `s` has room for one more event and count, the stack `todo` is within its bound
(`StackOk`), and the links `rest` that the pass still has are cells of the segment. Each piece of the loop keeps it (`start`, `pop`, `store`, `pass`), and the two lists that
`spread` grows then have a valid layout (`events_fit`, `stack_fit`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open LeanVM.Parameters
open ProverX64V3Clmul.Runtime (GrowFits)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime
open ProverAsm.Model.Segments ProverAsm.Model.Segments.SegMem

@[expose] public section

/-- **The room in a pass** with the stack `todo` and the links `rest` left, if the run needs it. -/
def Fine [Kraken.Labels] {T : Type} (E : RunCfg) (s : SegMem T) (todo rest : List Nat) : Prop :=
  AnyStop E ∨ RoomIn s 1 1 ∧ StackOk s todo ∧ ∀ p ∈ rest, p < s.seg.used ∧ p < 2 ^ 32

end

public section

/-- The links of a cell are taken. -/
theorem uses_clearLinks {T : Type} (s : SegMem T) (c : Nat) : Uses 0 0 s (s.clearLinks c) := by
  have h : ∀ c', ProverAsm.Model.Segments.setAt s.seg.links c [] c' = [] ∨ ProverAsm.Model.Segments.setAt s.seg.links c [] c' = s.seg.links c' := fun c' ↦ by
    unfold ProverAsm.Model.Segments.setAt
    split
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨.of_same rfl fun _ ↦ id, .of_keep (keep_clearLinks s c) fun c' p hp ↦ ?_, Nat.le_refl _, fun c' ↦ ?_, id⟩
  · rcases h c' with e | e
    · rw [show (s.clearLinks c).seg.links c' = _ from e] at hp
      cases hp
    · rwa [show (s.clearLinks c).seg.links c' = _ from e] at hp
  · rcases h c' with e | e
    · rw [show (s.clearLinks c).seg.links c' = _ from e]
      exact Nat.zero_le _
    · rw [show (s.clearLinks c).seg.links c' = _ from e]
      exact Nat.le_refl _

namespace Fine

variable [Kraken.Labels] {T : Type} {E : RunCfg} {s : SegMem T} {todo rest : List Nat} {p : Nat}

/-- At the start: one cell on the stack. -/
theorem start (h : Room E s 1 1) (hl : ∀ c, ∀ p ∈ s.seg.links c, p < 2 ^ 32) (c : Nat) : Fine E s [c] [] :=
  h.imp_right fun h ↦ ⟨h, .start hl c, fun _ hp ↦ by cases hp⟩

/-- The top is popped, and its links are the pass's. -/
theorem pop (h : Fine E s (p :: todo) []) : Fine E (s.clearLinks p) todo (s.seg.links p) :=
  h.imp_right fun ⟨h1, h2, _⟩ ↦ ⟨h1.uses (n := 1) (r := 1) (uses_clearLinks s p), h2.pop.1, fun q hq ↦ ⟨h1.fits.links p q hq, h2.1 p q hq⟩⟩

/-- A linked cell is stored to, and pushed if it was linked. -/
theorem store (h : Fine E s todo (p :: rest)) (v : LeanVM.Parameters.E) :
    Fine E (s.store p v).2 (if (s.store p v).1 then p :: todo else todo) rest :=
  h.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1.uses (n := 1) (r := 1) (.store s (h3 p List.mem_cons_self).1 v), h2.store (h3 p List.mem_cons_self).2 v, fun q hq ↦ by
    rw [store_seg_used]
    exact h3 q (List.mem_cons_of_mem _ hq)⟩

/-- **A whole pass.** -/
theorem pass (v : LeanVM.Parameters.E) : ∀ {rest todo : List Nat} {s : SegMem T}, Fine E s todo rest →
    Fine E (spreadTo v rest (todo, s)).2 (spreadTo v rest (todo, s)).1 []
  | [], _, _, h => h
  | _ :: _, _, _, h => by
    rw [spreadTo_cons]
    exact pass v (h.store v)

/-- **The growth of the full stack fits.** -/
theorem stack_fit (h : Fine E s todo rest) {hd : VecHdr} (hf : todo.length = hd.cap.toNat) : AnyStop E ∨ GrowFits 4 hd :=
  h.imp_right fun h ↦ h.2.1.growFits hf.symm

/-- **The growth of a full list of events fits**, where the list is no longer than in the state `s`. -/
theorem events_fit (h : Fine E s todo rest) {n : Nat} (hn : n ≤ s.seg.events.size) {hd : VecHdr} (hf : n = hd.cap.toNat) : AnyStop E ∨ GrowFits 32 hd :=
  h.imp_right fun h ↦ growFits_events.mpr (hf ▸ Nat.lt_of_le_of_lt hn (h.1.fits.size_lt (n := 0)))

end Fine

end

end ProverX64V3Clmul.Execute.SegWalk.Spread

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Spread.Fine.pass
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Spread.Fine.stack_fit
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Spread.Fine.events_fit
