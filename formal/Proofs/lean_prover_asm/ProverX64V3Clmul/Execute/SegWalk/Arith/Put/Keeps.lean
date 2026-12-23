module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Count
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model

/-!
# `Segment`'s `Machine::put` keeps the own ranges and the rows

`keeps_put`: `put` changes neither the own ranges nor the rows. `setSlot_slot`: the slot's cell
written back leaves the slot's machine as it is, so a written cell of the same word leaves `put`
at the slot's machine (`put_same'`).
-/

namespace ProverAsm.Model.Segments.SegMem

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Cell Mem)

variable {T : Type}

public section

/-! ## What `put` keeps: the own ranges and the rows; the slot written back -/

/-- **Two machines with the same own ranges and rows.** -/
@[expose] def Keeps (s s' : SegMem T) : Prop := s'.seg.own = s.seg.own ∧ s'.seg.rows = s.seg.rows

theorem Keeps.trans {s1 s2 s3 : SegMem T} (h1 : Keeps s1 s2) (h2 : Keeps s2 s3) : Keeps s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem keeps_slot (s : SegMem T) (c : Nat) : Keeps s (s.slot c).2 := by
  unfold slot; split
  · exact ⟨rfl, rfl⟩
  · by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
      simp [Keeps, over, hf, ho, abandon]

theorem keeps_setSlot (s : SegMem T) (c : Nat) (x : Cell) : Keeps s (s.setSlot c x) := by
  unfold setSlot; split <;> exact ⟨rfl, rfl⟩

theorem keeps_store (s : SegMem T) (c : Nat) (v : E) : Keeps s (s.store c v).2 := by
  have h1 := keeps_slot s c
  unfold store
  dsimp only
  split
  · exact h1.trans ⟨rfl, rfl⟩
  · have h2 := keeps_setSlot (s.slot c).2 c { (s.slot c).1 with word := v, state := .written }
    split
    · exact h1.trans (h2.trans ⟨rfl, rfl⟩)
    · exact h1.trans h2

theorem keeps_links (s : SegMem T) (f : Nat → List Nat) : Keeps s { s with seg.links := f } :=
  ⟨rfl, rfl⟩

theorem keeps_spreadTo (v : E) :
    ∀ (ps todo : List Nat) (s : SegMem T), Keeps s (spreadTo v ps (todo, s)).2
  | [], _, _ => ⟨rfl, rfl⟩
  | p :: ps, _, s => (keeps_store s p v).trans (keeps_spreadTo v ps _ _)

theorem keeps_spreadLoop (v : E) :
    ∀ (n : Nat) (todo : List Nat) (s : SegMem T), Keeps s (spreadLoop v n todo s)
  | 0, _, _ => ⟨rfl, rfl⟩
  | _ + 1, [], _ => ⟨rfl, rfl⟩
  | n + 1, _ :: _, s =>
    ((keeps_links s _).trans (keeps_spreadTo v _ _ _)).trans (keeps_spreadLoop v n _ _)

/-- **`put` keeps the own ranges and the rows.** -/
theorem keeps_put (s : SegMem T) (c : Nat) (v : E) : Keeps s (s.put c v) := by
  have h1 : Keeps s (s.ensure c) := ⟨rfl, rfl⟩
  have h2 := h1.trans (keeps_store (s.ensure c) c v)
  unfold put
  dsimp only
  split
  · exact h2.trans (keeps_spreadLoop v _ _ _)
  · exact h2

/-- **The slot's cell written back** leaves the slot's machine as it is. -/
theorem setSlot_slot (s : SegMem T) (c : Nat) :
    (s.slot c).2.setSlot c (s.slot c).1 = (s.slot c).2 := by
  cases hown : s.own c
  · have e : s.slot c = s.over c := by simp [slot, hown]
    rw [e]
    have ho' : (s.over c).2.own c = false := by rw [over_own]; exact hown
    rw [setSlot_of_not_own ho']
    have hx : (s.over c).1 = ((s.seg.overlay c).map Over.cell).getD (s.fresh c) := by
      have := slot_fst_cases s c
      rw [e] at this
      simpa [hown] using this
    have hm := over_overlay_cell s c c
    simp only [↓reduceIte] at hm
    obtain ⟨o, ho1, ho2⟩ : ∃ o, (s.over c).2.seg.overlay c = some o ∧ o.cell = (s.over c).1 := by
      cases h : (s.over c).2.seg.overlay c with
      | none => rw [h] at hm; simp at hm
      | some o =>
        rw [h] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        exact ⟨o, rfl, by rw [hx]; exact hm⟩
    have hs : ProverAsm.Model.Segments.setAt (s.over c).2.seg.overlay c
        (((s.over c).2.seg.overlay c).map ({ · with cell := (s.over c).1 })) =
        (s.over c).2.seg.overlay := by
      funext i
      unfold ProverAsm.Model.Segments.setAt
      split
      · next hi =>
        subst hi
        rw [ho1, ← ho2]
        rfl
      · rfl
    rw [hs]
  · have e : s.slot c = (s.mem.cells c, s) := by simp [slot, hown]
    rw [e]
    dsimp only
    rw [setSlot_of_own hown]
    have ec : s.mem.setCell c (s.mem.cells c) = s.mem := by
      unfold Mem.setCell
      have e : (fun i ↦ if i = c then s.mem.cells c else s.mem.cells i) = s.mem.cells :=
        funext fun i ↦ by split <;> simp_all
      rw [e]
    rw [ec]

/-- **A written cell of the same word**: `put` leaves the slot's machine. -/
theorem put_same' {s : SegMem T} {c : Nat} {v : E} {x : Cell} {s' : SegMem T}
    (hs : (s.ensure c).slot c = (x, s')) (hw : x.state = .written) (heq : x.word = v) :
    s.put c v = s' := by
  rw [put_same s c v hs hw heq]
  have := setSlot_slot (s.ensure c) c
  rw [hs] at this
  exact this


end

end ProverAsm.Model.Segments.SegMem
