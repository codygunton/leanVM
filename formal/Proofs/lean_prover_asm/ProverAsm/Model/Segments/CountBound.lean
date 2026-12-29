module

public import ProverAsm.Model.Segments.MemInv

/-!
# The counts a segment starts from

A segment's start (`segInit`) sees memory's cells, the predicted arguments (set in place, or as
seeds below `LOW`) and unwritten cells. The predicted arguments are cells of memory
(`predictArgs`), so a bound on memory's counts bounds every count a segment starts from
(`segInit_view_count_le`), which gives its walk's room (`CountsRoom.of_le`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell WalkState GPowTable)

@[expose] public section

variable {T : Type}

/-- **Every count of `m` at most `B`.** -/
def CountsAtMost (B : Nat) (m : Mem T) : Prop := ∀ k, (m.cells k).count ≤ B

/-! ## The predicted arguments -/

/-- `predict`'s ratio keeps iteration 2's cell. -/
theorem predictOffset.ratio_cell {c1 c2 : Cell} {o : Nat} {a : Arg}
    (h : predictOffset.ratio c1 c2 o = some (some a)) : a.2.1 = c2 := by
  unfold predictOffset.ratio at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.mp h
      cases hr; rfl

/-- **An argument `predict` finds is a cell of memory**: iteration 2's, at its offset. -/
theorem predictOffset_cell {m : Mem T} {at1 at2 : Start} {frame1 : List Cell} {o : Nat} {a : Arg}
    (h : predictOffset m at1 at2 frame1 o = some (some a)) : a.2.1 = m.cells (at2.fp + o) := by
  unfold predictOffset at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · exact predictOffset.ratio_cell h
  · split at h
    · cases h
    · split at h
      · cases h
      · exact predictOffset.ratio_cell h

/-- **`predict`'s arguments' counts are memory's**, so at most memory's bound. -/
theorem predictArgs_count_le {x : WalkState T} {at1 at2 : Start} {frame1 : List Cell} {B : Nat}
    (hm : CountsAtMost B x.1) {args : List Arg} (h : predictArgs x at1 frame1 at2 = some args) :
    ∀ a ∈ args, a.2.1.count ≤ B := by
  unfold predictArgs at h
  suffices H : ∀ (l : List Nat) (acc : Option (List Arg)),
      (∀ as, acc = some as → ∀ a ∈ as, a.2.1.count ≤ B) → ∀ as,
      l.foldl (fun acc o ↦ acc.bind fun args ↦ (predictOffset x.1 at1 at2 frame1 o).map fun a ↦
        args ++ a.toList) acc = some as → ∀ a ∈ as, a.2.1.count ≤ B from
    H _ _ (fun as h a ha ↦ by cases h; cases ha) args h
  intro l
  induction l with
  | nil => intro acc hacc as h; exact hacc as h
  | cons o l ih =>
    intro acc hacc as h
    refine ih _ (fun bs hbs a ha ↦ ?_) as h
    cases acc with
    | none => cases hbs
    | some as0 =>
      change (predictOffset x.1 at1 at2 frame1 o).map (fun a ↦ as0 ++ a.toList) = some bs at hbs
      cases hp : predictOffset x.1 at1 at2 frame1 o with
      | none => rw [hp] at hbs; cases hbs
      | some oa =>
        rw [hp] at hbs
        obtain rfl := Option.some.inj hbs
        rcases List.mem_append.mp ha with ha | ha
        · exact hacc as0 rfl a ha
        · cases oa with
          | none => simp at ha
          | some a' =>
            have haa : a = a' := List.mem_singleton.mp ha
            subst haa
            rw [predictOffset_cell hp]
            exact hm _

/-- **`Prediction::args`' counts are the prediction's.** -/
theorem predArgs_count_le_of {p : Prediction Arg} {B : Nat} (hp : ∀ a ∈ p.args, a.2.1.count ≤ B)
    (k : Nat) : ∀ x ∈ predArgs p k, x.2.count ≤ B := by
  intro x hx
  unfold predArgs at hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact hp a ha

/-! ## A segment's start -/

/-- Setting cells of counts at most `B` keeps every count at most `B`. -/
theorem countsAtMost_foldl_setCell {B : Nat} : ∀ (l : List (Nat × Cell)) (m : Mem T), CountsAtMost B m →
    (∀ x ∈ l, x.2.count ≤ B) →
    CountsAtMost B (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m)
  | [], _, hm, _ => hm
  | x :: l, m, hm, hl => by
    have hx : CountsAtMost B (if low ≤ x.1 then m.setCell x.1 x.2 else m) := by
      split
      · intro k
        show (if k = x.1 then x.2 else m.cells k).count ≤ B
        split
        · exact hl x List.mem_cons_self
        · exact hm k
      · exact hm
    exact countsAtMost_foldl_setCell l _ hx fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)

/-- **Every count a segment starts from** (`view`: memory's cells, the predicted arguments in place
or as seeds, unwritten cells) is at most `B` when memory's and the prediction's are. -/
theorem segInit_view_count_le {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c B : Nat}
    (hm : CountsAtMost B s.1) (hp : ∀ a ∈ p.args, a.2.1.count ≤ B) (k : Nat) :
    ((⟨(segInit s p bs c).1.1, (segInit s p bs c).2.2.1⟩ : SegMem T).view k).count ≤ B := by
  have hargs := predArgs_count_le_of hp (bs.getD c 0)
  have hmem : CountsAtMost B (segInit s p bs c).1.1 := by
    show CountsAtMost B (if c = 0 then s.1 else (predArgs p (bs.getD c 0)).foldl
      (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) s.1)
    split
    · exact hm
    · exact countsAtMost_foldl_setCell _ _ hm hargs
  unfold SegMem.view
  split
  · exact hmem k
  -- No overlay cell yet: the cell `fresh` gives.
  show (SegMem.fresh ⟨(segInit s p bs c).1.1, (segInit s p bs c).2.2.1⟩ k).count ≤ B
  unfold SegMem.fresh
  split
  · rename_i seed hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hxs : x ∈ (predArgs p (bs.getD c 0)).filter (·.1 < low) := List.mem_of_find?_eq_some hx
    exact hargs x (List.mem_filter.mp hxs).1
  · split
    · exact Nat.zero_le _
    · split
      · exact hmem k
      · exact Nat.zero_le _

end

end ProverAsm.Model.Segments
