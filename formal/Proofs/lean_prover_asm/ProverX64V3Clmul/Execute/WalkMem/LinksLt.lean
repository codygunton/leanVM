module

public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MergeHypsOf

/-!
# Every link to a cell below `used`: what keeps it

`MemFullAt.linksLt` says every link of memory leads to a cell below its `used`. A cell's write keeps
it (`links` and `used` are the same), and so does `Mem::spread`, which only takes links out. This
file has the rest:

- `linksLt_grow`, `linksLt_ensure`: `used` rises, the links stay;
- `linksLt_link`: `Mem::link` covers both ends before it adds the edge;
- `linksLt_memOff`: the segments' runs write memory only in cells (`MemOff`);
- `linksLt_merge`: the merge covers the segment's `used` (`segments.rs:400`) before it moves the
  segment's links into memory (`segments.rs:401`), which lead below that `used`
  (`linksLt_runSegs`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Execute (Mem WalkState Plan GPowTable)
open ProverAsm.Model.Segments

public section

variable {T : Type} {x : Mem T}

/-- `Mem::grow` at a cell not covered. -/
theorem linksLt_grow (h : ∀ c, ∀ p ∈ x.links c, p < x.used) {i : Nat} (hi : x.used ≤ i) :
    ∀ c, ∀ p ∈ (x.grow i).links c, p < (x.grow i).used := fun c p hp ↦ by
  have := h c p hp
  show p < i + 1
  omega

/-- `Mem::ensure`. -/
theorem linksLt_ensure (h : ∀ c, ∀ p ∈ x.links c, p < x.used) (i : Nat) :
    ∀ c, ∀ p ∈ (x.ensure i).links c, p < (x.ensure i).used := fun c p hp ↦ by
  rw [Mem.links_ensure] at hp
  rw [Mem.used_ensure]
  exact Nat.lt_of_lt_of_le (h c p hp) (Nat.le_max_left _ _)

/-- `Mem::link`: both ends are below `used` after it. -/
theorem linksLt_link (h : ∀ c, ∀ p ∈ x.links c, p < x.used) (a b : Nat) :
    ∀ c, ∀ p ∈ (x.link a b).links c, p < (x.link a b).used := fun c p hp ↦ by
  have hu : (x.link a b).used = max (max x.used (a + 1)) (b + 1) := by
    unfold Mem.link
    rw [Mem.linkTo_used, Mem.used_ensure, Mem.linkTo_used, Mem.used_ensure]
  rw [hu]
  rcases Mem.mem_link_links.mp hp with hp | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · have := h c p hp
    omega
  · omega
  · omega

/-- **Memory written only in cells**, as the segments' runs write it. -/
theorem linksLt_memOff {X : Nat → Prop} {x' : Mem T} (hoff : MemOff X x x')
    (h : ∀ c, ∀ p ∈ x.links c, p < x.used) : ∀ c, ∀ p ∈ x'.links c, p < x'.used := by
  rw [← hoff.2] at h
  exact h

/-- **The merge's links**: memory covered up to the segment's `used` `u`, then the segment's links
`l` added to its own cells', each to a cell below `u`. -/
theorem linksLt_merge (h : ∀ c, ∀ p ∈ x.links c, p < x.used) {u : Nat} {l : Nat → List Nat}
    (hl : ∀ c, ∀ p ∈ l c, p < u) (own : Nat → Bool) {x' : Mem T}
    (hx' : x' = if x.used < u then x.ensure (u - 1) else x) :
    ∀ c, ∀ p ∈ (if own c then x'.links c ++ l c else x'.links c), p < x'.used := fun c p hp ↦ by
  have h' : (∀ c, ∀ p ∈ x'.links c, p < x'.used) ∧ u ≤ x'.used := by
    by_cases hu : x.used < u
    · simp only [hu, ↓reduceIte] at hx'
      subst hx'
      exact ⟨linksLt_ensure h _, by rw [Mem.used_ensure]; omega⟩
    · simp only [hu, ↓reduceIte] at hx'
      subst hx'
      exact ⟨h, by omega⟩
  obtain ⟨h', hu⟩ := h'
  split at hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact h' c p hp
    · exact Nat.lt_of_lt_of_le (hl c p hp) hu
  · exact h' c p hp

/-- **A segment's links** lead below its `used`, for each segment of a round that ran to its end. -/
theorem linksLt_runSegs [GPowTable T] [SharedGPowTable T] {plan : Plan} {p : Prediction Arg}
    {bs : List Nat} {s s' : WalkState T} {gs : List SegOut}
    (h : RunSegs (segMachine (T := T) plan) p bs 0 s (some (s', gs))) {g : SegOut} (hg : g ∈ gs) :
    ∀ c, ∀ q ∈ g.2.1.links c, q < g.2.1.used := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
  obtain ⟨si, si', hw, -⟩ := (runSegs_get h).2.2 i g hi
  exact (segWalk_lInv hw).2.1

end

end ProverX64V3Clmul.Execute.WalkMem
