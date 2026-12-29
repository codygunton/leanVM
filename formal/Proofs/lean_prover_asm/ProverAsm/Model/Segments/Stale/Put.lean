module

public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.SerialKeep
import all ProverAsm.Model.Segments.E2b
import ProverAsm.Heavy

/-!
# A store on two memories with the same live links

`Mem::read` writes `0` in an unwritten cell and leaves its links, so after an unwritten read a link can end in a written cell: a stale link. A store that `spread` carries
over a stale link must be of the word there.

- `Live`: the links that a store follows, between two unwritten cells. `Ob m x w`: the unwritten cell `x` has a stale link to a cell with the word `w`.
- **`put_twin`**: where a store succeeds on `m`, it succeeds on each memory `n` with the same cells and the same live links whose stale links the store meets, and leaves the
  same cells and live links. The order of the links, and the stale links with the word that the store carries, make no difference.

The merge's memory is clean only on the cells `X` that no later segment writes, so the lemmas are on `X` (`Within`); the serial memory's are on every cell.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM.Parameters
open ProverAsm.Model.Execute (Mem Cell CellState)

variable {T : Type} {m m' n n' : Mem T} {v w : E} {X : Nat → Prop} {c : Nat}

@[expose] public section

/-- Cell `x` is written. -/
def Wr (m : Mem T) (x : Nat) : Prop := (m.cells x).state = .written

/-- A link that a store follows: between two unwritten cells. -/
def Live (m : Mem T) (x y : Nat) : Prop := ¬ Wr m x ∧ ¬ Wr m y ∧ x ≠ y ∧ y ∈ m.links x

/-- **An unwritten cell with a stale link** to a cell with the word `w`: a store on `x` must be of `w`. -/
def Ob (m : Mem T) (x : Nat) (w : E) : Prop := ¬ Wr m x ∧ ∃ y ∈ m.links x, Wr m y ∧ (m.cells y).word = w

/-- What the store lemmas need of the memory: on the cells `X`, nothing past `used`; each link leaves a cell of `X`, not unwritten, for a cell of `X` or a written one. -/
structure Within (X : Nat → Prop) (m : Mem T) : Prop where
  above : ∀ k, m.used ≤ k → X k → (m.cells k).state = .unwritten
  links : ∀ x y, y ∈ m.links x → X x ∧ (X y ∨ Wr m y)
  linked : ∀ x y, y ∈ m.links x → (m.cells x).state ≠ .unwritten

end

public section

theorem Within.of_clean (h : m.Clean) (hl : ∀ x y, y ∈ m.links x → (m.cells x).state ≠ .unwritten) : Within (fun _ ↦ True) m :=
  ⟨fun k hk _ ↦ by rw [h k hk]; rfl, fun _ _ _ ↦ ⟨trivial, .inl trivial⟩, hl⟩

theorem linked_of (h : Within X m) {x y : Nat} (hy : y ∈ m.links x) (hx : ¬ Wr m x) : (m.cells x).state = .linked := by
  have := h.linked x y hy
  unfold Wr at hx
  cases hs : (m.cells x).state
  · exact absurd hs this
  · rfl
  · exact absurd hs hx

private theorem xinv (h : Within X m) : E2b.XInv X m := ⟨h.above, h.links⟩

/-- **What a store leaves**: its cell written; each cell as it was, or written with the word; the links of the cells left unwritten; and each cell that a link reaches from a linked
cell that the store wrote is written with the word. -/
theorem put_spec (hm : Within X m) (hc : X c) (h : m.put c v = .ok m') :
    (Wr m' c ∧ (m'.cells c).word = v) ∧
      (∀ x, m'.cells x = m.cells x ∨ (¬ Wr m x ∧ m'.cells x = { m.cells x with word := v, state := .written })) ∧
      (∀ x, ¬ Wr m' x → m'.links x = m.links x) ∧
      (∀ p, (m.cells p).state = .linked → Wr m' p → ∀ q ∈ m.links p, Wr m' q ∧ (m'.cells q).word = v) ∧ (∀ x, m'.links x ⊆ m.links x) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := E2b.put_facts (xinv hm) hc h
  exact ⟨h1, h2, fun x hx ↦ (h3 x).resolve_right hx, h4, (E2b.put_reach (xinv hm) hc h).1⟩

theorem put_wr (hm : Within X m) (hc : X c) (h : m.put c v = .ok m') {x : Nat} (hx : Wr m x) : Wr m' x ∧ m'.cells x = m.cells x := by
  have he := ((put_spec hm hc h).2.1 x).resolve_right fun h ↦ h.1 hx
  exact ⟨by unfold Wr; rw [he]; exact hx, he⟩

/-- A cell that the store wrote holds its word. -/
theorem put_new (hm : Within X m) (hc : X c) (h : m.put c v = .ok m') {x : Nat} (hx : ¬ Wr m x) (hx' : Wr m' x) :
    m'.cells x = { m.cells x with word := v, state := .written } := by
  rcases (put_spec hm hc h).2.1 x with he | he
  · exact absurd (by unfold Wr at hx' ⊢; rw [← he]; exact hx') hx
  · exact he.2

theorem put_within (hm : Within X m) (hc : X c) (h : m.put c v = .ok m') : Within X m' := by
  obtain ⟨h1, -⟩ := E2b.put_facts (xinv hm) hc h
  refine ⟨h1.above, h1.links, fun x y hy ↦ ?_⟩
  have := hm.linked x y ((put_spec hm hc h).2.2.2.2 x hy)
  rcases (put_spec hm hc h).2.1 x with he | he
  · rw [he]; exact this
  · rw [he.2]; nofun

/-! ## A store that no cell stops -/

section Total

variable {n0 : Mem T} {R : Nat → Prop}

/-- The memory of `n0` with cells of `R` written with `v`. -/
private def Upto (n0 n : Mem T) (R : Nat → Prop) (v : E) : Prop := ∀ x, n.cells x = n0.cells x ∨ (R x ∧ Wr n x ∧ (n.cells x).word = v)

/-- A cell that a store meets: of `R`, or written with the word. -/
private def Meets (n0 : Mem T) (R : Nat → Prop) (v : E) (p : Nat) : Prop := R p ∨ (Wr n0 p ∧ (n0.cells p).word = v)

private theorem store_total (hR : ∀ q, R q → ¬ Wr n0 q) (hn : Upto n0 n R v) {p : Nat} (hp : Meets n0 R v p) :
    ∃ n1, n.store p v = .ok ((n.cells p).state == .linked, n1) ∧ n1.links = n.links ∧ Upto n0 n1 R v ∧ ((n.cells p).state = .linked → R p) := by
  have hno : ¬ ((n.cells p).state = .written ∧ (n.cells p).word ≠ v) := by
    rintro ⟨h1, h2⟩
    rcases hn p with he | ⟨-, -, hw⟩
    · rcases hp with hp | ⟨-, hw⟩
      · exact hR p hp (by unfold Wr; rw [← he]; exact h1)
      · exact h2 (by rw [he]; exact hw)
    · exact h2 hw
  refine ⟨(n.ensure p).setCell p { n.cells p with word := v, state := .written }, ?_, by simp, fun x ↦ ?_, fun hl ↦ ?_⟩
  · rw [Execute.store_eq, ite_eq_right hno]
  · simp only [Execute.Mem.cells_setCell, Execute.Mem.cells_ensure, Wr]
    by_cases hx : x = p
    · subst hx
      simp only [↓reduceIte]
      rcases hp with hp | ⟨hw, hv⟩
      · exact .inr ⟨hp, trivial, trivial⟩
      · left
        have he : n.cells x = n0.cells x := (hn x).resolve_right fun h ↦ hR x h.1 hw
        rw [he, ← hv, ← show (n0.cells x).state = .written from hw]
    · simp only [hx, ↓reduceIte]
      exact hn x
  · rcases hp with hp | ⟨hw, -⟩
    · exact hp
    · rcases hn p with he | h
      · unfold Wr at hw; rw [he, hw] at hl; cases hl
      · exact h.1

private theorem spreadTo_total (hR : ∀ q, R q → ¬ Wr n0 q) : ∀ (ps todo : List Nat) {n : Mem T}, (∀ p ∈ ps, Meets n0 R v p) → Upto n0 n R v →
    ∃ todo' n1, Mem.spreadTo v ps (todo, n) = .ok (todo', n1) ∧ n1.links = n.links ∧ Upto n0 n1 R v ∧ ∀ q ∈ todo', q ∈ todo ∨ R q
  | [], todo, n, _, hn => ⟨todo, n, rfl, rfl, hn, fun _ h ↦ .inl h⟩
  | p :: ps, todo, n, hp, hn => by
    obtain ⟨n1, h1, h2, h3, h4⟩ := store_total hR hn (hp p List.mem_cons_self)
    obtain ⟨todo', n2, g1, g2, g3, g4⟩ := spreadTo_total hR ps (if ((n.cells p).state == .linked) = true then p :: todo else todo)
      (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h3
    refine ⟨todo', n2, ?_, g2.trans h2, g3, fun q hq ↦ ?_⟩
    · rw [Execute.Mem.spreadTo_cons, h1]
      exact g1
    · rcases g4 q hq with h | h
      · split at h
        · rename_i hl
          rcases List.mem_cons.1 h with rfl | h
          · exact .inr (h4 (by simpa using hl))
          · exact .inl h
        · exact .inl h
      · exact .inr h

private theorem spreadsTo_total (hR : ∀ q, R q → ¬ Wr n0 q) (hcl : ∀ q, R q → ∀ p ∈ n0.links q, Meets n0 R v p) {todo : List Nat} {n : Mem T}
    {r : Except Execute.Fault (Mem T)} (h : Mem.SpreadsTo v todo n r) : (∀ q ∈ todo, R q) → (∀ x, n.links x ⊆ n0.links x) → Upto n0 n R v →
    ∃ n', r = .ok n' ∧ Upto n0 n' R v := by
  induction h with
  | done n => exact fun _ _ hn ↦ ⟨n, rfl, hn⟩
  | @fail c todo n e hs =>
    intro hT hl hn
    obtain ⟨_, _, h1, -⟩ := spreadTo_total hR (n.links c) todo (n := n.setLinks c []) (fun p hp ↦ hcl c (hT c List.mem_cons_self) p (hl c hp)) hn
    rw [hs] at h1
    cases h1
  | @step c todo todo' n n1 r hs _ ih =>
    intro hT hl hn
    obtain ⟨_, _, h1, h2, h3, h4⟩ := spreadTo_total hR (n.links c) todo (n := n.setLinks c []) (fun p hp ↦ hcl c (hT c List.mem_cons_self) p (hl c hp)) hn
    rw [hs] at h1
    cases h1
    refine ih (fun q hq ↦ (h4 q hq).elim (fun h ↦ hT q (List.mem_cons_of_mem _ h)) id) (fun x y hy ↦ ?_) h3
    rw [h2, Execute.Mem.links_setLinks] at hy
    split at hy
    · cases hy
    · exact hl x hy

/-- **A store succeeds** where each cell that it can meet is unwritten, in a set `R` that the links do not leave but for cells written with its word. -/
private theorem put_total (hn : Within X n) (hc : X c) (hR : ∀ q, R q → ¬ Wr n q) (hcl : ∀ q, R q → ∀ p ∈ n.links q, Meets n R v p) (h0 : Meets n R v c) :
    ∃ n', n.put c v = .ok n' ∧ Upto n n' R v := by
  obtain ⟨n1, h1, h2, h3, h4⟩ := store_total hR (n := n) (fun _ ↦ .inl rfl) h0
  rw [Execute.put_eq, h1]
  dsimp only
  split
  · rename_i hl
    exact spreadsTo_total hR hcl ((E2b.store_xinv (xinv hn) h1).spread_spreadsTo hc v)
      (fun q hq ↦ by rw [List.mem_singleton.1 hq]; exact h4 (by simpa using hl)) (fun x ↦ by rw [h2]) h3
  · exact ⟨n1, rfl, h3⟩

end Total

/-- One direction of `put_twin`: the cells that a store writes on `m` hold all that it can meet on `n`. -/
private theorem put_twin' (hm : Within X m) (hn : Within X n) (hc : X c) (hcells : n.cells = m.cells) (hlive : ∀ x y, Live n x y → Live m x y) (h : m.put c v = .ok m')
    (hob : ∀ x w, Ob n x w → Wr m' x → (m'.cells x).word = w) :
    ∃ n', n.put c v = .ok n' ∧ ∀ x, n'.cells x = n.cells x ∨ ((¬ Wr m x ∧ Wr m' x) ∧ Wr n' x ∧ (n'.cells x).word = v) := by
  have hw : ∀ x, Wr n x ↔ Wr m x := fun x ↦ by unfold Wr; rw [hcells]
  have hnew : ∀ x, ¬ Wr m x → Wr m' x → (m'.cells x).word = v := fun x h1 h2 ↦ by rw [put_new hm hc h h1 h2]
  refine put_total (R := fun x ↦ ¬ Wr m x ∧ Wr m' x) hn hc (fun q hq h ↦ hq.1 ((hw q).1 h)) (fun q hq p hp ↦ ?_) ?_
  · by_cases hpw : Wr n p
    · refine .inr ⟨hpw, ?_⟩
      rw [← hob q _ ⟨fun h ↦ hq.1 ((hw q).1 h), p, hp, hpw, rfl⟩ hq.2]
      exact hnew q hq.1 hq.2
    · by_cases hqp : q = p
      · exact .inl (hqp ▸ hq)
      · obtain ⟨-, -, -, hpm⟩ := hlive q p ⟨fun h ↦ hq.1 ((hw q).1 h), hpw, hqp, hp⟩
        exact .inl ⟨fun h ↦ hpw ((hw p).2 h), ((put_spec hm hc h).2.2.2.1 q (linked_of hm hpm hq.1) hq.2 p hpm).1⟩
  · by_cases hcw : Wr m c
    · refine .inr ⟨(hw c).2 hcw, ?_⟩
      rw [hcells, ← (put_wr hm hc h hcw).2]
      exact (put_spec hm hc h).1.2
    · exact .inl ⟨hcw, (put_spec hm hc h).1.1⟩

/-- A stale link that a store meets holds its word. -/
theorem ob_put (hm : Within X m) (hc : X c) (h : m.put c v = .ok m') {x : Nat} (hob : Ob m x w) (hx : Wr m' x) : (m'.cells x).word = w := by
  obtain ⟨h0, y, hy, hyw, rfl⟩ := hob
  rw [put_new hm hc h h0 hx, ← ((put_spec hm hc h).2.2.2.1 x (linked_of hm hy h0) hx y hy).2, (put_wr hm hc h hyw).2]

/-- **A store on two memories with the same cells and live links.** -/
theorem put_twin (hm : Within X m) (hn : Within X n) (hc : X c) (hcells : n.cells = m.cells) (hlive : ∀ x y, Live m x y ↔ Live n x y) (h : m.put c v = .ok m')
    (hob : ∀ x w, Ob n x w → Wr m' x → (m'.cells x).word = w) :
    ∃ n', n.put c v = .ok n' ∧ n'.cells = m'.cells ∧ ∀ x y, Live m' x y ↔ Live n' x y := by
  obtain ⟨n', h', h1⟩ := put_twin' hm hn hc hcells (fun x y ↦ (hlive x y).2) h hob
  have hw : ∀ x, Wr n x ↔ Wr m x := fun x ↦ by unfold Wr; rw [hcells]
  -- the cells written on `n` are written on `m`, so the stale links of `m` do not stop the same argument back
  have hsub : ∀ x, ¬ Wr n x → Wr n' x → Wr m' x := fun x h2 h3 ↦ by
    rcases h1 x with he | he
    · exact absurd (by unfold Wr at h3 ⊢; rw [← he]; exact h3) h2
    · exact he.1.2
  obtain ⟨m2, hm2, h2⟩ := put_twin' hn hm hc hcells.symm (fun x y ↦ (hlive x y).1) h' fun x w hx hxw ↦ by
    have hx0 : ¬ Wr n x := fun h ↦ hx.1 ((hw x).1 h)
    have hxm := hsub x hx0 hxw
    rw [put_new hn hc h' hx0 hxw, ← ob_put hm hc h hx hxm, put_new hm hc h hx.1 hxm]
  obtain rfl : m2 = m' := Except.ok.inj (hm2.symm.trans h)
  have hiff : ∀ x, ¬ Wr m x → (Wr m2 x ↔ Wr n' x) := fun x hx ↦ by
    refine ⟨fun h3 ↦ ?_, fun h3 ↦ hsub x (fun h ↦ hx ((hw x).1 h)) h3⟩
    rcases h2 x with he | he
    · exact absurd (by unfold Wr at h3 ⊢; rw [← he]; exact h3) hx
    · exact he.1.2
  have hce : n'.cells = m2.cells := funext fun x ↦ by
    by_cases hx : Wr m x
    · rw [(put_wr hm hc h hx).2, (put_wr hn hc h' ((hw x).2 hx)).2, hcells]
    · by_cases hx' : Wr m2 x
      · rw [put_new hm hc h hx hx', put_new hn hc h' (fun h ↦ hx ((hw x).1 h)) ((hiff x hx).1 hx'), hcells]
      · have e1 := ((put_spec hm hc h).2.1 x).resolve_right fun he ↦ hx' (by unfold Wr; rw [he.2])
        have e2 := ((put_spec hn hc h').2.1 x).resolve_right fun he ↦ hx' ((hiff x hx).2 (by unfold Wr; rw [he.2]))
        rw [e1, e2, hcells]
  have hw' : ∀ x, Wr n' x ↔ Wr m2 x := fun x ↦ by unfold Wr; rw [hce]
  have hback : ∀ x, ¬ Wr m2 x → ¬ Wr m x := fun x hx h3 ↦ hx (put_wr hm hc h h3).1
  refine ⟨n', h', hce, fun x y ↦ ⟨fun ⟨a, b, d, e⟩ ↦ ?_, fun ⟨a, b, d, e⟩ ↦ ?_⟩⟩
  · rw [(put_spec hm hc h).2.2.1 x a] at e
    refine ⟨fun h ↦ a ((hw' x).1 h), fun h ↦ b ((hw' y).1 h), d, ?_⟩
    rw [(put_spec hn hc h').2.2.1 x fun h ↦ a ((hw' x).1 h)]
    exact ((hlive x y).1 ⟨hback x a, hback y b, d, e⟩).2.2.2
  · rw [(put_spec hn hc h').2.2.1 x a] at e
    have ha : ¬ Wr m2 x := fun h ↦ a ((hw' x).2 h)
    have hb : ¬ Wr m2 y := fun h ↦ b ((hw' y).2 h)
    refine ⟨ha, hb, d, ?_⟩
    rw [(put_spec hm hc h).2.2.1 x ha]
    exact ((hlive x y).2 ⟨fun h ↦ hback x ha ((hw x).1 h), fun h ↦ hback y hb ((hw y).1 h), d, e⟩).2.2.2

/-- A cell that a store leaves unwritten keeps its stale links, and gets no new one where live links go both ways. -/
theorem ob_put_iff (hm : Within X m) (hc : X c) (hs : ∀ x y, Live m x y → Live m y x) (h : m.put c v = .ok m') {x : Nat} (hx : ¬ Wr m' x) : Ob m' x w ↔ Ob m x w := by
  have hx0 : ¬ Wr m x := fun h1 ↦ hx (put_wr hm hc h h1).1
  have hl := (put_spec hm hc h).2.2.1 x hx
  constructor
  · rintro ⟨-, y, hy, hyw, he⟩
    rw [hl] at hy
    by_cases h1 : Wr m y
    · exact ⟨hx0, y, hy, h1, by rw [← (put_wr hm hc h h1).2]; exact he⟩
    · have hxy : x ≠ y := fun e ↦ hx (e ▸ hyw)
      obtain ⟨-, -, -, hxl⟩ := hs x y ⟨hx0, h1, hxy, hy⟩
      exact absurd ((put_spec hm hc h).2.2.2.1 y (linked_of hm hxl h1) hyw x hxl).1 hx
  · rintro ⟨-, y, hy, hyw, he⟩
    refine ⟨hx, y, by rw [hl]; exact hy, (put_wr hm hc h hyw).1, ?_⟩
    rw [(put_wr hm hc h hyw).2]
    exact he

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.put_twin
