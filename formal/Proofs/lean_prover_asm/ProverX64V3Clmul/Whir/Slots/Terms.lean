module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage

/-!
# Sums of products in symbolic words: the tables of a straight-line code

`RowsSums.Terms` gives a symbolic word as an exclusive or of terms (`nf`, `den`). Here a code has `N` named words, the ghosts from `100` on, and ghosts of its own:
- `lookN`: a ghost's terms; `tabOf`: those of a cut's own ghosts after an edge, for the ghosts that have any (`tabOf_sound`);
- `tabN`: the table after some edges of a chain; `tabsC`: the whole chain computed once, with a check of its last table (`tabsC_end`).
-/

namespace ProverX64V3Clmul.Whir.Slots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums

@[expose] public section

/-- A ghost's terms: the `N` named words', else the table's. -/
def lookN (N : Nat) (e : Tab) (g : Nat) : Option (List Term) := if 100 ≤ g ∧ g < 100 + N then some [(0, .v (g - 100))] else List.lookup g e

/-- **The terms of the ghosts `gs` after an edge** with the ghosts `σ`, where there are any. -/
def tabOf (N : Nat) (σ : List (Nat × Sym)) (gs : List Nat) (e : Tab) : Tab := gs.filterMap fun j ↦ (nf (lookN N e) (sv σ j)).map fun l ↦ (j, l)

/-- The table after the first `i` edges, from `e` on. -/
def tabN (N : Nat) : List (List (Nat × Sym) × List Nat) → Tab → Nat → Tab
  | s :: ss, e, i + 1 => tabN N ss (tabOf N s.1 s.2 e) i
  | _, e, _ => e

/-- The last table passes `p`; each is computed once. -/
def tabsC (N : Nat) (p : Tab → Bool) : List (List (Nat × Sym) × List Nat) → Tab → Bool
  | [], e => p e
  | s :: ss, e => withTab (tabOf N s.1 s.2 e) (tabsC N p ss)

end

public section

theorem lookN_named {N : Nat} {e : Tab} {g : Nat} (h : 100 ≤ g ∧ g < 100 + N) : lookN N e g = some [(0, .v (g - 100))] := ite_eq_left h

theorem tabOf_sound [Kraken.Labels] {N : Nat} {env : Env} {b : Nat → BitVec 64} {σ : List (Nat × Sym)} {gs : List Nat} {e : Tab}
    (he : ∀ g l, lookN N e g = some l → env.vars g = den b l) {g : Nat} {l : List Term} (h : List.lookup g (tabOf N σ gs e) = some l) : gOf σ env g = den b l := by
  unfold tabOf at h
  induction gs with
  | nil => cases h
  | cons j gs ih =>
    rw [List.filterMap_cons] at h
    split at h
    · exact ih h
    · rename_i p hp
      obtain ⟨l0, h0, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [List.lookup_cons] at h
      split at h
      · rename_i hg
        cases h
        rw [show g = j from beq_iff_eq.mp hg]
        exact nf_sound he h0
      · exact ih h

theorem tabsC_end {N : Nat} {p : Tab → Bool} : ∀ {ss : List (List (Nat × Sym) × List Nat)} {e : Tab}, tabsC N p ss e = true → ∀ n, n = ss.length → p (tabN N ss e n) = true
  | [], _, h, _, rfl => h
  | s :: ss, e, h, _, rfl => by
    unfold tabsC at h
    rw [withTab_eq] at h
    exact tabsC_end h _ rfl

end

end ProverX64V3Clmul.Whir.Slots
