module

public import ProverAsm.Model.Segments.MemInv
import ProverAsm.Model.Execute.MemFacts

/-!
# `Mem::spread`: the model as the machine runs it

`Mem::spread` (`execute.rs:622`) pops a cell off its stack, takes the cell's links out of the
table, and stores `v` in each, pushing those that were linked, until the stack is empty. The
model's `spread` bounds its passes by `used + 1`; the machine has no bound. With every link to a
cell below `used` (`MemFullAt.linksLt`) the bound is never reached: a pass pops a cell and pushes
only linked cells below `used`, each of which it writes. `spread_spreadsTo` gives the loop without a
bound (`Mem.SpreadsTo`), on which the machine's proof is an induction.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open LeanVM LeanVM.Parameters ProverAsm.Model.Execute

public section

variable {T : Type}

/-- **A pass** over cells `ps` below `u` keeps the links, and does not raise the stack's length
plus the linked cells below `u`. -/
theorem spreadTo_count {v : E} {u : Nat} : ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    (∀ p ∈ ps, p < u) → Mem.spreadTo v ps (todo, m) = .ok (todo', m') →
    m'.links = m.links ∧
      todo'.length + linkedCount m'.cells u ≤ todo.length + linkedCount m.cells u
  | [], _, _, _, _, _, hs => by cases hs; exact ⟨rfl, le_rfl⟩
  | p :: ps, todo, todo', m, m', hl, hs => by
    rw [Mem.spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      rw [ProverAsm.Model.Execute.store_eq] at hst
      split at hst
      · cases hst
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, hm1⟩ := hst
        -- The store writes cell `p` and leaves every other one.
        have hcell : ∀ i, (m1.cells i).state = .linked → (m.cells i).state = .linked := by
          intro i hi
          rw [← hm1, Mem.cells_setCell, Mem.cells_ensure] at hi
          split at hi
          · cases hi
          · exact hi
        obtain ⟨hlinks, hcount⟩ :=
          spreadTo_count (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) hs
        refine ⟨by rw [hlinks, ← hm1, Mem.links_setCell, Mem.links_ensure], ?_⟩
        by_cases hb : (m.cells p).state = .linked
        · simp only [hb, beq_self_eq_true, ↓reduceIte, List.length_cons] at hcount
          have := linkedCount_lt (u := u) hcell hb
            (by simp only [← hm1, Mem.cells_setCell, ↓reduceIte]; exact fun h ↦ by cases h)
            (hl p List.mem_cons_self)
          omega
        · simp only [(Bool.eq_false_iff.2 fun h ↦ hb (beq_iff_eq.1 h) :
            ((m.cells p).state == .linked) = false), Bool.false_eq_true, ↓reduceIte] at hcount
          have := linkedCount_le (u := u) hcell
          omega

/-- **A store** of a cell below `u` does not raise it either. -/
theorem store_count {v : E} {u p : Nat} {todo : List Nat} {m m1 : Mem T} {b : Bool} (hp : p < u) (h : m.store p v = .ok (b, m1)) :
    (if b then p :: todo else todo).length + linkedCount m1.cells u ≤ todo.length + linkedCount m.cells u :=
  (spreadTo_count (v := v) (ps := [p]) (fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact hp) (by
    rw [Mem.spreadTo_cons, h]
    simp [Mem.spreadTo, pure, Except.pure])).2

/-- **A pass of the loop** keeps the links below `u`, and the bound of the stack. -/
theorem pass_count {v : E} {u c N : Nat} {todo todo' : List Nat} {m m' : Mem T} (hl : ∀ c, ∀ p ∈ m.links c, p < u)
    (hN : (c :: todo).length + linkedCount m.cells u < N)
    (hs : Mem.spreadTo v (m.links c) (todo, m.setLinks c []) = .ok (todo', m')) :
    (∀ k, ∀ p ∈ m'.links k, p < u) ∧ todo'.length + linkedCount m'.cells u < N := by
  obtain ⟨hlinks, hcount⟩ := spreadTo_count (hl c) hs
  rw [Mem.cells_setLinks] at hcount
  rw [List.length_cons] at hN
  refine ⟨fun k p hp ↦ ?_, by omega⟩
  rw [hlinks, Mem.links_setLinks] at hp
  split at hp
  · exact absurd hp List.not_mem_nil
  · exact hl k p hp

/-- With every link to a cell below `u`, the loop with at least the stack's length plus the linked
cells below `u` passes is the loop without a bound. -/
theorem spreadLoop_spreadsTo {v : E} {u : Nat} : ∀ (n : Nat) {todo : List Nat} {m : Mem T},
    (∀ c, ∀ p ∈ m.links c, p < u) → todo.length + linkedCount m.cells u ≤ n →
    Mem.SpreadsTo v todo m (Mem.spreadLoop v n todo m)
  | n, [], m, _, _ => by rw [Mem.spreadLoop_nil]; exact .done m
  | 0, _ :: _, _, _, hn => by simp only [List.length_cons] at hn; omega
  | n + 1, c :: todo, m, hl, hn => by
    rw [Mem.spreadLoop_cons]
    split
    · rename_i e hs
      exact .fail hs
    · rename_i todo' m' hs
      obtain ⟨hlinks, hcount⟩ := spreadTo_count (hl c) hs
      simp only [List.length_cons] at hn
      refine .step hs (spreadLoop_spreadsTo (u := u) n (fun k p hp ↦ ?_) (by
        rw [Mem.cells_setLinks] at hcount; omega))
      rw [hlinks, Mem.links_setLinks] at hp
      split at hp
      · exact absurd hp List.not_mem_nil
      · exact hl k p hp

/-- **`spread` is its loop without a bound**, every link to a cell below `used`. -/
theorem spread_spreadsTo {x : Mem T} (hl : ∀ c, ∀ p ∈ x.links c, p < x.used)
    (c : Nat) (v : E) : Mem.SpreadsTo v [c] x (x.spread c v) :=
  spreadLoop_spreadsTo (x.used + 1) hl (by
    simp only [List.length_singleton]
    have := linkedCount_le_self x.cells x.used
    omega)

/-- A cell's links set to what they are: the same memory. -/
theorem setLinks_self (x : Mem T) (c : Nat) : x.setLinks c (x.links c) = x := by
  cases x
  simp only [Mem.setLinks, Mem.mk.injEq, true_and, and_true]
  funext i
  split <;> simp_all

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
