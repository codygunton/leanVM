module

public import ProverAsm.Runtime.X64.LinkedChecks
import ProverAsm.Heavy

/-!
# A search tree that stands for a list of numbers

A check that looks up a label, or asks whether two of `n` objects meet, reads a list once for each question. The kernel
can not do that on a linked file. Here a witness tree `T` stands for the list `es` of pairs (key, value):

- `isTab T es`: one pass over `es`. It gives that the tree's look-up is the list's search (`isTab_find`), that the keys
  are distinct (`isTab_nodup`), and that the tree has nothing else (`isTab_entry`).
- `KTree.chain D T`: one walk. If the key is `start * D + index` and the value the end, no two entries meet
  (`chain_apart`). `KTree.floor`: the interval that has a number.

No check asks that the tree is a search tree: a bad tree only fails.
-/

namespace ProverAsm.Runtime.X64

@[expose] public section

/-- A tree of keys `k`, each with its index `i` in the list and its value `a`. -/
inductive KTree where
  | tip
  | node (k i a : Nat) (l r : KTree)

namespace KTree

/-- The index and the value of the key `q`. -/
def get : KTree → Nat → Option (Nat × Nat)
  | .tip, _ => none
  | .node k i a l r, q => bif Nat.beq q k then some (i, a) else bif Nat.blt q k then l.get q else r.get q

/-- The interval from a key to its value that has `q`. -/
def floor : KTree → Nat → Option (Nat × Nat)
  | .tip, _ => none
  | .node k _ a l r, q => bif Nat.blt q k then l.floor q else bif Nat.blt q a then some (k, a) else r.floor q

def count : KTree → Nat
  | .tip => 0
  | .node _ _ _ l r => l.count + r.count + 1

/-- The entries in order. -/
def entries : KTree → List (Nat × Nat × Nat)
  | .tip => []
  | .node k i a l r => l.entries ++ (k, i, a) :: r.entries

/-- The walk in order: from the least allowed key `k₀` and the last end `e₀`, the next ones. The start of a key is
`k / D`. -/
def chain (D : Nat) : KTree → Nat → Nat → Option (Nat × Nat)
  | .tip, k₀, e₀ => some (k₀, e₀)
  | .node k _ a l r, k₀, e₀ =>
    match l.chain D k₀ e₀ with
    | none => none
    | some (k₁, e₁) =>
      bif Nat.ble k₁ k && Nat.ble e₁ (k / D) && Nat.ble (k / D) a then r.chain D (k + 1) a else none

end KTree

/-- The entry `j` of the list is in the tree with the index `i + j`. -/
def passOk (T : KTree) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | i, e :: es =>
    (match T.get e.1 with
      | some (j, b) => Nat.beq j i && Nat.beq b e.2
      | none => false) && passOk T (i + 1) es

/-- **The tree `T` stands for the list `es`.** -/
def isTab (T : KTree) (es : List (Nat × Nat)) : Bool := passOk T 0 es && Nat.beq T.count es.length

end

public section

namespace KTree

theorem get_mem {q : Nat} {v : Nat × Nat} : ∀ {T : KTree}, T.get q = some v → (q, v) ∈ T.entries
  | .tip, h => by cases h
  | .node k i a l r, h => by
    simp only [get] at h
    unfold entries
    cases e : Nat.beq q k with
    | true =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      rw [Nat.eq_of_beq_eq_true e]
      exact List.mem_append_right _ List.mem_cons_self
    | false =>
      rw [e] at h
      cases e' : Nat.blt q k with
      | true => rw [e'] at h; exact List.mem_append_left _ (get_mem h)
      | false => rw [e'] at h; exact List.mem_append_right _ (List.mem_cons_of_mem _ (get_mem h))

theorem floor_mem {q : Nat} {v : Nat × Nat} : ∀ {T : KTree}, T.floor q = some v →
    v.1 ≤ q ∧ q < v.2 ∧ ∃ i, (v.1, i, v.2) ∈ T.entries
  | .tip, h => by cases h
  | .node k i a l r, h => by
    simp only [floor] at h
    unfold entries
    cases e : Nat.blt q k with
    | true =>
      rw [e] at h
      obtain ⟨h1, h2, j, hj⟩ := floor_mem h
      exact ⟨h1, h2, j, List.mem_append_left _ hj⟩
    | false =>
      rw [e] at h
      cases e' : Nat.blt q a with
      | true =>
        rw [e'] at h
        obtain rfl := Option.some.inj h
        refine ⟨Nat.le_of_not_lt fun hc ↦ ?_, Nat.blt_eq.mp e', i, List.mem_append_right _ List.mem_cons_self⟩
        rw [Nat.blt_eq.mpr hc] at e
        cases e
      | false =>
        rw [e'] at h
        obtain ⟨h1, h2, j, hj⟩ := floor_mem h
        exact ⟨h1, h2, j, List.mem_append_right _ (List.mem_cons_of_mem _ hj)⟩

theorem length_entries : ∀ T : KTree, T.entries.length = T.count
  | .tip => rfl
  | .node _ _ _ l r => by
    simp only [entries, count, List.length_append, List.length_cons, length_entries l, length_entries r]
    omega

theorem chain_spec {D : Nat} : ∀ {T : KTree} {k₀ e₀ k₁ e₁ : Nat}, T.chain D k₀ e₀ = some (k₁, e₁) →
    k₀ ≤ k₁ ∧ e₀ ≤ e₁ ∧ (∀ x ∈ T.entries, k₀ ≤ x.1 ∧ x.1 < k₁ ∧ e₀ ≤ x.1 / D ∧ x.2.2 ≤ e₁) ∧
      T.entries.Pairwise fun a b ↦ a.1 < b.1 ∧ a.2.2 ≤ b.1 / D
  | .tip, _, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [entries], by simp [entries]⟩
  | .node k i a l r, k₀, e₀, k₁, e₁, h => by
    unfold chain at h
    split at h
    · cases h
    · next k₂ e₂ hl =>
      cases hc : Nat.ble k₂ k && Nat.ble e₂ (k / D) && Nat.ble (k / D) a with
      | false => rw [hc] at h; cases h
      | true =>
        rw [hc] at h
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        obtain ⟨⟨c1, c2⟩, c3⟩ := hc
        obtain ⟨l1, l2, l3, l4⟩ := chain_spec hl
        obtain ⟨r1, r2, r3, r4⟩ := chain_spec h
        refine ⟨by omega, by omega, fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨x1, x2, x3, x4⟩ := l3 x hx
            exact ⟨x1, by omega, x3, by omega⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, r2⟩
            · obtain ⟨x1, x2, x3, x4⟩ := r3 x hx
              exact ⟨by omega, x2, by omega, x4⟩
        · refine List.pairwise_append.mpr ⟨l4, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, r4⟩, fun x hx y hy ↦ ?_⟩
          · obtain ⟨x1, -, x3, -⟩ := r3 x hx
            exact ⟨by dsimp only; omega, x3⟩
          · obtain ⟨-, x2, -, x4⟩ := l3 x hx
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            · obtain ⟨y1, -, y3, -⟩ := r3 y hy
              exact ⟨by omega, by omega⟩

/-- **In a chain, an entry with a smaller key ends at or before the start of the other.** -/
theorem chain_apart {D : Nat} {T : KTree} (h : (T.chain D 0 0).isSome = true) {a b : Nat × Nat × Nat}
    (ha : a ∈ T.entries) (hb : b ∈ T.entries) (hab : a.1 < b.1) : a.2.2 ≤ b.1 / D := by
  obtain ⟨⟨k, e⟩, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨-, -, -, hp⟩ := chain_spec h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hp := List.pairwise_iff_getElem.mp hp
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact (hp i j hi hj hij).2
  · exact absurd hab (Nat.lt_irrefl _)
  · exact absurd (hp j i hj hi hij).1 (by omega)

end KTree

variable {T : KTree} {es : List (Nat × Nat)}

theorem passOk_get : ∀ {es : List (Nat × Nat)} {i : Nat}, passOk T i es = true →
    ∀ j (hj : j < es.length), T.get es[j].1 = some (i + j, es[j].2)
  | [], _, _, j, hj => by simp at hj
  | e :: es, i, h, j, hj => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero =>
      split at h1
      · next e' =>
        obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.mp h1
        rw [List.getElem_cons_zero, e', Nat.eq_of_beq_eq_true a1, Nat.eq_of_beq_eq_true a2]
        rfl
      · cases h1
    | succ j =>
      rw [List.getElem_cons_succ, passOk_get h2 j (Nat.lt_of_succ_lt_succ hj)]
      exact congrArg (fun n ↦ some (n, _)) (by omega)

/-- The pass in two parts. -/
theorem passOk_append : ∀ {a b : List (Nat × Nat)} {i : Nat}, passOk T i a = true → passOk T (i + a.length) b = true →
    passOk T i (a ++ b) = true
  | [], _, _, _, h => h
  | e :: a, b, i, h, h' => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨h1, passOk_append h2 ?_⟩
    rwa [show i + 1 + a.length = i + (e :: a).length by rw [List.length_cons]; omega]

/-- **The keys of the list are distinct.** -/
theorem isTab_nodup (h : isTab T es = true) : (es.map (·.1)).Nodup := by
  have h := (Bool.and_eq_true_iff.mp h).1
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ e
  rw [List.length_map] at hi hj
  simp only [List.getElem_map] at e
  have h1 := passOk_get h i hi
  have h2 := passOk_get h j hj
  rw [e, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at h1
  exact Fin.ext h1.1.symm

/-- Each entry of the list is in the tree. -/
theorem isTab_mem (h : isTab T es = true) {j : Nat} (hj : j < es.length) : (es[j].1, j, es[j].2) ∈ T.entries := by
  have := KTree.get_mem (passOk_get (Bool.and_eq_true_iff.mp h).1 j hj)
  rwa [Nat.zero_add] at this

/-- **Each entry of the tree is in the list.** -/
theorem isTab_entry (h : isTab T es = true) {x : Nat × Nat × Nat} (hx : x ∈ T.entries) : (x.1, x.2.2) ∈ es := by
  let L := es.mapIdx fun i e ↦ (e.1, i, e.2)
  have hL : L.Nodup := by
    have e : L.map (·.1) = es.map (·.1) := by
      refine List.ext_getElem (by simp [L]) fun i h1 h2 ↦ ?_
      simp [L]
    have hn : (L.map (·.1)).Nodup := e ▸ isTab_nodup h
    exact List.Pairwise.of_map (·.1) (fun _ _ hk he ↦ hk (congrArg (·.1) he)) hn
  have hs : L ⊆ T.entries := fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have hj' : j < es.length := by simpa [L] using hj
    simpa [L] using isTab_mem h hj'
  have hp := (List.Nodup.subperm hL hs).perm_of_length_le (by
    rw [KTree.length_entries, Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2]
    simp [L])
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp (hp.mem_iff.mpr hx)
  have hj' : j < es.length := by simpa [L] using hj
  rw [← e]
  simp [L]

/-- **The tree's look-up is the list's search.** -/
theorem isTab_find (h : isTab T es = true) (k : Nat) :
    (es.find? fun e ↦ Nat.beq k e.1).map (·.2) = (T.get k).map (·.2) := by
  cases e : es.find? fun e ↦ Nat.beq k e.1 with
  | some p =>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some e)
    have hk : k = es[j].1 := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq k e.1) e)
    rw [hk, passOk_get (Bool.and_eq_true_iff.mp h).1 j hj]
    rfl
  | none =>
    cases e' : T.get k with
    | none => rfl
    | some v =>
      have := List.find?_eq_none.mp e _ (isTab_entry h (KTree.get_mem e'))
      exact absurd (Nat.beq_refl k) this

end

#guard_axioms isTab_find
#guard_axioms KTree.chain_apart

end ProverAsm.Runtime.X64
