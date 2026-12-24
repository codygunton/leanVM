module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Keys

/-!
# A form's entries in memory

`BTreeMap`'s `Iter` hands out a tree's entries in key order, the entry `k` at its index in the node `kvAt`
names (DyingNext's model of the front, which `Iter` moves as `IntoIter` does). The entry's key is a
`Vec<usize>` holding its monomial there, its value the coefficient (`entry_at`).

A whole tree's shape (`ShapeAt`) is its live shape after any number `k ≤ count` of its entries
(`frontAt_of_shape`): `Iter` frees nothing.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Statement.Bus ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutOf.DyingNext ProverAsm.Bus.X64.LayoutOf.DropForms

/-- **The entry `k`** (counted from `0`) of a tree in memory: in the node `kvAt` names, at an index below
eleven, its key a `Vec<usize>` holding the entry's monomial, its value the entry's coefficient. -/
theorem entry_at {d : DataMem} : ∀ (n : Node) (h : Nat) (par : Option (BitVec 64 × Nat)) (k : Nat),
    NodeAt d h par n → (hk : k < n.entries.length) →
    (kvAt n h k).2.2 < 11 ∧ (∃ b, UsizesAt d (off (kvAt n h k).1 (8 + 24 * (kvAt n h k).2.2)) b n.entries[k].1) ∧
      EsAt d (off (kvAt n h k).1 (272 + 24 * (kvAt n h k).2.2)) [n.entries[k].2]
  | .mk a keys edges, h, par, k, hn, hk => by
    rw [NodeAt.eq_def] at hn
    obtain ⟨h11, -, -, hkeys, h0, hint⟩ := hn
    have hk' : k < count (.mk a keys edges) := hk
    have hent := entries_mk a keys edges
    rw [kvAt_mk]
    by_cases he : edges = []
    · subst he
      rw [count_mk (.inl rfl)] at hk'
      simp only [↓reduceIte] at hk'
      have he' : (Node.mk a keys []).entries = keys.map (·.2) := by
        rw [hent]; simp [Node.weave]
      have hget : (Node.mk a keys []).entries[k] = keys[k].2 := by simp [he']
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte, hget]
      exact ⟨by omega, ⟨keys[k].1, (hkeys k hk').1⟩, (hkeys k hk').2⟩
    · have hh : 0 < h := by
        rcases Nat.eq_zero_or_pos h with h0' | h0'
        · exact absurd (h0 h0') he
        · exact h0'
      obtain ⟨hlen, hj⟩ := hint hh
      have hne : edges.map count ≠ [] := by simpa using he
      have hcnt := hk'
      rw [count_mk (.inr hlen)] at hcnt
      simp only [he, ↓reduceIte] at hcnt
      have ht0 := (lt_total_iff hne k).mp (by rw [List.length_map]; omega)
      have hp0 := pick_lt hne k
      have hcs : (edges.map Node.entries).map List.length = edges.map count := by
        simp only [List.map_map]; rfl
      have hw := weave_getElem? (edges.map Node.entries) (keys.map (·.2)) k (by simp [hlen])
      rw [hcs] at hw
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : r < count edges[i] ∨ i + 1 < edges.length := by
        simpa only [hpk, getD_count hp, List.length_map] using ht0
      have hgd : (edges.map Node.entries).getD i [] = edges[i].entries := by
        simp [hp]
      rw [hpk, hgd] at hw
      simp only [hp, ↓reduceDIte]
      rw [← hent] at hw
      have hget := (List.getElem?_eq_getElem hk).symm.trans hw
      by_cases hr : r < count edges[i]
      · simp only [hr, ↓reduceIte]
        have hr' : r < edges[i].entries.length := hr
        simp only [hr', ↓reduceIte] at hw hget
        rw [List.getElem?_eq_getElem hr', Option.some.injEq] at hget
        obtain ⟨i1, i2, i3⟩ := entry_at edges[i] (h - 1) (some (a, i)) r (hj i hp).2 hr'
        rw [hget]
        exact ⟨i1, i2, i3⟩
      · simp only [hr, ↓reduceIte]
        have hr' : ¬ r < edges[i].entries.length := hr
        simp only [hr', ↓reduceIte] at hw hget
        have hi : i < keys.length := by omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hget
        rw [hget]
        exact ⟨by omega, ⟨keys[i].1, (hkeys i hi).1⟩, (hkeys i hi).2⟩
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The live shape after `k` entries**, the whole tree's shape and `k` at most its count. -/
theorem frontAt_of_shape {d : DataMem} {n : Node} {h : Nat} {par : Option (BitVec 64 × Nat)}
    (hs : ShapeAt d h par n) : ∀ k, k ≤ count n → FrontAt d h par n k
  | 0, _ => (frontAt_zero n h par).mpr hs
  | k + 1, hk => frontAt_succ n h k par (frontAt_of_shape hs k (by omega)) (by omega)

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter

end
