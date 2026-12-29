import Bridge.Elf.ElfWitness
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

/-!
# A label table as a search tree

The checker finds a label's address by a linear search that compares names. `lookup_eq`: a search tree over `labelKey`
gives the same function, if one pass finds each entry of the table in it, with its index, and the two have one size.
The same pass shows that the names are distinct (`keys_nodup`), with no comparison of pairs.
-/

namespace Wave0.Cert

open NativeRustc.ElfWitness
open Kraken (Label)

theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := Bool.and_eq_true_iff.mp h

inductive KTree where
  | tip
  | node (k i a : Nat) (l r : KTree)

def KTree.get : KTree → Nat → Option (Nat × Nat)
  | .tip, _ => none
  | .node k i a l r, q => bif Nat.beq q k then some (i, a) else bif Nat.blt q k then l.get q else r.get q

def KTree.keys : KTree → List Nat
  | .tip => []
  | .node k _ _ l r => k :: (l.keys ++ r.keys)

def KTree.count : KTree → Nat
  | .tip => 0
  | .node _ _ _ l r => l.count + r.count + 1

theorem KTree.length_keys : ∀ t : KTree, t.keys.length = t.count
  | .tip => rfl
  | .node _ _ _ l r => by simp [keys, count, length_keys l, length_keys r]

theorem KTree.mem_keys {q : Nat} {v : Nat × Nat} : ∀ {t : KTree}, t.get q = some v → q ∈ t.keys
  | .tip, h => by cases h
  | .node k i a l r, h => by
    simp only [get] at h
    cases e : Nat.beq q k with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact List.mem_cons_self
    | false =>
      rw [e] at h
      simp only [Bool.cond_false] at h
      cases e' : Nat.blt q k with
      | true => rw [e'] at h; exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_keys h))
      | false => rw [e'] at h; exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_keys h))

/-- The one pass: entry `i + j` of the table is in the tree with that index. -/
def tableOk (t : KTree) : Nat → List (Label × Nat) → Bool
  | _, [] => true
  | i, (l, a) :: r =>
    (match t.get (labelKey l) with
      | some (j, b) => Nat.beq j i && Nat.beq b a
      | none => false) && tableOk t (i + 1) r

theorem tableOk_get {t : KTree} : ∀ {tb : List (Label × Nat)} {i : Nat}, tableOk t i tb = true →
    ∀ j (hj : j < tb.length), t.get (labelKey tb[j].1) = some (i + j, tb[j].2)
  | [], _, _, j, hj => by simp at hj
  | (l, a) :: r, i, h, j, hj => by
    simp only [tableOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases j with
    | zero =>
      split at h1
      · rename_i e
        simp only [Bool.and_eq_true] at h1
        rw [List.getElem_cons_zero, e, Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2]
        rfl
      · cases h1
    | succ j =>
      have := tableOk_get h2 j (by simpa using hj)
      rw [List.getElem_cons_succ, this]
      congr 2
      omega

variable {t : KTree} {tb : List (Label × Nat)}

theorem keys_nodup (h : tableOk t 0 tb = true) : (tb.map fun p => labelKey p.1).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ e
  rw [List.length_map] at hi hj
  simp only [List.getElem_map] at e
  have h1 := tableOk_get h i hi
  have h2 := tableOk_get h j hj
  rw [e, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at h1
  exact Fin.ext h1.1.symm

/-- The tree and the table have one size. -/
def countOk (t : KTree) (tb : List (Label × Nat)) : Bool := Nat.beq t.count tb.length

/-- **The tree is the table's lookup.** -/
theorem lookup_eq (h : tableOk t 0 tb = true) (hc : countOk t tb = true) (l : Label) :
    (tb.find? (fun p => p.1 == l)).map (·.2) = (t.get (labelKey l)).map (·.2) := by
  cases e : tb.find? (fun p => p.1 == l) with
  | some p =>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some e)
    have hl : tb[j].1 = l := by simpa using List.find?_some e
    rw [← hl, tableOk_get h j hj]
    rfl
  | none =>
    cases e' : t.get (labelKey l) with
    | none => rfl
    | some v =>
      have hsub : (tb.map fun p => labelKey p.1) ⊆ t.keys := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        exact KTree.mem_keys (tableOk_get h j hj)
      have hp := (List.Nodup.subperm (keys_nodup h) hsub).perm_of_length_le
        (Nat.le_of_eq (by rw [KTree.length_keys, List.length_map]; exact Nat.eq_of_beq_eq_true hc))
      obtain ⟨p, hp, e2⟩ := List.mem_map.mp (hp.mem_iff.mpr (KTree.mem_keys e'))
      have := List.find?_eq_none.mp e p hp
      exact absurd (labelKey_inj e2) (by simpa using this)

end Wave0.Cert
