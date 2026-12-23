module

public import ProverAsm.Bus.X64.BTree.Model
public import ProverAsm.Heavy

/-!
# A `BTreeMap`'s fill bounds its height

std's `BTreeMap` (`B = 6`) keeps every node but the root at least `MIN_LEN = 5` keys (`Filled`)
and its leaves at one height (`Uniform`). Such a tree of height `h` whose root holds a key has at
least `2 · 6^h - 1` entries (`count_ge_of_filled`): the root's at least two children each hold at
least `6^h - 1`. So a map of at most `70` entries has height at most `1` (`height_le_one`):
`71 = 1 + 2 · (5 + 6 · 5)` entries already admit height `2`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.BTree

open BNode

variable {T : Type} [SizeOf T] [BNode T]

/-- **The minimum fill**: every child holds at least `5` keys (`MIN_LEN`), and its subtree is
filled. The root itself is unconstrained. -/
def Filled (t : T) : Prop :=
  ∀ j (hj : j < (edges t).length), 5 ≤ len (edges t)[j] ∧ Filled (edges t)[j]
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem hj)

/-- **The tree at height `h`**: a leaf at height `0`, otherwise one more child than keys, each at
height `h - 1`. -/
def Uniform (h : Nat) (t : T) : Prop :=
  (h = 0 → edges t = []) ∧
    (0 < h → (edges t).length = len t + 1 ∧
      ∀ j (hj : j < (edges t).length), Uniform (h - 1) (edges t)[j])
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem hj)

theorem filled_unfold (t : T) : Filled t ↔
    ∀ j (hj : j < (edges t).length), 5 ≤ len (edges t)[j] ∧ Filled (edges t)[j] := by
  rw [Filled]

theorem uniform_unfold (h : Nat) (t : T) : Uniform h t ↔
    (h = 0 → edges t = []) ∧
      (0 < h → (edges t).length = len t + 1 ∧
        ∀ j (hj : j < (edges t).length), Uniform (h - 1) (edges t)[j]) := by
  rw [Uniform]

/-- Children each of at least `A - 1` entries: `l.length` of them hold at least `l.length (A - 1)`. -/
theorem length_mul_le_sum {α : Type} (A : Nat) (f : α → Nat) :
    ∀ l : List α, (∀ c ∈ l, A ≤ f c + 1) → l.length * A ≤ (l.map f).sum + l.length
  | [], _ => by simp
  | c :: l, h => by
    have h1 := h c List.mem_cons_self
    have h2 := length_mul_le_sum A f l fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    generalize l.length * A = P at h2 ⊢
    omega

/-- **The entries of a filled tree** at height `h` whose root holds at least `m` keys: at least
`(m + 1) · 6^h - 1`. -/
theorem count_ge : ∀ (h : Nat) (t : T) (m : Nat), Uniform h t → Filled t → m ≤ len t →
    (m + 1) * 6 ^ h ≤ count t + 1
  | 0, t, m, hu, _, hm => by
    have he : edges t = [] := ((uniform_unfold 0 t).mp hu).1 rfl
    rw [count_eq, he, List.map_nil, List.sum_nil, Nat.pow_zero, Nat.mul_one]
    omega
  | k + 1, t, m, hu, hf, hm => by
    obtain ⟨hlen, hch⟩ := ((uniform_unfold (k + 1) t).mp hu).2 (Nat.succ_pos k)
    have hc : ∀ c ∈ edges t, 6 ^ (k + 1) ≤ count c + 1 := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hfj := (filled_unfold t).mp hf j hj
      have := count_ge k (edges t)[j] 5 (hch j hj) hfj.2 hfj.1
      rw [Nat.pow_succ, Nat.mul_comm]
      exact this
    have hs := length_mul_le_sum (6 ^ (k + 1)) count (edges t) hc
    rw [hlen] at hs
    rw [count_eq t]
    calc (m + 1) * 6 ^ (k + 1) ≤ (len t + 1) * 6 ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ ((edges t).map count).sum + (len t + 1) := hs
      _ = ((edges t).map count).sum + len t + 1 := (Nat.add_assoc _ _ _).symm

/-- **A filled tree's entries**: at height `h`, its root holding a key, at least `2 · 6^h - 1`. -/
theorem count_ge_of_filled {h : Nat} {t : T} (hu : Uniform h t) (hf : Filled t)
    (hl : 1 ≤ len t) : 2 * 6 ^ h - 1 ≤ count t := by
  have := count_ge h t 1 hu hf hl
  omega

/-- **At most `70` entries, height at most `1`**: a filled tree of height `2` holds at least
`2 · 36 - 1 = 71`. -/
theorem height_le_one {h : Nat} {t : T} (hu : Uniform h t) (hf : Filled t) (hl : 1 ≤ len t)
    (hc : count t ≤ 70) : h ≤ 1 := by
  refine Nat.le_of_not_lt fun h2 => ?_
  have h36 : 6 ^ 2 ≤ 6 ^ h := Nat.pow_le_pow_right (by decide) h2
  have := count_ge_of_filled hu hf hl
  rw [show (6 : Nat) ^ 2 = 36 from rfl] at h36
  omega

#guard_axioms count_ge_of_filled
#guard_axioms height_le_one

end ProverAsm.Bus.X64.BTree

end
