module

public import ProverAsm.Runtime.Order
import ProverAsm.Heavy

/-!
# A list of positions that follows a `next` function

A claim that calls a sink on several blocks is at one position after the other: its own code before a block, the
boundaries of the call, its own code before the next block. The segments of the claim are a list of such positions.

- `Path nx l z`: each position of `l` is followed by the one that `nx` gives, and the last one by `z`.
- `Path.get` reads it at an index.
- `Path.append`, `Path.range`, `Path.blocks` build it, for a run of indices and for one list for each block.
-/

namespace ProverAsm.Runtime

@[expose] public section

variable {α : Type} {nx : α → Option α}

/-- Each element of `l` is followed by the one that `nx` gives, and the last one by `z`. -/
def Path (nx : α → Option α) : List α → Option α → Prop
  | [], _ => True
  | x :: l, z => nx x = l.head?.or z ∧ Path nx l z

theorem Path.append {l l' : List α} {z : Option α} (h : Path nx l (l'.head?.or z)) (h' : Path nx l' z) :
    Path nx (l ++ l') z := by
  induction l with
  | nil => exact h'
  | cons x l ih =>
    refine ⟨?_, ih h.2⟩
    show nx x = (l ++ l').head?.or z
    rw [List.head?_append, Option.or_assoc]
    exact h.1

/-- **The element at the next index.** -/
theorem Path.get {l : List α} {z : Option α} (h : Path nx l z) {e : Nat} {p : α} (hp : l[e]? = some p) :
    nx p = l[e + 1]?.or z := by
  induction l generalizing e with
  | nil => simp at hp
  | cons x l ih =>
    cases e with
    | zero =>
      obtain rfl : x = p := Option.some.inj hp
      rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]
      exact h.1
    | succ e =>
      rw [List.getElem?_cons_succ] at hp ⊢
      exact ih h.2 hp

/-- The positions `g s`, ..., `g (s + n - 1)`. -/
theorem Path.range (g : Nat → α) {z : Option α} : ∀ (n s : Nat),
    (∀ k, s ≤ k → k < s + n → nx (g k) = if k + 1 < s + n then some (g (k + 1)) else z) →
      Path nx ((List.range' s n).map g) z
  | 0, _, _ => trivial
  | n + 1, s, h => by
    rw [List.range'_succ, List.map_cons]
    refine ⟨?_, Path.range g n (s + 1) fun k h1 h2 ↦ ?_⟩
    · rw [h s (Nat.le_refl s) (by omega)]
      cases n with
      | zero =>
        rw [ite_eq_right (by omega)]
        rfl
      | succ n =>
        rw [ite_eq_left (by omega), List.range'_succ, List.map_cons]
        rfl
    · rw [h k (by omega) (by omega)]
      exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The first position of such a run. -/
theorem range_head (g : Nat → α) {n s : Nat} (hn : 0 < n) : ((List.range' s n).map g).head? = some (g s) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n =>
    rw [List.range'_succ]
    rfl

/-- **One list for each block**: block `i` starts at `h i` and leads to `h (i + 1)`. -/
theorem Path.blocks (B : Nat → List α) (h : Nat → α) : ∀ (n s : Nat),
    (∀ i, s ≤ i → i < s + n → (B i).head? = some (h i) ∧ Path nx (B i) (some (h (i + 1)))) →
      Path nx ((List.range' s n).flatMap B) (some (h (s + n))) ∧
        (((List.range' s n).flatMap B).head?.or (some (h (s + n)))) = some (h s)
  | 0, _, _ => ⟨trivial, rfl⟩
  | n + 1, s, hB => by
    obtain ⟨h1, h2⟩ := Path.blocks B h n (s + 1) fun i hi hi' ↦ hB i (by omega) (by omega)
    obtain ⟨h3, h4⟩ := hB s (Nat.le_refl s) (by omega)
    have e : s + 1 + n = s + (n + 1) := by omega
    rw [e] at h1 h2
    rw [List.range'_succ, List.flatMap_cons]
    refine ⟨Path.append (by rw [h2]; exact h4) h1, ?_⟩
    rw [List.head?_append, h3]
    rfl

end

#guard_axioms Path.append
#guard_axioms Path.get
#guard_axioms Path.range
#guard_axioms range_head
#guard_axioms Path.blocks

end ProverAsm.Runtime
