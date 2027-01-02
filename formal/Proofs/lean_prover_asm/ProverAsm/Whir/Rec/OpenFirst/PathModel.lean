module

public import ProverAsm.Model.Merkle.Open.Path
public import ProverAsm.Commit.X64.Rows.DedupFacts
import ProverAsm.Heavy

/-!
# The openings of level 0: one level of the tree, as the code makes it

- `search_any`: a step of a binary search for a number that may not be there.
- `Ded`: the nodes' siblings dropped in place, `a` nodes read and `w` kept. `xor_two`: the code's test that two nodes are siblings.
- `sibToks`: the tokens of the first `i` nodes of a level.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open ProverAsm.Model.Merkle (dedupByKey)
open ProverAsm.Commit.X64.Rows (setAt)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- **The siblings dropped in place**: of the `n` numbers `F`, `a` are read and `w` kept, now `G`. -/
structure Ded (key : Nat → Nat) (n : Nat) (F G : Nat → Nat) (w a : Nat) : Prop where
  pos : 0 < w
  le : w ≤ a
  lt : a ≤ n
  kept : (List.range w).map G = dedupByKey key ((List.range a).map F)
  rest : ∀ j, a ≤ j → G j = F j

/-- The tokens that the first `i` of the nodes `ks` of a level give. -/
def sibToks (node : Nat → Digest256) (ks : List Nat) (i : Nat) : List (List UInt8) := ((ks.take i).filter fun x ↦ x ^^^ 1 ∉ ks).map fun x ↦ digestBytes (node (x ^^^ 1))

end

public section

theorem put_ne (F : Nat → Nat) {w j : Nat} (v : Nat) (h : j ≠ w) : setAt F w v j = F j := by
  unfold setAt
  exact ite_eq_right h

theorem put_self (F : Nat → Nat) (w v : Nat) : setAt F w v w = v := by
  unfold setAt
  exact ite_eq_left rfl

/-- **A step of a binary search** among `l` ascending numbers, for `x`, which may not be there. -/
theorem search_any {X : Nat → Nat} {l b s x : Nat} (mono : ∀ i j, i < j → j < l → X i < X j) (hs : 2 ≤ s) (hl : b + s ≤ l) (h : ∀ j < l, X j = x → b ≤ j ∧ j < b + s) :
    (if x < X (b + s / 2) then b else b + s / 2) + (s - s / 2) ≤ l ∧
      ∀ j < l, X j = x → (if x < X (b + s / 2) then b else b + s / 2) ≤ j ∧ j < (if x < X (b + s / 2) then b else b + s / 2) + (s - s / 2) := by
  split
  · rename_i hx
    refine ⟨by omega, fun j hj e ↦ ?_⟩
    have := h j hj e
    have : j < b + s / 2 := by
      refine Nat.lt_of_not_le fun hc ↦ ?_
      rcases Nat.lt_or_ge (b + s / 2) j with h1 | h1
      · have := mono _ _ h1 hj
        omega
      · obtain rfl : j = b + s / 2 := by omega
        omega
    omega
  · rename_i hx
    refine ⟨by omega, fun j hj e ↦ ?_⟩
    have := h j hj e
    have : b + s / 2 ≤ j := by
      refine Nat.le_of_not_lt fun hc ↦ ?_
      have := mono _ _ hc (by omega)
      omega
    omega

/-- **Two nodes are siblings, or one node**, where their bits differ in the lowest one at most. -/
theorem xor_two (a b : Nat) : a ^^^ b < 2 ↔ a >>> 1 = b >>> 1 := by
  have h : (a ^^^ b) >>> 1 = a >>> 1 ^^^ b >>> 1 := Nat.shiftRight_xor_distrib
  have h2 : a ^^^ b < 2 ↔ (a ^^^ b) >>> 1 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [h2, h]
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [e, Nat.xor_self]⟩
  have h3 : a >>> 1 ^^^ b >>> 1 ^^^ b >>> 1 = 0 ^^^ b >>> 1 := congrArg (· ^^^ b >>> 1) e
  rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h3

section
variable {key : Nat → Nat}

theorem dedup_cons (a b : Nat) (l : List Nat) : dedupByKey key (a :: b :: l) = if key a = key b then dedupByKey key (a :: l) else a :: dedupByKey key (b :: l) := by rw [dedupByKey]

theorem dedup_snoc (x : Nat) : ∀ l : List Nat, l ≠ [] →
    dedupByKey key (l ++ [x]) = (if key (l.getLastD 0) = key x then dedupByKey key l else dedupByKey key l ++ [x]) ∧ key ((dedupByKey key l).getLastD 0) = key (l.getLastD 0) ∧ dedupByKey key l ≠ []
  | [], h => absurd rfl h
  | [a], _ => by
    refine ⟨?_, by simp [dedupByKey], by simp [dedupByKey]⟩
    show dedupByKey key [a, x] = _
    rw [dedupByKey]
    simp [dedupByKey]
  | a :: b :: l, _ => by
    rw [show a :: b :: l ++ [x] = a :: b :: (l ++ [x]) from rfl, dedup_cons, dedup_cons]
    by_cases he : key a = key b
    · obtain ⟨h1, h2, h3⟩ := dedup_snoc x (a :: l) (List.cons_ne_nil _ _)
      have hk : key ((a :: l).getLastD 0) = key ((a :: b :: l).getLastD 0) := by
        cases l with
        | nil => simpa using he
        | cons c l => simp
      rw [hk] at h1 h2
      rw [ite_eq_left he, ite_eq_left he]
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := dedup_snoc x (b :: l) (List.cons_ne_nil _ _)
      have hk : (a :: b :: l).getLastD 0 = (b :: l).getLastD 0 := by simp
      rw [hk, ite_eq_right he, ite_eq_right he]
      refine ⟨?_, ?_, List.cons_ne_nil _ _⟩
      · rw [show b :: (l ++ [x]) = b :: l ++ [x] from rfl, h1]
        split <;> rfl
      · rw [← h2]
        cases hd : dedupByKey key (b :: l) with
        | nil => exact absurd hd h3
        | cons c d => simp
termination_by l => l.length

variable {n w a : Nat} {F G : Nat → Nat}

theorem range_last (G : Nat → Nat) (h : 0 < w) : ((List.range w).map G).getLastD 0 = G (w - 1) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp [List.range_succ]

theorem Ded.one (h : 0 < n) : Ded key n F F 1 1 := ⟨Nat.one_pos, Nat.le_refl _, h, by simp [dedupByKey], fun _ _ ↦ rfl⟩

theorem Ded.next (h : Ded key n F G w a) :
    dedupByKey key ((List.range (a + 1)).map F) = if key (G (w - 1)) = key (F a) then (List.range w).map G else (List.range w).map G ++ [F a] := by
  have h0 : 0 < a := Nat.lt_of_lt_of_le h.pos h.le
  obtain ⟨h1, h2, -⟩ := dedup_snoc (key := key) (F a) ((List.range a).map F) (by simp; omega)
  rw [← h.kept, range_last _ h.pos] at h2
  rw [List.range_succ, List.map_append, List.map_singleton, h1, ← h2, h.kept]

/-- The node that is read is the last one's sibling: it is dropped. -/
theorem Ded.skip (h : Ded key n F G w a) (ha : a < n) (e : key (G (w - 1)) = key (F a)) : Ded key n F G w (a + 1) :=
  ⟨h.pos, Nat.le_succ_of_le h.le, ha, by rw [h.next, ite_eq_left e], fun j hj ↦ h.rest j (by omega)⟩

/-- It is another one's child: it goes to the next place. -/
theorem Ded.push (h : Ded key n F G w a) (ha : a < n) (e : key (G (w - 1)) ≠ key (F a)) : Ded key n F (setAt G w (F a)) (w + 1) (a + 1) := by
  have hl := h.le
  refine ⟨Nat.succ_pos _, by omega, ha, ?_, fun j hj ↦ ?_⟩
  · rw [h.next, ite_eq_right e, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · exact List.map_congr_left fun j hj ↦ put_ne _ _ (by have := List.mem_range.mp hj; omega)
    · simp [setAt]
  · rw [put_ne _ _ (by omega)]
    exact h.rest j (by omega)

/-- The same where no node is dropped yet: it is at its place. -/
theorem Ded.scan (h : Ded key n F G a a) (ha : a < n) (e : key (G (a - 1)) ≠ key (F a)) : Ded key n F G (a + 1) (a + 1) := by
  refine ⟨Nat.succ_pos _, Nat.le_refl _, ha, ?_, fun j hj ↦ h.rest j (by omega)⟩
  rw [h.next, ite_eq_right e, List.range_succ, List.map_append, List.map_singleton, h.rest a (Nat.le_refl _)]

end

theorem sibToks_zero (node : Nat → Digest256) (ks : List Nat) : sibToks node ks 0 = [] := rfl

theorem sibToks_succ (node : Nat → Digest256) (ks : List Nat) {i : Nat} (hi : i < ks.length) :
    sibToks node ks (i + 1) = sibToks node ks i ++ if ks[i] ^^^ 1 ∈ ks then [] else [digestBytes (node (ks[i] ^^^ 1))] := by
  unfold sibToks
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.map_append]
  by_cases h : ks[i] ^^^ 1 ∈ ks <;> simp [h]

theorem sibToks_all (node : Nat → Digest256) (ks : List Nat) : sibToks node ks ks.length = (ks.filter fun x ↦ x ^^^ 1 ∉ ks).map fun x ↦ digestBytes (node (x ^^^ 1)) := by
  unfold sibToks
  rw [List.take_length]

end

end ProverAsm.Whir.Rec.OpenFirst
