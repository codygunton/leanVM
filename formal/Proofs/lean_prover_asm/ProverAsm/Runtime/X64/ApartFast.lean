module

public import ProverAsm.Runtime.X64.KeyTree
import ProverAsm.Heavy

/-!
# Pairwise apart, in one walk

`apartAll A B` compares each object of `A` with each of `A` and `B`. Two objects of one name may meet. `apartFast` has a
witness tree `W` of intervals in a chain, each with the name of the objects in it, `0` for those of `B`. Each object looks
up its interval once. `apartAll_of_fast`: it gives `apartAll`.
-/

namespace ProverAsm.Runtime.X64

@[expose] public section

/-- Objects: the number of the name, the start, the end. -/
abbrev NamedRange := Nat × Nat × Nat

/-- Each object of `A` is apart from each of `A` and `B`, or has its name. -/
def apartAll (A B : List NamedRange) : Bool :=
  A.all fun x ↦ (A ++ B).all fun y ↦ Nat.beq x.1 y.1 || Nat.ble x.2.2 y.2.1 || Nat.ble y.2.2 x.2.1

/-- The entry whose interval has `q`. -/
def KTree.at (T : KTree) (q : Nat) : Option (Nat × Nat × Nat) :=
  match T with
  | .tip => none
  | .node k i a l r => bif Nat.blt q k then l.at q else bif Nat.blt q a then some (k, i, a) else r.at q

/-- The object is in an interval with the name `i`. -/
def inHull (W : KTree) (i : Nat) (x : NamedRange) : Bool :=
  match W.at x.2.1 with
  | some e => Nat.beq e.2.1 i && Nat.ble x.2.2 e.2.2
  | none => false

def apartFast (W : KTree) (A B : List NamedRange) : Bool :=
  (W.chain 1 0 0).isSome && A.all (fun x ↦ Nat.blt 0 x.1 && inHull W x.1 x) && B.all (inHull W 0)

end

public section

private theorem at_mem {q : Nat} {e : Nat × Nat × Nat} : ∀ {T : KTree}, T.at q = some e → e.1 ≤ q ∧ e ∈ T.entries
  | .tip, h => by simp [KTree.at] at h
  | .node k i a l r, h => by
    unfold KTree.at at h
    unfold KTree.entries
    cases c : Nat.blt q k with
    | true =>
      rw [c] at h
      obtain ⟨h1, h2⟩ := at_mem h
      exact ⟨h1, List.mem_append_left _ h2⟩
    | false =>
      rw [c] at h
      cases c' : Nat.blt q a with
      | true =>
        rw [c'] at h
        obtain rfl := Option.some.inj h
        refine ⟨Nat.le_of_not_lt fun hc ↦ ?_, List.mem_append_right _ List.mem_cons_self⟩
        rw [Nat.blt_eq.mpr hc] at c
        cases c
      | false =>
        rw [c'] at h
        obtain ⟨h1, h2⟩ := at_mem h
        exact ⟨h1, List.mem_append_right _ (List.mem_cons_of_mem _ h2)⟩

private theorem hull {W : KTree} {i : Nat} {x : NamedRange} (h : inHull W i x = true) :
    ∃ e ∈ W.entries, e.2.1 = i ∧ e.1 ≤ x.2.1 ∧ x.2.2 ≤ e.2.2 := by
  unfold inHull at h
  split at h
  · next e he =>
    obtain ⟨h1, h2⟩ := at_mem he
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨e, h2, h.1, h1, h.2⟩
  · cases h

/-- **Pairwise apart, from the chain of intervals.** -/
theorem apartAll_of_fast {W : KTree} {A B : List NamedRange} (h : apartFast W A B = true) : apartAll A B = true := by
  simp only [apartFast, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hA⟩, hB⟩ := h
  refine List.all_eq_true.mpr fun x hx ↦ List.all_eq_true.mpr fun y hy ↦ ?_
  have hx := List.all_eq_true.mp hA x hx
  simp only [Bool.and_eq_true, Nat.blt_eq] at hx
  obtain ⟨e, he, e1, e2, e3⟩ := hull hx.2
  obtain ⟨f, hf, f1, f2, f3⟩ : ∃ f ∈ W.entries, (f.2.1 = y.1 ∨ f.2.1 = 0) ∧ f.1 ≤ y.2.1 ∧ y.2.2 ≤ f.2.2 := by
    rcases List.mem_append.mp hy with hy | hy
    · have := List.all_eq_true.mp hA y hy
      simp only [Bool.and_eq_true] at this
      obtain ⟨f, hf, f1, f2, f3⟩ := hull this.2
      exact ⟨f, hf, .inl f1, f2, f3⟩
    · obtain ⟨f, hf, f1, f2, f3⟩ := hull (List.all_eq_true.mp hB y hy)
      exact ⟨f, hf, .inr f1, f2, f3⟩
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]
  rcases Nat.lt_trichotomy e.1 f.1 with hlt | heq | hlt
  · have := KTree.chain_apart hc he hf hlt
    rw [Nat.div_one] at this
    exact .inl (.inr (by omega))
  · obtain ⟨⟨k, l⟩, hk⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨-, -, -, hp⟩ := KTree.chain_spec hk
    have hef : e = f := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      have hp := List.pairwise_iff_getElem.mp hp
      rcases Nat.lt_trichotomy i j with hij | rfl | hij
      · exact absurd (hp i j hi hj hij).1 (by omega)
      · rfl
      · exact absurd (hp j i hj hi hij).1 (by omega)
    subst hef
    rcases f1 with f1 | f1
    · exact .inl (.inl (e1.symm.trans f1))
    · omega
  · have := KTree.chain_apart hc hf he hlt
    rw [Nat.div_one] at this
    exact .inr (by omega)

end

#guard_axioms apartAll_of_fast

end ProverAsm.Runtime.X64
