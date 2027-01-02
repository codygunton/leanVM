module

public import ProverAsm.Model.Table.Form

/-!
# The sizes of `Form::new`

Of a form on `n` columns whose products read columns below `n`: each group takes a column that no later group meets, so there are at most `n` groups (`groups_le`), and a term reads a column below `n` (`used_lt`).
-/

namespace ProverAsm.Model.Table

open LeanVM.Parameters

/-- Both ends of every edge are below `n`. -/
@[expose] public def EndsLt (n : Nat) (es : List (Nat × Nat × E)) : Prop := ∀ e ∈ es, e.1 < n ∧ e.2.1 < n

theorem addEdge_ends {n : Nat} {a b : Nat} {q : E} (ha : a < n) (hb : b < n) : ∀ es, EndsLt n es → EndsLt n (addEdge es (a, b, q))
  | [], _ => fun e he ↦ by rw [List.mem_singleton.mp he]; exact ⟨ha, hb⟩
  | e :: es, h => by
    unfold addEdge
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h e (.head _)
      · exact h x (.tail _ hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h x (.head _)
      · exact addEdge_ends ha hb es (fun y hy ↦ h y (.tail _ hy)) x hx

theorem edgesOf_ends {n : Nat} {ps : List (Nat × Nat × E)} (h : EndsLt n ps) : EndsLt n (edgesOf ps) := by
  have key : ∀ (ps es : List (Nat × Nat × E)), EndsLt n ps → EndsLt n es → EndsLt n (ps.foldl (fun es (a, b, q) ↦ addEdge es (min a b, max a b, q)) es) := by
    intro ps
    induction ps with
    | nil => exact fun _ _ h ↦ h
    | cons p ps ih =>
      intro es hp he
      obtain ⟨h1, h2⟩ := hp p (.head _)
      exact ih _ (fun x hx ↦ hp x (.tail _ hx)) (addEdge_ends (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) h1) (Nat.max_lt.mpr ⟨h1, h2⟩) _ he)
  intro e he
  exact key ps [] h (fun _ h ↦ absurd h List.not_mem_nil) e (List.mem_filter.mp he).1

theorem argmaxLast_spec (d : Nat → Nat) : ∀ n, 0 < n → argmaxLast d n < n ∧ ∀ c < n, d c ≤ d (argmaxLast d n)
  | 0, h => absurd h (Nat.lt_irrefl _)
  | n + 1, _ => by
    have e : argmaxLast d (n + 1) = if d (argmaxLast d n) ≤ d n then n else argmaxLast d n := by
      unfold argmaxLast
      rw [List.range_succ, List.foldl_append]
      rfl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [e]
      have h0 : argmaxLast d 0 = 0 := rfl
      rw [h0]
      refine ⟨by split <;> omega, fun c hc ↦ ?_⟩
      obtain rfl : c = 0 := by omega
      split <;> exact Nat.le_refl _
    obtain ⟨h1, h2⟩ := argmaxLast_spec d n hn
    rw [e]
    split <;> rename_i h
    · refine ⟨Nat.lt_succ_self _, fun c hc ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · exact Nat.le_trans (h2 c hc) h
      · exact Nat.le_refl _
    · refine ⟨Nat.lt_succ_of_lt h1, fun c hc ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · exact h2 c hc
      · omega

theorem degrees_fold (c : Nat) : ∀ (es : List (Nat × Nat × E)) (d : Nat → Nat), 0 < es.foldl (fun d (a, b, _) ↦ fun c ↦ d c + (if c = a then 1 else 0) + (if c = b ∧ a ≠ b then 1 else 0)) d c ↔ 0 < d c ∨ ∃ e ∈ es, meets c e = true
  | [], d => by simp
  | (a, b, q) :: es, d => by
    rw [List.foldl_cons, degrees_fold c es]
    simp only [List.mem_cons, exists_eq_or_imp, meets, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h1 : c = a <;> by_cases h2 : c = b <;> grind

theorem degrees_pos {c : Nat} {es : List (Nat × Nat × E)} : 0 < degrees es c ↔ ∃ e ∈ es, meets c e = true := by
  unfold degrees
  rw [degrees_fold]
  simp

/-- While edges remain, the column of the greatest degree is below `n` and meets one. -/
theorem left_meets {n : Nat} {es : List (Nat × Nat × E)} (h : EndsLt n es) (h0 : es ≠ []) : argmaxLast (degrees es) n < n ∧ ∃ e ∈ es, meets (argmaxLast (degrees es) n) e = true := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h0
  have h1 := (h e he).1
  obtain ⟨a1, a2⟩ := argmaxLast_spec (degrees es) n (by omega)
  refine ⟨a1, degrees_pos.mp (Nat.lt_of_lt_of_le (degrees_pos.mpr ⟨e, he, ?_⟩) (a2 _ h1))⟩
  simp [meets]

/-- The groups are at most the columns that an edge meets. -/
theorem groupLoop_len {n : Nat} : ∀ (fuel : Nat) (es : List (Nat × Nat × E)), EndsLt n es → (groupLoop n fuel es).length ≤ ((List.range n).filter fun c ↦ es.any (meets c)).length
  | 0, _, _ => Nat.zero_le _
  | fuel + 1, es, h => by
    unfold groupLoop
    split
    · exact Nat.zero_le _
    rename_i h0
    obtain ⟨h1, e, he, h2⟩ := left_meets h (fun e ↦ h0 (by rw [e]; rfl))
    generalize argmaxLast (degrees es) n = left at *
    simp only [List.length_cons]
    refine Nat.lt_of_le_of_lt (groupLoop_len fuel _ fun x hx ↦ h x (List.mem_filter.mp hx).1) ?_
    have hsub : ((List.range n).filter fun c ↦ (es.filter fun e ↦ !meets left e).any (meets c)).length ≤ (((List.range n).filter fun c ↦ es.any (meets c)).erase left).length := by
      rw [List.Nodup.erase_eq_filter (List.nodup_range.filter _), List.filter_filter, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun c _ hc ↦ ?_
      obtain ⟨x, hx, hm⟩ := List.any_eq_true.mp hc
      obtain ⟨hx, hl⟩ := List.mem_filter.mp hx
      rw [Bool.and_eq_true]
      refine ⟨?_, List.any_eq_true.mpr ⟨x, hx, hm⟩⟩
      rw [bne_iff_ne]
      rintro rfl
      simp [hm] at hl
    have hm : left ∈ (List.range n).filter fun c ↦ es.any (meets c) := List.mem_filter.mpr ⟨List.mem_range.mpr h1, List.any_eq_true.mpr ⟨e, he, h2⟩⟩
    have := hsub
    rw [List.length_erase_of_mem hm] at this
    have := List.length_pos_of_mem hm
    omega

theorem groupLoop_ends {n : Nat} : ∀ (fuel : Nat) (es : List (Nat × Nat × E)), EndsLt n es → ∀ g ∈ groupLoop n fuel es, g.1 < n ∧ ∀ t ∈ g.2, t.1 < n
  | 0, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | fuel + 1, es, h => by
    unfold groupLoop
    split
    · exact fun _ h ↦ absurd h List.not_mem_nil
    rename_i h0
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨(left_meets h (fun e ↦ h0 (by rw [e]; rfl))).1, fun t ht ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      have := h e (List.mem_filter.mp he).1
      show partner _ e < n
      unfold partner
      split
      · exact this.2
      · exact this.1
    · exact groupLoop_ends fuel _ (fun x hx ↦ h x (List.mem_filter.mp hx).1) g hg

theorem mem_dedup : ∀ {l : List Nat} {x : Nat}, x ∈ dedupSorted l → x ∈ l
  | [], _, h => h
  | [_], _, h => h
  | a :: b :: rest, x, h => by
    unfold dedupSorted at h
    split at h
    · exact .tail _ (mem_dedup h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (mem_dedup h)

/-- **At most as many groups as columns.** -/
public theorem groups_le {f : BusForm} (h : EndsLt f.coeffs.length f.prods) : (Summand.new f).groups.length ≤ f.coeffs.length := by
  refine Nat.le_trans (groupLoop_len _ _ (edgesOf_ends h)) ?_
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

/-- **Every column that a term reads is below the number of columns.** -/
public theorem used_lt {f : BusForm} (h : EndsLt f.coeffs.length f.prods) : ∀ c ∈ (Summand.new f).used, c < f.coeffs.length := by
  intro c hc
  have hc := List.mem_mergeSort.mp (mem_dedup hc)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have := List.mem_zipIdx (List.mem_filter.mp hx).1
    simp only at this ⊢
    omega
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hc
    obtain ⟨h1, h2⟩ := groupLoop_ends _ _ (edgesOf_ends h) g hg
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact h2 t ht

end ProverAsm.Model.Table
