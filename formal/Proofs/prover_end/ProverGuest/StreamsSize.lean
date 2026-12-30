module

public import ProverGuest.PopsSize
public import ProverX64V3Clmul.Shim.SpelledOf
public import Spec.Guest.Prover
import ProverAsm.Heavy

/-!
# The counts of the witness streams from the size of the pushes

`streamsCount_group`: pushes of total size (`popsSize`) below `2 ^ 31` give streams within the counts of the C input (`StreamsCount`). `popsSize_same`: the size is the same for two lists that agree stream by stream.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM.Guest.Core LeanVM.Guest.Memory ProverX64V3Clmul.Shim ProverAsm.Statement

/-- The pushes to the stream `n`. -/
def ofName (ps : List Pop) (n : String) : List Pop := ps.filter (·.1 == n)

/-- The names of `ns`, each once, take each push at most once. -/
theorem sum_names_le (f : Pop → Nat) (ns : List String) (hn : ns.Nodup) : ∀ ps : List Pop, (ns.map fun n ↦ ((ofName ps n).map f).sum).sum ≤ (ps.map f).sum
  | [] => by
    have h : ∀ l : List String, (l.map fun n ↦ ((ofName [] n).map f).sum).sum = 0 := fun l ↦ by
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [h]
    exact Nat.zero_le _
  | p :: ps => by
    have key : ∀ l : List String, l.Nodup → (l.map fun n ↦ ((ofName (p :: ps) n).map f).sum).sum ≤ (l.map fun n ↦ ((ofName ps n).map f).sum).sum + (if p.1 ∈ l then f p else 0) := fun l hl ↦ by
      induction l with
      | nil => exact Nat.zero_le _
      | cons n l ih =>
        obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
        have ih := ih h2
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        by_cases h : p.1 = n
        · subst h
          have e : ofName (p :: ps) p.1 = p :: ofName ps p.1 := by simp [ofName]
          rw [e, List.map_cons, List.sum_cons, ite_eq_left List.mem_cons_self]
          rw [ite_eq_right h1] at ih
          omega
        · have e : ofName (p :: ps) n = ofName ps n := by simp [ofName, h]
          have e2 : (if p.1 ∈ n :: l then f p else 0) = if p.1 ∈ l then f p else 0 := by simp [h]
          rw [e, e2]
          omega
    have h := sum_names_le f ns hn ps
    have h' := key ns hn
    rw [List.map_cons, List.sum_cons]
    split at h' <;> omega

/-- The streams' names, in the order of their first push. -/
def namesOf (ps : List Pop) : List String := ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) []

theorem namesOf_spec : ∀ (ps : List Pop) (ns : List String), ns.Nodup → let r := ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) ns
    r.Nodup ∧ ∀ n ∈ r, n ∈ ns ∨ ∃ p ∈ ps, p.1 = n
  | [], _, h => ⟨h, fun _ h ↦ .inl h⟩
  | p :: ps, ns, h => by
    rw [List.foldl_cons]
    by_cases hc : ns.contains p.1 = true
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2⟩ := namesOf_spec ps ns h
      exact ⟨h1, fun n hn ↦ (h2 n hn).imp_right fun ⟨q, hq, e⟩ ↦ ⟨q, List.mem_cons_of_mem _ hq, e⟩⟩
    · rw [ite_eq_right hc]
      obtain ⟨h1, h2⟩ := namesOf_spec ps (ns ++ [p.1]) (List.nodup_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb e ↦ hc (by
        rw [List.mem_singleton.1 hb] at e
        exact List.contains_iff_mem.2 (e ▸ ha))⟩)
      refine ⟨h1, fun n hn ↦ (h2 n hn).elim (fun hn ↦ ?_) fun ⟨q, hq, e⟩ ↦ .inr ⟨q, List.mem_cons_of_mem _ hq, e⟩⟩
      rcases List.mem_append.1 hn with hn | hn
      · exact .inl hn
      · exact .inr ⟨p, List.mem_cons_self, (List.mem_singleton.1 hn).symm⟩

theorem group_eq (ps : List Pop) : LeanVM.Guest.Prover.group ps = (namesOf ps).map fun n ↦ (n, (ofName ps n).map (·.2)) := rfl

public theorem sum_map_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (sum_map_le fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-- A push to a stream that has one. -/
theorem name_size_le {ps : List Pop} {n : String} (h : ∃ p ∈ ps, p.1 = n) : 1 + n.utf8ByteSize ≤ popsSize (ofName ps n) := by
  obtain ⟨p, hp, rfl⟩ := h
  have hm : p ∈ ofName ps p.1 := List.mem_filter.2 ⟨hp, by simp⟩
  have : popSize p ≤ popsSize (ofName ps p.1) := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hm)
  unfold popSize at this
  omega

theorem name_bytes : ∀ ns : List String, (nameBytes ns).length = (ns.map (·.utf8ByteSize)).sum
  | [] => rfl
  | n :: ns => by
    have h : nameBytes (n :: ns) = n.toUTF8.toList ++ nameBytes ns := rfl
    rw [h, List.length_append, name_bytes ns, ProverAsm.Model.Shim.length_toUTF8_toList]
    rfl

public section

/-- **Pushes below `2 ^ 31` in size make streams within the counts of a C input.** -/
theorem streamsCount_group {ps : List Pop} (h : popsSize ps < 2 ^ 31) : StreamsCount (LeanVM.Guest.Prover.group ps) := by
  obtain ⟨hn, hm⟩ := namesOf_spec ps [] .nil
  have hS : ((namesOf ps).map fun n ↦ popsSize (ofName ps n)).sum ≤ popsSize ps := sum_names_le popSize (namesOf ps) hn ps
  have le : ∀ f : String → Nat, (∀ n ∈ namesOf ps, f n ≤ popsSize (ofName ps n)) → ((namesOf ps).map f).sum < 2 ^ 31 := fun f hf ↦
    Nat.lt_of_le_of_lt (Nat.le_trans (sum_map_le hf) hS) h
  have hname : ∀ n ∈ namesOf ps, 1 + n.utf8ByteSize ≤ popsSize (ofName ps n) := fun n hn ↦ name_size_le ((hm n hn).resolve_left List.not_mem_nil)
  rw [group_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := le (fun _ ↦ 1) fun n hn ↦ by have := hname n hn; omega
    have e : ∀ l : List String, (l.map fun _ ↦ 1).sum = l.length := fun l ↦ by
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]
    rw [e] at this
    rw [List.length_map]
    exact this
  · have := le (·.utf8ByteSize) fun n hn ↦ by have := hname n hn; omega
    rw [List.map_map, name_bytes, List.map_map]
    exact this
  · refine Nat.lt_trans ?_ (show 2 ^ 31 < 2 ^ 32 by decide)
    rw [List.length_flatMap, List.map_map]
    refine le (fun n ↦ (((ofName ps n).map (·.2)).map List.length).length) fun n _ ↦ ?_
    rw [List.length_map, List.length_map, popsSize]
    have h1 : ∀ l : List Pop, l.length ≤ (l.map popSize).sum := fun l ↦ by
      induction l with
      | nil => exact Nat.le_refl _
      | cons p l ih =>
        rw [List.length_cons, List.map_cons, List.sum_cons]
        unfold popSize at ih ⊢
        omega
    exact h1 _
  · refine Nat.lt_trans ?_ (show 2 ^ 31 < 2 ^ 32 by decide)
    rw [List.length_flatMap, List.map_map]
    refine le (fun n ↦ ((ofName ps n).map (·.2)).flatten.length) fun n _ ↦ ?_
    rw [List.length_flatten, List.map_map]
    exact sum_map_le fun p _ ↦ by
      show p.2.length ≤ popSize p
      unfold popSize
      omega

/-- **Two lists that agree stream by stream have one size.** -/
theorem popsSize_same {a b : List Pop} (h : SameStreams a b) : popsSize a = popsSize b := by
  classical
  have hp : a.Perm b := List.perm_iff_count.2 fun p ↦ by
    have e : ∀ l : List Pop, l.count p = (l.filter (·.1 == p.1)).count p := fun l ↦ (List.count_filter (by simp)).symm
    rw [e a, e b, h p.1]
  exact (hp.map popSize).sum_eq

end

end ProverGuest

#guard_axioms ProverGuest.streamsCount_group
#guard_axioms ProverGuest.popsSize_same
