module

public import ProverAsm.Model.Execute.PlanRel
public import ProverAsm.Model.Execute.Interp
public import Spec.Prover.Execute
import all ProverAsm.Model.Execute.PlanRel
import ProverAsm.Heavy

/-!
# A marked list of hints pops a witness stream

- `popsHint`: whether a hint pops a stream;
- `planNew_mark`: a marked list has a hint that pops a stream;
- **`mark_pops`**: at a marked `pc` the statement's hints pop a stream. The deployed executor may run a loop as segments only at such a `pc`.
-/

namespace ProverAsm.Model

open LeanVM.Prover

/-- Whether a hint pops a witness stream. -/
@[expose] public def popsHint : Exec.Hint → Bool
  | .witnessStack .. | .witnessHeap .. => true
  | _ => false

end ProverAsm.Model

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

/-! ## The numbers of the hints that pop nothing -/

/-- Each hint of `hs` that pops no stream has the number `noMark` in `ids`. -/
private def Unmarked (hs : List RHint) (ids : List Nat) : Prop :=
  ids.length = hs.length ∧ ∀ (k : Nat) (h : RHint) (i : Nat), hs[k]? = some h → ids[k]? = some i → h.streamName = none → i = noMark

private theorem Unmarked.append {hs hs' : List RHint} {ids ids' : List Nat} (h : Unmarked hs ids) (h' : Unmarked hs' ids') : Unmarked (hs ++ hs') (ids ++ ids') := by
  refine ⟨by rw [List.length_append, List.length_append, h.1, h'.1], fun k x i h1 h2 h3 ↦ ?_⟩
  rcases Nat.lt_or_ge k hs.length with hk | hk
  · rw [List.getElem?_append_left hk] at h1
    rw [List.getElem?_append_left (by rw [h.1]; exact hk)] at h2
    exact h.2 k x i h1 h2 h3
  · rw [List.getElem?_append_right hk] at h1
    rw [List.getElem?_append_right (by rw [h.1]; exact hk), h.1] at h2
    exact h'.2 _ x i h1 h2 h3

private theorem Unmarked.map {hs : List RHint} {ids : List Nat} (h : Unmarked hs ids) {f : Nat → Nat} (hf : f noMark = noMark) : Unmarked hs (ids.map f) := by
  refine ⟨by rw [List.length_map, h.1], fun k x i h1 h2 h3 ↦ ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨j, hj, rfl⟩ := h2
  rw [h.2 k x j h1 hj h3, hf]

private theorem unmarked_one {h : RHint} {i : Nat} (hi : h.streamName = none → i = noMark) : Unmarked [h] [i] := by
  refine ⟨rfl, fun k x j h1 h2 h3 ↦ ?_⟩
  rcases k with _ | k
  · cases h1; cases h2; exact hi h3
  · simp at h1

private theorem numberTask_unmarked (hs : List RHint) : Unmarked hs (numberTask hs).2.1 := by
  suffices ∀ (l pre : List RHint) (st : List (String × Nat) × List Nat × Bool), Unmarked pre st.2.1 → Unmarked (pre ++ l) (l.foldl numberStep st).2.1 by
    exact this hs [] ([], [], false) ⟨rfl, fun k h i h1 ↦ by simp at h1⟩
  intro l
  induction l with
  | nil => intro pre st h; simpa using h
  | cons a l ih =>
    intro pre st h
    rw [List.foldl_cons, show pre ++ a :: l = (pre ++ [a]) ++ l by simp]
    refine ih _ _ ?_
    obtain ⟨names, ids, pr⟩ := st
    unfold numberStep
    dsimp only
    cases hn : a.streamName with
    | some n => exact h.append (unmarked_one fun h ↦ by rw [hn] at h; cases h)
    | none => exact h.append (unmarked_one fun _ ↦ rfl)

private theorem renumberStep_unmarked (witness : List (String × List (List E))) {pre c : List RHint} {st : RenState} (h : Unmarked pre st.2.2.2.1) :
    Unmarked (pre ++ c) (renumberStep witness st (numberTask c)).2.2.2.1 := by
  obtain ⟨snames, streams, pops, hintStreams, printing⟩ := st
  have hc := numberTask_unmarked c
  generalize numberTask c = part at hc ⊢
  obtain ⟨names, ids, p⟩ := part
  unfold renumberStep
  dsimp only
  generalize names.foldl (renameStep witness) (snames, streams, pops, []) = R
  obtain ⟨r1, r2, r3, global⟩ := R
  dsimp only at h hc ⊢
  exact h.append (hc.map (f := fun s ↦ if s = noMark then s else global.getD s 0) (ite_eq_left rfl))

private theorem renumber_unmarked (witness : List (String × List (List E))) (runs : List (List RHint)) :
    Unmarked runs.flatten ((runs.map numberTask).foldl (renumberStep witness) ([], [], [], [], false)).2.2.2.1 := by
  suffices ∀ (rs : List (List RHint)) (pre : List RHint) (st : RenState), Unmarked pre st.2.2.2.1 → Unmarked (pre ++ rs.flatten) ((rs.map numberTask).foldl (renumberStep witness) st).2.2.2.1 by
    simpa using this runs [] ([], [], [], [], false) ⟨rfl, fun k h i h1 ↦ by simp at h1⟩
  intro rs
  induction rs with
  | nil => intro pre st h; simpa using h
  | cons c rs ih =>
    intro pre st h
    rw [List.map_cons, List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact ih _ _ (renumberStep_unmarked witness h)

/-- **A marked list has a hint that pops a stream**, and its `pc` is in the program. -/
public theorem planNew_mark {cp : Compiled} (hcp : cp.Good) (witness : List (String × List (List E))) {pc s : Nat} {l : HintList} (hl : (planNew cp witness).1.lists pc = some l) (hs : l.mark = some s) :
    pc < cp.prog.size ∧ ∃ x ∈ l.hints, x.1.streamName.isSome = true := by
  have hL := listStep_inv cp.prog.size cp.hints hcp.pcs hcp.pcLt
  unfold planNew at hl
  generalize cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0) = F at hL hl
  obtain ⟨atPc, lists, k⟩ := F
  obtain ⟨hlen, hlists, -, -, -⟩ := hL
  dsimp only at hlen hlists hl
  have hM : Unmarked (cp.hints.flatMap (·.2)) (((chunks lists).map fun run ↦ numberTask (run.flatMap (·.1))).foldl (renumberStep witness) ([], [], [], [], false)).2.2.2.1 := by
    have hfirsts : lists.map (·.1) = cp.hints.map (·.2) := by
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_map, List.getElem?_map, hlists j]
      cases cp.hints[j]? <;> rfl
    have hruns : ((chunks lists).map fun run ↦ run.flatMap (·.1)).flatten = cp.hints.flatMap (·.2) := by
      rw [flatten_map_flatMap, flatten_chunks, List.flatMap_def, hfirsts, ← List.flatMap_def]
    have := renumber_unmarked witness ((chunks lists).map fun run ↦ run.flatMap (·.1))
    rw [hruns, List.map_map] at this
    exact this
  generalize ((chunks lists).map fun run ↦ numberTask (run.flatMap (·.1))).foldl (renumberStep witness) ([], [], [], [], false) = R at hM hl
  obtain ⟨snames, streams, pops, hintStreams, printing⟩ := R
  dsimp only at hM hl
  split at hl
  swap
  · cases hl
  rename_i j hj
  refine ⟨hlen ▸ lt_of_getElem?_eq_some hj, ?_⟩
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hl
  rw [hlists] at hy
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hy
  dsimp only at hs ⊢
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true, bne_iff_ne] at hp
  obtain ⟨kk, hkk⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hs)
  have hk : kk < e.2.length := by
    have := lt_of_getElem?_eq_some hkk
    rw [List.length_take] at this
    omega
  have hH := getElem?_flatMap_firstOf cp.hints j e he kk
  rw [ite_eq_left hk] at hH
  refine ⟨(e.2[kk], s), List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hk, hkk⟩), ?_⟩
  rw [List.getElem?_take_of_lt hk, List.getElem?_drop] at hkk
  by_contra hno
  exact hp.1.1 (hM.2 _ _ _ (hH.trans (List.getElem?_eq_getElem hk)) hkk (by simpa using hno))

private theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons h1 _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h2⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩

/-- **At a marked `pc` the statement's hints pop a stream.** -/
public theorem mark_pops {cp : Compiled} (hcp : cp.Good) {witness : List (String × List (List E))} {names : Array String} {C : Exec.Ctx} (hP : PlanRel names (planNew cp witness).1 C) {pc : Nat}
    (h : (interpMark (planNew cp witness).1 pc).isSome = true) : ∃ h ∈ C.hints[pc]?.getD [], popsHint h = true := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨l, hl, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨hpc, x, hx, hn⟩ := planNew_mark hcp witness hl hs
  have hx' : x ∈ (planNew cp witness).1.hintsAt pc := by
    unfold Plan.hintsAt
    rw [hl]
    exact hx
  obtain ⟨h', hh', hr⟩ := forall₂_mem (hP.hints pc hpc) hx'
  refine ⟨h', hh', ?_⟩
  generalize x.1 = a at hn hr
  cases hr <;> first | rfl | cases hn

end ProverAsm.Model.Execute

#guard_axioms ProverAsm.Model.Execute.planNew_mark
#guard_axioms ProverAsm.Model.Execute.mark_pops
