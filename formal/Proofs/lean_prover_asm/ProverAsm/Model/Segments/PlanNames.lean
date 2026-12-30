module

public import ProverAsm.Model.Execute.PlanRel
public import ProverAsm.Model.Shim.AdviceCtx
public import ProverAsm.Model.End.StartFacts
import ProverAsm.Heavy

/-!
# The names and the number of a plan's streams

A run's streams have the names of its witness hints, also a name that the witness does not have. So a bound on the witness's names (`OnceFits.names`) does not cover them.

- `planNew_names`: each stream's name is a hint's.
- `planNew_streams`: there are no more streams than hints, so at most `NO_MARK`.
- `StartProgram.hintNames`: each hint's name has fewer than `2 ^ 32` bytes, as the input's area of names has.
- `streamNames_lt`: so has each name of the plan's streams, for the program that `start` makes from a valid input.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

public section

private theorem mem_modify {α : Type} {f : α → α} {l : List α} {i : Nat} {p : α} (h : p ∈ l.modify i f) : ∃ q ∈ l, p = q ∨ p = f q := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_modify] at hj
  cases hl : l[j]? with
  | none => rw [hl] at hj; simp at hj
  | some q =>
    refine ⟨q, List.mem_of_getElem? hl, ?_⟩
    rw [hl] at hj
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Option.map_eq_map, Option.map_some, Option.some.injEq] at hj
      exact .inr hj.symm
    · simp only [hij, ↓reduceIte, Option.map_eq_map, Option.map_some, Option.some.injEq] at hj
      exact .inl hj.symm

variable {P : String → Prop} {witness : List (String × List (List E))}

/-- A task's names are its hints'. -/
private theorem number_names : ∀ (l : List RHint) (st : List (String × Nat) × List Nat × Bool), (∀ p ∈ st.1, P p.1) →
    (∀ h ∈ l, ∀ n, h.streamName = some n → P n) → ∀ p ∈ (l.foldl numberStep st).1, P p.1
  | [], _, h, _ => h
  | x :: l, st, h, hl => by
    refine number_names l _ ?_ fun h hh ↦ hl h (List.mem_cons_of_mem _ hh)
    obtain ⟨names, ids, printing⟩ := st
    have h : ∀ p ∈ names, P p.1 := h
    unfold numberStep
    cases hx : x.streamName with
    | none => exact h
    | some n =>
      intro p hp
      obtain ⟨q, hq, e⟩ := mem_modify hp
      have hq' : P q.1 := by
        split at hq
        · exact h q hq
        · rcases List.mem_append.mp hq with hq | hq
          · exact h q hq
          · rw [List.mem_singleton] at hq
            subst hq
            exact hl x List.mem_cons_self n hx
      rcases e with rfl | rfl <;> exact hq'

/-- The renaming adds the task's names only, and a stream for each. -/
private theorem rename_names : ∀ (l : List (String × Nat)) (st : List String × List Stream × List Nat × List Nat),
    st.2.1.length = st.1.length ∧ (∀ n ∈ st.1, P n) → (∀ p ∈ l, P p.1) →
      (l.foldl (renameStep witness) st).2.1.length = (l.foldl (renameStep witness) st).1.length ∧ ∀ n ∈ (l.foldl (renameStep witness) st).1, P n
  | [], _, h, _ => h
  | p :: l, st, h, hl => by
    refine rename_names l _ ?_ fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨snames, streams, pops, global⟩ := st
    obtain ⟨name, n⟩ := p
    obtain ⟨h1, h2⟩ : streams.length = snames.length ∧ ∀ n ∈ snames, P n := h
    unfold renameStep
    dsimp only
    by_cases hlt : snames.findIdx (· == name) < snames.length
    · simp only [hlt, ↓reduceIte]
      exact ⟨h1, h2⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨by rw [List.length_append, List.length_append, h1]; rfl, fun m hm ↦ ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact h2 m hm
      · rw [List.mem_singleton] at hm
        subst hm
        exact hl _ List.mem_cons_self

private theorem renumber_names : ∀ (parts : List (List RHint)) (st : RenState), st.2.1.length = st.1.length ∧ (∀ n ∈ st.1, P n) →
    (∀ c ∈ parts, ∀ h ∈ c, ∀ n, h.streamName = some n → P n) →
      ((parts.map numberTask).foldl (renumberStep witness) st).2.1.length = ((parts.map numberTask).foldl (renumberStep witness) st).1.length ∧
        ∀ n ∈ ((parts.map numberTask).foldl (renumberStep witness) st).1, P n
  | [], _, h, _ => h
  | c :: parts, st, h, hl => by
    rw [List.map_cons, List.foldl_cons]
    refine renumber_names parts _ ?_ fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
    obtain ⟨snames, streams, pops, hintStreams, printing⟩ := st
    exact rename_names (numberTask c).1 (snames, streams, pops, []) h
      (number_names c ([], [], false) (fun _ h ↦ nomatch h) (hl c List.mem_cons_self))

/-- **Each stream of the plan has a hint's name**, and there is a name for each stream. -/
theorem planNew_names {cp : Compiled} (hcp : cp.Good) (hP : ∀ e ∈ cp.hints, ∀ h ∈ e.2, ∀ n, h.streamName = some n → P n) :
    (planNew cp witness).1.streams.size = (planNew cp witness).2.size ∧ ∀ n ∈ (planNew cp witness).2.toList, P n := by
  have hL := listStep_inv cp.prog.size cp.hints hcp.pcs hcp.pcLt
  unfold planNew
  generalize cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0) = F at hL
  obtain ⟨atPc, lists, k⟩ := F
  obtain ⟨-, hlists, -, -, -⟩ := hL
  dsimp only at hlists ⊢
  have h := renumber_names (P := P) (witness := witness) ((chunks lists).map fun run ↦ run.flatMap (·.1)) ([], [], [], [], false) ⟨rfl, fun _ h ↦ nomatch h⟩
    fun c hc h hh n hn ↦ by
      obtain ⟨run, hr, rfl⟩ := List.mem_map.mp hc
      obtain ⟨l, hl, hh⟩ := List.mem_flatMap.mp hh
      have hm : l ∈ lists := by rw [← flatten_chunks lists]; exact List.mem_flatten.mpr ⟨run, hr, hl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
      rw [hlists j] at hj
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hj
      exact hP e (List.mem_of_getElem? he) h hh n hn
  rw [List.map_map] at h
  exact ⟨by rw [List.size_toArray, List.size_toArray]; exact h.1, h.2⟩

/-- **There are no more streams than hints**, if no two streams have one name (`PlanRel.names`). -/
theorem planNew_streams {cp : Compiled} (hcp : cp.Good) (hn : (planNew cp witness).2.toList.Nodup) : (planNew cp witness).1.streams.size ≤ noMark := by
  obtain ⟨h1, h2⟩ := planNew_names (P := (· ∈ (cp.hints.flatMap (·.2)).filterMap RHint.streamName)) (witness := witness) hcp fun e he h hh n hs ↦
    List.mem_filterMap.mpr ⟨h, List.mem_flatMap.mpr ⟨e, he, hh⟩, hs⟩
  have h3 := (List.subperm_of_subset hn h2).length_le
  rw [h1, ← Array.length_toList]
  exact h3.trans ((List.length_filterMap_le _ _).trans hcp.count)

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.End

open LeanVM LeanVM.Prover ProverAsm.Statement
open ProverAsm.Model.Execute (RHint planNew Compiled)

public section

private theorem lookup_of_mem {β : Type} : ∀ {l : List (Nat × β)} {k : Nat} {v : β}, (l.map (·.1)).Nodup → (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, h => nomatch h
  | (k', v') :: l, k, v, hd, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with h | h
    · cases h
      rw [beq_self_eq_true]
    · have hne : k ≠ k' := fun e ↦ hd.1 (e ▸ List.mem_map.mpr ⟨(k, v), h, rfl⟩)
      rw [beq_false_of_ne hne]
      exact lookup_of_mem hd.2 h

private theorem mem_of_lookup' {β : Type} : ∀ {l : List (Nat × β)} {k : Nat} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k', v') :: l, k, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [beq_iff_eq.mp he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup' h)

/-- The stream that a hint of the statement pops. -/
private def popped : Exec.Hint → Option String
  | .witnessStack n _ _ | .witnessHeap n _ _ _ => some n
  | _ => none

private theorem popped_of {h : RHint} {n : String} (hn : h.streamName = some n) : ∃ h', h.toExec = some h' ∧ popped h' = some n := by
  cases h <;> cases hn <;> exact ⟨_, rfl, rfl⟩

/-- A hint's name is one of the input's names. -/
private theorem named {x : Input} {A : Areas} (he : Encodes x A) {pc : Nat} {l : List Exec.Hint} (hl : (pc, l) ∈ x.adv.hints) {h : Exec.Hint} (hh : h ∈ l)
    {n : String} (hn : popped h = some n) : ∃ i : Nat, A.names[i]? = some n := by
  obtain ⟨-, ⟨hs, hperm, -, hrec, -⟩, -⟩ := he
  have hm : (pc, l) ∈ hs := hperm.mem_iff.mpr (List.mem_filter.mpr ⟨hl, by
    cases l with
    | nil => cases hh
    | cons => rfl⟩)
  have hm' : (pc, h) ∈ hintList hs := List.mem_flatMap.mpr ⟨_, hm, List.mem_map.mpr ⟨h, hh, rfl⟩⟩
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm'
  obtain ⟨p, hp, -⟩ := hrec.2 j (hrec.1 ▸ hj) hj
  rw [e] at hp
  cases h with
  | witnessStack s b len => cases hn; obtain ⟨i, hi, -⟩ := hp; exact ⟨i, hi⟩
  | witnessHeap s p lo len => cases hn; obtain ⟨i, hi, -⟩ := hp; exact ⟨i, hi⟩
  | _ => cases hn

/-- **Each witness hint's name is short**: the input's area of names has fewer than `2 ^ 32` bytes. -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.hintNames {x : Input} {program : ProverAsm.Model.Shim.Program} (hv : ValidInput x)
    (h : ProverX64V3Clmul.Shim.StartProgram x program) :
    ∀ e ∈ program.decoded.hints, ∀ hd ∈ e.2, ∀ n, hd.streamName = some n → n.utf8ByteSize < 2 ^ 32 := by
  intro e he hd hh n hn
  obtain ⟨hgood, henc, -, -, hctx, -⟩ := h.context hv
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, hA, -, ⟨-, -, -, hNB, -⟩, -⟩ := h
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  have h1 := ProverAsm.Model.Hints.ctxOf_hints hC
  rw [hctx] at hC
  have h2 := ProverAsm.Model.Hints.ctxOf_hints hC
  have hlt : e.1 < 2 ^ x.prog.logSize := by rw [← henc.size]; exact hgood.pcLt e he
  have hd1 : (((program.decoded.compiled program.decoded.hints).advice program.decoded.witness).hints.map (·.1)).Nodup := by
    simp only [Compiled.advice, List.map_map, Function.comp_def]
    exact hgood.pcs
  have e1 := ProverAsm.Model.Hints.hintTable_getElem? (n := 2 ^ x.prog.logSize) (List.pairwise_map.mp hd1) e.1
  have e2 := ProverAsm.Model.Hints.hintTable_getElem? (n := 2 ^ x.prog.logSize) (List.pairwise_map.mp hv.2.2.2.1) e.1
  rw [← h1, ite_eq_left hlt, lookup_of_mem (v := e.2.filterMap RHint.toExec) hd1 (List.mem_map.mpr ⟨e, he, rfl⟩), Option.getD_some] at e1
  rw [← h2, ite_eq_left hlt, e1, Option.some.injEq] at e2
  obtain ⟨h', hx, hp⟩ := popped_of hn
  have hm : h' ∈ (x.adv.hints.lookup e.1).getD [] := by rw [← e2]; exact List.mem_filterMap.mpr ⟨hd, hh, hx⟩
  cases hl : x.adv.hints.lookup e.1 with
  | none => rw [hl] at hm; cases hm
  | some l =>
    rw [hl] at hm
    obtain ⟨i, hi⟩ := named hA (mem_of_lookup' hl) hm hp
    exact Nat.lt_of_le_of_lt (nameBytes_le hi) hNB.1

/-- **Each stream's name in the plan is short**, for the program that `start` makes from a valid input. -/
theorem streamNames_lt {x : Input} {program : ProverAsm.Model.Shim.Program} (hv : ValidInput x) (h : ProverX64V3Clmul.Shim.StartProgram x program) :
    ∀ n ∈ (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).2.toList, n.utf8ByteSize < 2 ^ 32 :=
  (ProverAsm.Model.Execute.planNew_names (h.context hv).1 (h.hintNames hv)).2

end

end ProverAsm.Model.End

#guard_axioms ProverAsm.Model.Execute.planNew_streams
#guard_axioms ProverAsm.Model.End.streamNames_lt
