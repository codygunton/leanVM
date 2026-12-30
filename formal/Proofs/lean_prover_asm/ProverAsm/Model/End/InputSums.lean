module

public import ProverAsm.Model.Segments.PlanNames
import all ProverAsm.Model.Segments.PlanNames
import ProverAsm.Heavy

/-!
# How much of the input a program has

`InputSums program`: the sizes of the lists of `program`, summed. `StartProgram.sums`: `start`'s program on a valid input has them, as each area of the input has fewer than `2 ^ 32`
elements. No premise on the input beyond `ValidInput`.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Prover ProverAsm.Statement
open ProverAsm.Model.Execute (RHint planNew Compiled noMark)

@[expose] public section

/-- The number of `AllocArm`'s sizes. -/
def armLen : RHint → Nat
  | .allocArm _ _ sizes => sizes.length
  | _ => 0

/-- **The sizes of the program's lists**, summed. -/
structure InputSums (program : ProverAsm.Model.Shim.Program) : Prop where
  size : (program.decoded.compiled program.decoded.hints).prog.size < 2 ^ 30
  lists : (program.decoded.compiled program.decoded.hints).hints.length < 2 ^ 32
  hints : ((program.decoded.compiled program.decoded.hints).hints.map (·.2.length)).sum ≤ 2 ^ 32
  arms : ((program.decoded.compiled program.decoded.hints).hints.map fun e ↦ (e.2.map armLen).sum).sum ≤ 2 ^ 32
  /-- The bytes of the names of the plan's streams. -/
  names : ((planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).2.toList.map (·.utf8ByteSize)).sum ≤ 2 ^ 32
  /-- The entries of all streams, and their values. -/
  entries : (program.decoded.witness.map (·.2.length)).sum ≤ 2 ^ 32
  values : (program.decoded.witness.map fun w ↦ (w.2.map List.length).sum).sum ≤ 2 ^ 32

end

public section

variable {program : ProverAsm.Model.Shim.Program} {x : Input}

private theorem sum_sublist {l l' : List Nat} (h : l.Sublist l') : l.sum ≤ l'.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [List.sum_cons]; omega
  | cons_cons a _ ih => rw [List.sum_cons, List.sum_cons]; omega

/-- Distinct elements of a list have no more than all of them. -/
private theorem sum_subset {α : Type} {l l' : List α} (f : α → Nat) (hd : l.Nodup) (hs : l ⊆ l') : (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨k, hp, hk⟩ := List.subperm_of_subset hd hs
  rw [← (hp.map f).sum_eq]
  exact sum_sublist (hk.map f)

/-- **The program's hints at a pc are the input's.** -/
private theorem hints_at (hv : ValidInput x) (h : ProverX64V3Clmul.Shim.StartProgram x program) {e : Nat × List RHint} (he : e ∈ program.decoded.hints) :
    (x.adv.hints.lookup e.1).getD [] = e.2.filterMap RHint.toExec := by
  obtain ⟨hgood, henc, -, -, hctx, -⟩ := h.context hv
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
  exact e2.symm

private theorem mem_hints (hv : ValidInput x) (h : ProverX64V3Clmul.Shim.StartProgram x program) {e : Nat × List RHint} (he : e ∈ program.decoded.hints)
    (hn : e.2.filterMap RHint.toExec ≠ []) : (e.1, e.2.filterMap RHint.toExec) ∈ x.adv.hints := by
  have hl := hints_at hv h he
  cases e1 : x.adv.hints.lookup e.1 with
  | none =>
    rw [e1] at hl
    exact absurd hl.symm hn
  | some l =>
    rw [e1, Option.getD_some] at hl
    exact hl ▸ mem_of_lookup' e1

private theorem arm_exec (hs : List RHint) : (hs.map armLen).sum = ((hs.filterMap RHint.toExec).flatMap hintArmSizes).length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases h
    case print => exact Nat.zero_add _
    all_goals simp [armLen, RHint.toExec, hintArmSizes]

private theorem arm_list (hs : List (Nat × List Exec.Hint)) :
    ((hintList hs).flatMap (hintArmSizes ·.2)).length = (hs.map fun e ↦ (e.2.flatMap hintArmSizes).length).sum := by
  induction hs with
  | nil => rfl
  | cons e hs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp [hintList, List.flatMap_append, List.flatMap_map]

/-- **`start`'s program on a valid input has no more than its areas.** -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.sums (hv : ValidInput x) (h : ProverX64V3Clmul.Shim.StartProgram x program) : InputSums program := by
  have fits := h.fits hv
  have hat := @hints_at program x hv h
  have hmem := @mem_hints program x hv h
  obtain ⟨hgood, henc, hwit, -, -, -⟩ := h.context hv
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, -⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc (by rw [hwit]; exact hv.2.2.2.2) hC
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, hA, -, ⟨-, -, hArm, hNB, -, -, hE, hV⟩, -⟩ := h
  have hA' := hA
  obtain ⟨-, ⟨hs, hperm, -, -, harm⟩, -, -, hent, hval⟩ := hA'
  refine ⟨by simpa [ProverAsm.Model.Shim.Decoded.compiled] using fits.size, fits.entries, ?_, ?_, ?_, ?_, ?_⟩
  · have := hgood.count
    rw [List.length_flatMap] at this
    exact this.trans (by decide)
  · refine Nat.le_trans ?_ (Nat.le_of_lt hArm.1)
    rw [harm, arm_list, (hperm.map _).sum_eq]
    -- the lists with a hint are the input's, and distinct
    let L := (program.decoded.hints.map fun e ↦ (e.1, e.2.filterMap RHint.toExec)).filter (!·.2.isEmpty)
    have hd : L.Nodup := by
      refine List.Nodup.filter _ (List.Nodup.of_map (·.1) ?_)
      rw [List.map_map]
      exact hgood.pcs
    have hsub : L ⊆ x.adv.hints.filter (!·.2.isEmpty) := fun e he ↦ by
      obtain ⟨he, hn⟩ := List.mem_filter.mp he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact List.mem_filter.mpr ⟨hmem hf (by simpa using hn), hn⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) (sum_subset (fun e ↦ (e.2.flatMap hintArmSizes).length) hd hsub)
    show (program.decoded.hints.map _).sum = _
    clear hsub hd
    subst L
    induction program.decoded.hints with
    | nil => rfl
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons, ih, arm_exec, List.map_cons, List.filter_cons]
      cases hc : e.2.filterMap RHint.toExec with
      | nil => simp
      | cons a b => simp
  · refine Nat.le_trans (sum_subset (l' := A.names) (·.utf8ByteSize) hP.names fun n hn ↦ ?_) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_of_lt hNB.1))
    · refine (ProverAsm.Model.Execute.planNew_names (P := (· ∈ A.names)) hgood fun e he hd hh n hn ↦ ?_).2 n hn
      obtain ⟨h', hx, hp⟩ := popped_of hn
      have hm : h' ∈ e.2.filterMap RHint.toExec := List.mem_filterMap.mpr ⟨hd, hh, hx⟩
      obtain ⟨i, hi⟩ := named hA (hmem he (List.ne_nil_of_mem hm)) hm hp
      exact List.mem_of_getElem? hi
    · unfold nameBytes
      rw [List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun n _ ↦ (ProverAsm.Model.Shim.length_toUTF8_toList n).symm)
  · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_of_lt hE.1)
    rw [hent, hwit, List.length_flatMap]
    simp
  · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_of_lt hV.1)
    rw [hval, hwit, List.length_flatMap]
    simp [List.length_flatten]

end

end ProverAsm.Model.End

#guard_axioms ProverX64V3Clmul.Shim.StartProgram.sums
