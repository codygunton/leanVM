module

public import ProverAsm.Model.Execute.Plan

/-!
# `Plan::new`'s plan is well formed

`planNew_planWF`: the plan `Plan::new` builds from a good compiled program (`Compiled.Good`: no
print hint) whose hints are each one the code computes as the model does (`hintWF`: the shifts in
range) is well formed (`PlanWF`), whatever the witness. Each hint of a list of the plan is a hint
of an entry of the compiled program's hint map (`foldl_listStep_lists`).

The hypothesis `hwf` is a fact about the compiled guest's hints (rule 38 kind (b)): the compiler's
bounds (`MAX_EXPONENT_BITS = 40`, `u128` and `usize` widths) are kind (a) and do not discharge it
alone.
-/

namespace ProverAsm.Model.Execute

open LeanVM.Parameters

@[expose] public section

/-- **A hint of a list of `Plan::new`'s plan is a hint of the compiled program's hint map.** -/
theorem planNew_hint {cp : Compiled} {w : List (String × List (List E))} {pc : Nat} {l : HintList}
    (hl : (planNew cp w).1.lists pc = some l) {x : RHint × Nat} (hx : x ∈ l.hints) :
    ∃ e ∈ cp.hints, x.1 ∈ e.2 := by
  unfold planNew at hl
  generalize hF : cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0) = F at hl
  obtain ⟨atPc, lists, k⟩ := F
  simp only at hl
  generalize List.foldl (renumberStep w) ([], [], [], [], false) _ = R at hl
  obtain ⟨sn, sts, pops, hst, pr⟩ := R
  simp only at hl
  split at hl
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hl
    have h1 : x.1 ∈ y.1 := (List.of_mem_zip hx).1
    rcases foldl_listStep_lists cp.hints _ y (by rw [hF]; exact List.mem_of_getElem? hy) with
      h0 | ⟨e', he', hy1⟩
    · simp at h0
    · exact ⟨e', he', hy1 ▸ h1⟩
  · cases hl

/-- **`Plan::new`'s plan is well formed** on a good compiled program whose hints the code
computes as the model does. -/
theorem planNew_planWF {cp : Compiled} (h : cp.Good) (hwf : ∀ e ∈ cp.hints, ∀ x ∈ e.2, hintWF x)
    (w : List (String × List (List E))) : PlanWF (planNew cp w).1 :=
  ⟨fun _ _ hl _ hx ↦ let ⟨e, he, hxe⟩ := planNew_hint hl hx; hwf e he _ hxe,
    h.planNew_noPrint w⟩

end

end ProverAsm.Model.Execute
