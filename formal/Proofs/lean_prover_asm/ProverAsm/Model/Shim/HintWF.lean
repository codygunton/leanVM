module

public import ProverAsm.Model.Shim.Main

/-!
# The plan's hints are well formed on a valid input

`hintWF_ofExec`: a hint of a compiled shape (`Hint.Shaped`) is, as the Rust's (`RHint.ofExec`), one the
code computes as the model does (`hintWF`). `compiled_hintWF`: the hints of the compiled program the
shim decodes from a valid input (`compiled_spec`'s) are all `hintWF`. `planNew_planWF`: `Plan::new` of
such a program has well-formed hints and no print hint (`PlanWF`), as `ExecuteWithPre.planWF` takes.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Execute ProverAsm.Statement

@[expose] public section

/-- **A compiled shape is well formed** for the Rust's executor. -/
theorem hintWF_ofExec {h : Exec.Hint} (hsh : Hint.Shaped h) : hintWF (RHint.ofExec h) := by
  cases h <;> simp only [Hint.Shaped, hintWF, RHint.ofExec] at hsh ⊢ <;> omega

/-- **The decoded program's hints are well formed**: each is a valid input's hint as the Rust's. -/
theorem compiled_hintWF {x : Input} (hv : ValidInput x) {hs : List (Nat × List Exec.Hint)}
    {hints' : List (Nat × List RHint)} (hperm : hs.Perm (x.adv.hints.filter (!·.2.isEmpty)))
    (hp : hints'.Perm (hs.map fun e ↦ (e.1, e.2.map RHint.ofExec))) :
    ∀ e ∈ hints', ∀ h ∈ e.2, hintWF h := by
  obtain ⟨-, -, hhint, -, -⟩ := hv
  intro e he h hh
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp (hp.mem_iff.mp he)
  obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
  exact hintWF_ofExec ((hhint e' (List.mem_filter.mp (hperm.mem_iff.mp he')).1).2 h' hh')

/-- **`Plan::new`'s hints are well formed** when the compiled program's are. -/
theorem planNew_hintWF {cp : Compiled} (hwf : ∀ e ∈ cp.hints, ∀ h ∈ e.2, hintWF h)
    (w : List (String × List (List E))) :
    ∀ pc l, (planNew cp w).1.lists pc = some l → ∀ x ∈ l.hints, hintWF x.1 := by
  intro pc l hl e he
  unfold planNew at hl
  generalize hF : cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0) = F at hl
  obtain ⟨atPc, lists, k⟩ := F
  simp only at hl
  generalize List.foldl (renumberStep w) ([], [], [], [], false) _ = R at hl
  obtain ⟨sn, sts, pops, hst, pr⟩ := R
  simp only at hl
  split at hl
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
    have h1 : e.1 ∈ x.1 := (List.of_mem_zip he).1
    rcases foldl_listStep_lists cp.hints _ x (by rw [hF]; exact List.mem_of_getElem? hx) with
      h0 | ⟨e', he', hx1⟩
    · simp at h0
    · exact hwf e' he' e.1 (hx1 ▸ h1)
  · cases hl

/-- **`Plan::new` of a good, well-formed compiled program** satisfies `PlanWF`. -/
theorem planNew_planWF {cp : Compiled} (hg : cp.Good) (hwf : ∀ e ∈ cp.hints, ∀ h ∈ e.2, hintWF h)
    (w : List (String × List (List E))) : PlanWF (planNew cp w).1 :=
  ⟨planNew_hintWF hwf w, hg.planNew_noPrint w⟩

end

end ProverAsm.Model.Shim
