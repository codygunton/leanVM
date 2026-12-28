module

public import ProverAsm.Model.End.StartFacts
public import ProverAsm.Model.Shim.HintsShaped
public import ProverAsm.Model.Execute.PlanRel
import ProverAsm.Heavy

/-!
# The plan of a valid input's program

`StartProgram.plan`: for the program that `start` gives a valid input, `Plan::new`'s plan is well formed (`PlanWF`: hints as the model computes them,
no print hint, streams in range), and the compiled program encodes the statement's.
-/

namespace ProverAsm.Model.End

open ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverAsm.Model.Execute (planNew PlanWF hintWF)

public section

/-- **The plan of `start`'s program**, for a valid input. -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.plan {x : Input} {program : ProverAsm.Model.Shim.Program} (hv : ValidInput x)
    (h : StartProgram x program) (witness : List (String × List (List LeanVM.Parameters.E))) :
    PlanWF (planNew (program.decoded.compiled program.decoded.hints) witness).1 ∧
      (program.decoded.compiled program.decoded.hints).Encodes x.prog := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc, hmf, ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩, q, hq, hs, hperm, rfl⟩ := h
  have one : ∀ {p : ProverAsm.Model.Shim.Program}, ProverAsm.Model.Shim.OkOr (ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A)) p → q = p := fun hok ↦ by
    unfold startRun at hq
    rcases hok o with ⟨o', h⟩ | h
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      exact (Except.ok.inj hq).symm
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      cases hq
  obtain ⟨p, hok, -, -, -, -, -, hall⟩ := ProverAsm.Model.Shim.start_okOr hv henc hmf hI hH hA hNB hNL hS hE hV
  obtain ⟨p', hok', hw⟩ := ProverAsm.Model.Shim.start_hints hv henc hmf hI hH hA hNB hNL hS hE hV
  obtain rfl := one hok
  obtain rfl := one hok'
  obtain ⟨hgood, he, -⟩ := hall hs hperm
  exact ⟨hgood.planNew_wf (fun e he ↦ hw e (hperm.mem_iff.mp he)) witness, he⟩

end

end ProverAsm.Model.End

#guard_axioms ProverX64V3Clmul.Shim.StartProgram.plan
