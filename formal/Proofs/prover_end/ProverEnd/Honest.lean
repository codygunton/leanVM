module

public import ProverEnd.Complete
public import Bridge.ProverAsm.Statement.Prove
import LeanVM.Prover.Witness

/-!
# Completeness of the machine's bytes, through the statement's honest script

`modelCompleteness` and `machineBytes_eq_proof` take a script `S` of each choice with
`ModelComputesProve S` and `MachineRefines bytes S`. A `CompletenessChoice` carries no advice, no
hints and no deployed program, so the model's transcript (`proveScript`) is not a function of it.
The script both hypotheses can share is the statement's own: `honestScriptOf c`, the honest script
(`LeanVM.Prover.honestScript`) at the choice's witness. The model's transcript enters on the
machine's side instead, per input, where `ProveCorrect`'s `OK` status gives `Input.proof`
(`proveBytes_spec`, `modelProve_eq_specProve_all`).

* `modelComputesProve_honest`: `ModelComputesProve honestScriptOf`, from `isSome_witness?_iff`;
* `machineRefines_honest_iff`: `MachineRefines bytes honestScriptOf` is exactly that the bytes of
  every valid choice are `LeanVM.Prover.prove` over Keccak-f[1600] in `Id`;
* `machineRefines_of_inputProof`: it holds where the bytes of every valid choice are
  `Input.proof` (`ProveCorrect`'s `OK` bytes) of an input whose advice makes `Exec.execute` give the
  choice's execution.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- The statement's honest script of a choice: `honestScript` at its witness, at its rate and its
public input's digest; the empty script where it has no witness. -/
def honestScriptOf (c : CompletenessChoice) : Script Unit :=
  match witness? c.program c.input c.execution with
  | some W => honestScript W c.ρ (publicInputDigest c.input)
  | none => .ret ()

/-- On a valid choice, the statement's prover is the run of `honestScriptOf` from the seed, over
every permutation in every monad. -/
theorem prove_eq_runModel_honest {c : CompletenessChoice} (hc : c.Valid) {m : Type → Type}
    [Monad m] (F : KeccakState → m KeccakState) :
    Prover.prove F c.program c.input c.execution c.ρ =
      runModel F c.program c.input (honestScriptOf c) := by
  obtain ⟨hv, hcap, hρ⟩ := hc
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 ((isSome_witness?_iff _ _ _).2 ⟨hv, hcap⟩)
  unfold Prover.prove honestScriptOf
  rw [hW]
  dsimp only
  exact if_pos hρ

/-- **`ModelComputesProve` holds of the statement's honest script.** -/
theorem modelComputesProve_honest : ModelComputesProve honestScriptOf :=
  fun _ hc _ _ F ↦ prove_eq_runModel_honest hc F

/-- **`MachineRefines` at the honest script** is that the bytes of every valid choice are the
statement's proof, `LeanVM.Prover.prove` over Keccak-f[1600] in `Id`. -/
theorem machineRefines_honest_iff {bytes : CompletenessChoice → Option Proof} :
    MachineRefines bytes honestScriptOf ↔ ∀ c : CompletenessChoice, c.Valid →
      bytes c = Id.run (Prover.prove (m := Id) keccakF1600 c.program c.input c.execution c.ρ) := by
  refine ⟨fun h c hc ↦ machineBytes_eq_proof modelComputesProve_honest h c hc, fun h c hc ↦ ?_⟩
  rw [h c hc, prove_eq_runModel_honest (m := Id) hc keccakF1600]

/-- **`MachineRefines` from the end statement's proof**: where the bytes of every valid choice are
`Input.proof` (the bytes `ProveCorrect`'s `OK` status writes) of the input of the choice's program,
public input and rate with an advice on which `Exec.execute` gives the choice's execution. -/
theorem machineRefines_of_inputProof {bytes : CompletenessChoice → Option Proof}
    (h : ∀ c : CompletenessChoice, c.Valid → ∃ adv : Exec.Advice,
      Exec.execute c.program c.input adv = .ok c.execution ∧
        bytes c = (⟨c.program, adv, c.input, c.ρ⟩ : ProverAsm.Statement.Input).proof) :
    MachineRefines bytes honestScriptOf := by
  refine machineRefines_honest_iff.2 fun c hc ↦ ?_
  obtain ⟨adv, he, hb⟩ := h c hc
  simp only [hb, ProverAsm.Statement.Input.proof, ProverAsm.Statement.Input.execution, he]

end

end ProverEnd
