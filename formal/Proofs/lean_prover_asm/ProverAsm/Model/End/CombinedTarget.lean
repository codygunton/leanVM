import ProverAsm.Model.End.Combined
import ProverAsm.Heavy

/-!
# C11.10: the statement of `modelProve_eq_specProve_all`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C11.Target

section

open ProverAsm ProverAsm.Model ProverAsm.Model.End
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch ProverAsm.Model.OrchA

/-- **C11.10: the prover's model and the specification's prover.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Conditional model correspondence. SegExecutesAs, the remaining specification runs and machine refinement are separate duties."

The statement covers this. The contract C11.10 asks more, which is not here: the hypotheses themselves (`SegExecutesAs`, `ModelsA`, `RunA`,
`LayoutFits`, `KeccakBuildA`, `ReplayKeccaks`), all valid choices and not only those of `Exec.execute`, and the bytes of the machine's proof. -/
def modelProve_eq_specProve_all : Prop :=
  ∀ {Program Trace Block : Type} (C₀ : Callees (ModelTypes Program Trace Block)) {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf} {blk : Layout.Block → Block} {toBal : Block → Bus.Balance.Block}
    {stacked : Program → Array K} {leaves : Leaves} {mle : Array K → List E → E} {threads nLanes : Nat} {chunkOf : Nat → Nat},
    ModelsA (withKeccakModels C₀ committed len freshW freshR) blk toBal stacked leaves mle threads nLanes chunkOf → ∀ {m : Type → Type} [Monad m]
    (F : KeccakState → m KeccakState) {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    [Segments.LawfulSharedGPowTable G] {prog : LeanIsaProgram} {input : PublicInput}, prog.logSize < 30 → ∀ {adv : Exec.Advice} {Cx : Exec.Ctx},
    Exec.Ctx.of prog adv = .ok Cx → ∀ {names : Array String} {plan : Execute.Plan}, Execute.PlanRel names plan Cx →
    Execute.StreamRel names Cx plan.streams ∅ → plan.mainFrame = adv.mainFrame → ∀ {hints : List (String × List (List E))}, (hints.map (·.1)).Nodup →
    ∀ {program : Program} {segThreads : Nat}, SegExecutesAs C₀ G plan segThreads program hints (input.word0, input.word1) →
    ∀ {t : LeanVM.Semantics.Execution prog}, Exec.execute prog input adv = .ok t → ∀ {W : LeanVM.Prover.Witness} {ρ : Nat},
    witness? prog input t = some W → 1 ≤ ρ ∧ ρ ≤ 4 → ∀ {exec : Orch.Execution (ModelTypes Program Trace Block)},
    (C₀.executeWith program hints (input.word0, input.word1)).1 = .ok exec →
    LayoutFits (withKeccakModels C₀ committed len freshW freshR) program exec →
    RunA (withKeccakModels C₀ committed len freshW freshR) stacked leaves threads prog t W program exec (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints (input.word0, input.word1) exec) ρ →
    ∀ {steps : Nat},
    KeccakBuildA (withKeccakModels C₀ committed len freshW freshR) (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints (input.word0, input.word1) exec) (C₀.executeWith program hints (input.word0, input.word1)).2 W steps →
    ReplayKeccaks prog input adv t →
    let C := withKeccakModels C₀ committed len freshW freshR
    let w := witnessOfRun C program hints (input.word0, input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (input.word0, input.word1) ρ
    (∃ stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats)) ∧
      LeanVM.Prover.prove F prog input t ρ =
        spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s

theorem modelProve_eq_specProve_all_eq : Deployment.C11.Target.modelProve_eq_specProve_all = type_of% @ProverAsm.Model.End.modelProve_eq_specProve_all := rfl

theorem modelProve_eq_specProve_all_holds : Deployment.C11.Target.modelProve_eq_specProve_all := @ProverAsm.Model.End.modelProve_eq_specProve_all

end

#guard_axioms modelProve_eq_specProve_all_eq
#guard_axioms modelProve_eq_specProve_all_holds

end Deployment.C11.Target
