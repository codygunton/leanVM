module

public import ProverAsm.Model.End.Count
public import ProverAsm.Model.OrchA.Stages
public import ProverAsm.Model.OrchA.Fits

/-!
# The prover model's end theorem, lanes A and B together

`modelProve_eq_specProve_all`: `modelProve_eq_specProve_models` with `LaneAStages` given by lane
A's models (`OrchA.laneAStages_of`, at the bus relation `busRelA`). Its hypotheses are the open
work of both lanes, each a named statement whose docstring names its owner.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch ProverAsm.Model.OrchA

@[expose] public section

variable {Program Trace Block : Type}

/-- **The prover model computes the specification's prover**, with the executor's, the Keccak GKR's
and lane A's models. On a valid input whose `execute_with` is the run with segments
(`SegExecutesAs`), when `Exec.execute` gives the execution `t` with
the witness `W`, at a rate in `1..=4`, with the orchestration's callees lane A's models (`ModelsA`)
and the Keccak GKR's (`withKeccakModels`): `cpu::prove`'s model returns a transcript, and
`LeanVM.Prover.prove` is that transcript run from the sponge's seed, given the open work: the
run's facts (`RunA`), `cpu::build`'s Keccak column (`KeccakBuildA`), the replay's `KECCAK` steps
(`ReplayKeccaks`). The stack's bound is `OrchA.layoutFits_of`'s, the rest of `cpu::build`'s Keccak
data `OrchA.build_of`'s. -/
theorem modelProve_eq_specProve_all (C₀ : Callees (ModelTypes Program Trace Block))
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf}
    {blk : Layout.Block → Block} {toBal : Block → Bus.Balance.Block}
    {stacked : Program → Array K} {mle : Array K → List E → E}
    {threads nLanes : Nat} {chunkOf : Nat → Nat} {chunk : Nat}
    {run : Program → Orch.Execution (ModelTypes Program Trace Block) → Blocks →
      Witness.Columns.Run}
    {fill : Program → Orch.Execution (ModelTypes Program Trace Block) → Nat → Nat → Array K}
    (hM : ModelsA (withKeccakModels C₀ committed len freshW freshR) blk toBal stacked
      mle threads nLanes chunkOf chunk run fill)
    {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    [Segments.LawfulSharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    {segThreads : Nat}
    (hex : SegExecutesAs C₀ G plan segThreads program hints (input.word0, input.word1))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {exec : Orch.Execution (ModelTypes Program Trace Block)}
    (hrun : (C₀.executeWith program hints (input.word0, input.word1)).1 = .ok exec)
    (hR : RunA (withKeccakModels C₀ committed len freshW freshR) stacked threads run fill prog
      t W program exec (C₀.executeWith program hints (input.word0, input.word1)).2)
    (hB : KeccakBuildA (withKeccakModels C₀ committed len freshW freshR)
      (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints
        (input.word0, input.word1) exec)
      (C₀.executeWith program hints (input.word0, input.word1)).2 W)
    (hkec : ReplayKeccaks prog input adv t) :
    let C := withKeccakModels C₀ committed len freshW freshR
    let w := witnessOfRun C program hints (input.word0, input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (input.word0, input.word1) ρ
    (∃ stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats)) ∧
      LeanVM.Prover.prove F prog input t ρ =
        spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s := by
  have hfit := layoutFits_of _ hM.layout hW hR.logBytecode hR.logMem hR.rows
  obtain ⟨-, -, hq, hred⟩ := build_of _ blk hM.layout hM.chunk hM.build hM.columns hW
    hR.logBytecode hR.logMem hR.rows hR.build
  exact modelProve_eq_specProve_models C₀ F hlog hC hP hstr hmf hw hex he hW hρ hrun
    hfit (laneAStages_of _ hM hW hρ.1 hρ.2 hfit hR)
    (keccakBuildEnds_of hB hred hq
      (lanes_length_of C₀ hlog hC hP hstr hmf hw hex he hW hkec))

end

end ProverAsm.Model.End
