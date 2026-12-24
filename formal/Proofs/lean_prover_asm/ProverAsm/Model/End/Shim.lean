module

public import ProverAsm.Model.End.Combined
public import ProverAsm.Model.Shim.Main
public import ProverAsm.Model.Bus.Balance.Bytecode

/-!
# The end theorem on the shim's program

`ProverAsm.Model.End.modelProve_eq_specProve_all` is stated for an abstract program type. Here the
program is the shim's (`Shim.Program`, what `start` returns), the stacked bytecode is the program's
(`Program::stacked`, as `K` words) and `logBytecode` is `log2_strict(program.prog.len())`. The two
facts of `RunA` that these fix, `logBytecode` and `bytecode`, follow from `start`'s
(`Shim.start_inputAt`: `stackBytecode_map`, `log2Strict_eq`): `RunARest` is `RunA` without them.

`RunARest.rows` follows from the serial run's trace: `OrchA.rowCounts_eq_rows`.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch ProverAsm.Model.OrchA

@[expose] public section

variable {Trace Block : Type}

/-- The shim's program as the orchestration's: its stacked bytecode, as `K` words. -/
def shimStacked (p : ProverAsm.Model.Shim.Program) : Array K :=
  p.stacked.map ProverAsm.Model.Shim.kOf

/-- `RunA` without `logBytecode` and `bytecode`, which the shim's `start` gives: the memory's
log-size, the run's rows (`OrchA.rowCounts_eq_rows`, from the serial run's trace) and the run's
data and the tables' fill (`BuildRunA`). -/
structure RunARest {T : Types} (C : Callees T)
    (run : T.Program → Orch.Execution T → Blocks → Witness.Columns.Run)
    (fill : T.Program → Orch.Execution T → Nat → Nat → Array K)
    (prog : LeanIsaProgram) (t : LeanVM.Semantics.Execution prog) (W : LeanVM.Prover.Witness)
    (program : T.Program) (exec : Orch.Execution T) (blocks : Blocks) : Prop where
  logMem : C.logMemLen exec.mem = t.logMemorySize
  rows : C.rowCounts exec.trace = W.rows
  build : BuildRunA run fill program exec blocks prog t W

/-- **`RunA` from the shim's `start`**: the program `p` that `start` returns for the input whose
statement program is `prog` (`Shim.start_inputAt`) has the bytecode's `K` words and log-size. -/
theorem RunARest.toRunA {T : Types} {C : Callees T}
    {run : T.Program → Orch.Execution T → Blocks → Witness.Columns.Run}
    {fill : T.Program → Orch.Execution T → Nat → Nat → Array K} {threads : Nat}
    {prog : LeanIsaProgram} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} {exec : Orch.Execution T} {blocks : Blocks}
    {stacked : T.Program → Array K} {program : T.Program}
    (hlog : C.logBytecode program = prog.logSize)
    (hstack : stacked program = (bytecodeWords prog).toArray)
    (r : RunARest C run fill prog t W program exec blocks) :
    RunA C stacked threads run fill prog t W program exec blocks :=
  ⟨hlog, r.logMem, r.rows, r.build, hstack⟩

/-- **The end theorem on the shim's program**: `modelProve_eq_specProve_all` with the program the
shim's, the stacked bytecode `Program::stacked` and `logBytecode` `log2_strict(prog.len())`. The
program `program` is the one `start` returns (`Shim.start_inputAt`: `hstack`, `hlog`). -/
theorem modelProve_eq_specProve_shim
    (C₀ : Callees (ModelTypes ProverAsm.Model.Shim.Program Trace Block))
    (hlogB : ∀ p, C₀.logBytecode p = ProverAsm.Model.Shim.log2Strict p.decoded.prog.length)
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf}
    {blk : Layout.Block → Block} {toBal : Block → Bus.Balance.Block}
    {mle : Array K → List E → E} {threads nLanes : Nat} {chunkOf : Nat → Nat} {chunk : Nat}
    {run : ProverAsm.Model.Shim.Program →
      Orch.Execution (ModelTypes ProverAsm.Model.Shim.Program Trace Block) → Blocks →
        Witness.Columns.Run}
    {fill : ProverAsm.Model.Shim.Program →
      Orch.Execution (ModelTypes ProverAsm.Model.Shim.Program Trace Block) → Nat → Nat → Array K}
    (hM : ModelsA (withKeccakModels C₀ committed len freshW freshR) blk toBal shimStacked
      mle threads nLanes chunkOf chunk run fill)
    {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    [Segments.LawfulSharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup)
    {program : ProverAsm.Model.Shim.Program}
    (hstack : shimStacked program = (bytecodeWords prog).toArray)
    (hlogP : ProverAsm.Model.Shim.log2Strict program.decoded.prog.length = prog.logSize)
    {segThreads : Nat}
    (hex : SegExecutesAs C₀ G plan segThreads program hints (input.word0, input.word1))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    {exec : Orch.Execution (ModelTypes ProverAsm.Model.Shim.Program Trace Block)}
    (hrun : (C₀.executeWith program hints (input.word0, input.word1)).1 = .ok exec)
    (hR : RunARest (withKeccakModels C₀ committed len freshW freshR) run fill prog t W program
      exec (C₀.executeWith program hints (input.word0, input.word1)).2)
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
            S s :=
  modelProve_eq_specProve_all C₀ hM F hlog hC hP hstr hmf hw hex he hW hρ hrun
    (hR.toRunA (by exact (hlogB program).trans hlogP) hstack) hB hkec

/-- **The end theorem for the program `start` returns.** The input `x`'s words (`Encodes x A`, the
areas' counts and pointers) are valid (`ValidInput`), `start` on them returns `program` (some
allocation oracle `o`), and the executor's callee `execute_with` on that program is the run with
segments of the plan `Plan::new` builds from it (`hex`: the compiled program
`program.decoded.compiled σ`, its hint map in any iteration order `σ`, and the witness `start`
decoded). The plan's relation to the statement's tabulated program (`PlanRel`, `StreamRel`), the
executor's context, the program's bytecode and log-size are then derived (`Shim.start_okOr`,
`Execute.planNew_rel`): where `modelProve_eq_specProve_shim` takes them as hypotheses on an
arbitrary `plan`, `hints` and `program`, here the program is `start`'s output, `hints` its witness
and `plan` is `Plan::new`'s.

What stays open, as `ProgramIsStart`, is that `cpu::prove` is called on this program: that the
shim's entry hands `Orch.prove` the value `start` returns, which is a fact about the entry's machine
code (`leanvm_prover_prove`), not about the model. -/
theorem modelProve_eq_specProve_start
    (C₀ : Callees (ModelTypes ProverAsm.Model.Shim.Program Trace Block))
    (hlogB : ∀ p, C₀.logBytecode p = ProverAsm.Model.Shim.log2Strict p.decoded.prog.length)
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf}
    {blk : Layout.Block → Block} {toBal : Block → Bus.Balance.Block}
    {mle : Array K → List E → E} {threads nLanes : Nat} {chunkOf : Nat → Nat} {chunk : Nat}
    {run : ProverAsm.Model.Shim.Program →
      Orch.Execution (ModelTypes ProverAsm.Model.Shim.Program Trace Block) → Blocks →
        Witness.Columns.Run}
    {fill : ProverAsm.Model.Shim.Program →
      Orch.Execution (ModelTypes ProverAsm.Model.Shim.Program Trace Block) → Nat → Nat → Array K}
    (hM : ModelsA (withKeccakModels C₀ committed len freshW freshR) blk toBal shimStacked
      mle threads nLanes chunkOf chunk run fill)
    {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    [Segments.LawfulSharedGPowTable G]
    {x : ProverAsm.Statement.Input} {A : ProverAsm.Statement.Areas}
    (hv : ProverAsm.Statement.ValidInput x) (henc : ProverAsm.Statement.Encodes x A)
    (hmfr : x.adv.mainFrame < 2 ^ 32) {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : ProverAsm.Model.Shim.AreaOk pI A.instructions.length 8)
    (hH : ProverAsm.Model.Shim.AreaOk pH A.hints.length 8)
    (hA : ProverAsm.Model.Shim.AreaOk pA A.armSizes.length 8)
    (hNB : ProverAsm.Model.Shim.AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1)
    (hNL : ProverAsm.Model.Shim.AreaOk pNL A.names.length 8)
    (hS : ProverAsm.Model.Shim.AreaOk pS A.streams.length 8)
    (hE : ProverAsm.Model.Shim.AreaOk pE A.entries.length 8)
    (hV : ProverAsm.Model.Shim.AreaOk pV A.values.length 8)
    {o o' : List Bool} {program : ProverAsm.Model.Shim.Program}
    (hd : ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o = .ok (program, o'))
    {σ : List (Nat × List Execute.RHint)} (hσ : σ.Perm program.decoded.hints)
    {segThreads : Nat}
    (hex : SegExecutesAs C₀ G
      (Execute.planNew (program.decoded.compiled σ) program.decoded.witness).1 segThreads
      program program.decoded.witness (x.input.word0, x.input.word1))
    {t : LeanVM.Semantics.Execution x.prog} (he : Exec.execute x.prog x.input x.adv = .ok t)
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? x.prog x.input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    {exec : Orch.Execution (ModelTypes ProverAsm.Model.Shim.Program Trace Block)}
    (hrun : (C₀.executeWith program program.decoded.witness
      (x.input.word0, x.input.word1)).1 = .ok exec)
    (hR : RunARest (withKeccakModels C₀ committed len freshW freshR) run fill x.prog t W program
      exec (C₀.executeWith program program.decoded.witness (x.input.word0, x.input.word1)).2)
    (hB : KeccakBuildA (withKeccakModels C₀ committed len freshW freshR)
      (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program
        program.decoded.witness (x.input.word0, x.input.word1) exec)
      (C₀.executeWith program program.decoded.witness (x.input.word0, x.input.word1)).2 W)
    (hkec : ReplayKeccaks x.prog x.input
      ((program.decoded.compiled σ).advice program.decoded.witness) t) :
    let C := withKeccakModels C₀ committed len freshW freshR
    let w := witnessOfRun C program program.decoded.witness (x.input.word0, x.input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (x.input.word0, x.input.word1) ρ
    (∃ stats, Orch.prove C program program.decoded.witness (x.input.word0, x.input.word1) ρ =
        .ok (S, stats)) ∧
      LeanVM.Prover.prove F x.prog x.input t ρ =
        spongeSeedWith F (bytecodeWords x.prog) (publicInputDigest x.input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords x.prog)
              (publicInputDigest x.input)) S s := by
  obtain ⟨p, hok, -, hwit, -, hb, hl, hall⟩ :=
    ProverAsm.Model.Shim.start_okOr hv henc hmfr hI hH hA hNB hNL hS hE hV
  have hpp : program = p := by
    rcases hok o with ⟨o'', h⟩ | h
    · rw [hd] at h; exact (congrArg Prod.fst (Except.ok.inj h))
    · rw [hd] at h; cases h
  subst hpp
  obtain ⟨hgood, hencp, hexe⟩ := hall σ hσ
  have hw : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨Cx, hC⟩ := Execute.ctxOf_ok Execute.gInj hgood hencp program.decoded.witness
  obtain ⟨hP, hS', hmf⟩ := Execute.planNew_rel Execute.gInj hgood hencp hw hC
  rw [← hexe] at he
  exact modelProve_eq_specProve_shim C₀ hlogB hM F hv.1 hC hP hS' hmf hw hb hl hex he hW
    hρ hrun hR hB hkec


end

end ProverAsm.Model.End
