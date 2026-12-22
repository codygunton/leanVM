module

public import ProverAsm.Model.OrchA.TableFollows
public import ProverAsm.Model.OrchA.Leaves
public import ProverAsm.Model.OrchA.Build
public import ProverAsm.Model.OrchA.Aligned
public import ProverAsm.Model.OrchA.BusFollows
public import ProverAsm.Model.End.Prove

/-!
# Lane A's stages, from lane A's models

`laneAStages_of`: the end theorem's `LaneAStages` (`ProverAsm.Model.End`) at lane A's relation
`busRelA`, from the field groups' theorems (`layout_contracts`, `commit_of`, `busMoves_of`,
`busFollows_of`, `table_of`, `openBatch_of`, with the layout's alignment from
`layoutAligned_of_witness`, `build_leaves`' meaning from `leavesSpec_of_witness` and the bus's
following of the verifier from `busFollowsSpec_of_witness`).

`ModelsA` gathers that the orchestration's callees are lane A's models; `RunA` the facts of the
run and of the models still open, each a named statement of its owner.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch ProverAsm.Model.End

@[expose] public section

variable {T : Types}

/-- **The orchestration's callees are lane A's models**: `layout_of` (`layoutOfA`), `cpu::build`
and `Witness::columns` (`buildA` at the memory fill's chunk `chunk`, on the run's data `run` and the
tables' fill `fill`, and `columnsA`, with `write_committed` writing what the model's `place`
writes), `prove_balance` (`proveBalanceA`), `table_sumcheck::prove`
(`tableSumcheckA`), `whir::commit` (`whirCommitA`), `ood_sample` (`oodSampleA`) and
`open_batch_mixed_whir_stacked` (`openBatchA`), with the Rust's block type through `blk` and
`toBal`, the program's stacked bytecode `stacked`, `build_leaves`' meaning `leavesA`,
`mle_eval_par`'s `mle`, and the opening's threads, lanes and chunks. -/
structure ModelsA (C : Callees T) (blk : Layout.Block → T.Block)
    (toBal : T.Block → Bus.Balance.Block) (stacked : T.Program → Array K)
    (mle : Array K → List E → E) (threads nLanes : Nat) (chunkOf : Nat → Nat) (chunk : Nat)
    (run : T.Program → Orch.Execution T → Blocks → Witness.Columns.Run)
    (fill : T.Program → Orch.Execution T → Nat → Nat → Array K) : Prop where
  blocks : ∀ b, toBal (blk b) = blockBal b
  layout : C.layoutOf = layoutOfA blk
  build : C.build = buildA C.logMemLen chunk run fill
  columns : C.columns = columnsA
  chunk : 0 < chunk
  writeCommitted : WriteCommittedSpec C
  balance : C.proveBalance = proveBalanceA toBal stacked leavesA
  table : C.tableSumcheck = tableSumcheckA
  commit : C.whirCommit = whirCommitA
  ood : C.oodSample = oodSampleA mle
  mle : MleSpec mle
  open_ : C.openBatch = openBatchA threads nLanes chunkOf

/-- **The run's facts and the open models' statements** for the run `exec` of `program`, whose
`KECCAK` steps read `blocks`, against the specification's witness `W` of `t`: the executor's sizes
(`logBytecode`, `logMem`, `rows`); the run's data and the tables' fill agreeing with `W`'s rows
(`build`); the program's stacked bytecode (`bytecode`, owner: `isa::Program::new`,
`crates/isa/src/program.rs`, against the specification's `bytecodeWords`); and the statement of
the model still open (the verifier's forms' degree, `BusFormsDeg2`). -/
structure RunA (C : Callees T) (stacked : T.Program → Array K) (threads : Nat)
    (run : T.Program → Orch.Execution T → Blocks → Witness.Columns.Run)
    (fill : T.Program → Orch.Execution T → Nat → Nat → Array K)
    (prog : LeanIsaProgram) (t : LeanVM.Semantics.Execution prog) (W : LeanVM.Prover.Witness)
    (program : T.Program) (exec : Orch.Execution T) (blocks : Blocks) : Prop where
  logBytecode : C.logBytecode program = prog.logSize
  logMem : C.logMemLen exec.mem = t.logMemorySize
  rows : C.rowCounts exec.trace = W.rows
  build : BuildRunA run fill program exec blocks prog t W
  bytecode : stacked program = (bytecodeWords prog).toArray
  deg : BusFormsDeg2 W

/-- **Lane A's stages** (`LaneAStages` at `busRelA`) of the witness `prove_execution` builds, from
lane A's models (`ModelsA`), the run's facts and the open models' statements (`RunA`), the stack's
bound (`LayoutFits`) and a rate exponent from `1` to `4`. -/
theorem laneAStages_of (C : Callees T) {blk : Layout.Block → T.Block}
    {toBal : T.Block → Bus.Balance.Block} {stacked : T.Program → Array K}
    {mle : Array K → List E → E} {threads nLanes : Nat} {chunkOf : Nat → Nat} {chunk : Nat}
    {run : T.Program → Orch.Execution T → Blocks → Witness.Columns.Run}
    {fill : T.Program → Orch.Execution T → Nat → Nat → Array K}
    (hM : ModelsA C blk toBal stacked mle threads nLanes chunkOf chunk run fill)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {hints : T.Hints} {publicInput : E × E} {exec : Orch.Execution T} {ρ : Nat} (hρ1 : 1 ≤ ρ)
    (hρ : ρ ≤ 4)
    (hfit : LayoutFits C program exec)
    (hR : RunA C stacked threads run fill prog t W program exec
      (C.executeWith program hints publicInput).2) :
    LaneAStages C (C.logBytecode program) program (witnessOfRun C program hints publicInput exec) W
      ρ busRelA := by
  have hw : witnessOfRun C program hints publicInput exec = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace))
      (C.executeWith program hints publicInput).2 := rfl
  have hkeep := buildKeepsLayout_of C hM.build
  have hbc : stacked program = W.layout.bytecode.toArray := by
    rw [hR.bytecode, (Bus.Balance.witness_layout hW).1]
  obtain ⟨hcols, hstack, -⟩ := build_of C blk hM.layout hM.chunk hM.build hM.columns hW
    hR.logBytecode hR.logMem hR.rows hR.build
  rw [← hw] at hcols hstack
  obtain ⟨hlogMem, hrows, hpl, hmu⟩ := layout_contracts C blk hM.layout hkeep hW
    (blocks := (C.executeWith program hints publicInput).2) hR.logBytecode hR.logMem hR.rows
  have hμ : W.layout.stackLog ≤ Whir.maxLogStack := by
    rw [← hmu, (hkeep _ _ _ _).1]
    exact hfit
  obtain ⟨hcommit, hood⟩ := commit_of C hM.commit hM.ood hM.mle hW hstack hμ hρ
  have hbus := busMoves_of C blk toBal hM.blocks stacked leavesA hM.layout hkeep hM.balance hW
    hR.logBytecode hR.logMem hR.rows hw hcols hbc (leavesSpec_of_witness hW)
  obtain ⟨htm, htf⟩ := table_of C blk hM.layout hkeep hM.table hW hR.logBytecode hR.logMem
    hR.rows hw hcols hR.deg (tableFollowsSpec_of_witness hW)
  exact
    { logMem := hlogMem
      rows := hrows
      placements := hpl
      mu := hmu
      whirCommit := hcommit
      oodSample := hood
      busMoves := hbus.2
      busFollows := busFollows_of C blk toBal hM.blocks stacked leavesA hM.layout hkeep
        hM.balance hW hR.logBytecode hR.logMem hR.rows hw hcols hbc
        (leavesSpec_of_witness hW) (busFollowsSpec_of_witness hW)
      busClaims := busClaims_busRelA
      tableMoves := htm
      tableFollows := htf
      openBatch := openBatch_of C threads nLanes chunkOf hM.open_ hW hstack
        (layoutAligned_of_witness hW) (ladder_some (minLogStack_le hW) hμ hρ1 hρ) }

/-- **The witness build's Keccak data** (`KeccakWitnessEnds` at `W`'s `KECCAK` rows): lane A's
half, `q_keccak`'s window and the reduction's data, from `build_of`; B's half, the input states
and what `write_committed` writes into `W`'s `qkeccak` column, as `hsize` and `hwritten`. -/
theorem keccakWitnessEnds_of (C : Callees T) {blk : Layout.Block → T.Block}
    {toBal : T.Block → Bus.Balance.Block} {stacked : T.Program → Array K}
    {mle : Array K → List E → E} {threads nLanes : Nat} {chunkOf : Nat → Nat} {chunk : Nat}
    {run : T.Program → Orch.Execution T → Blocks → Witness.Columns.Run}
    {fill : T.Program → Orch.Execution T → Nat → Nat → Array K}
    (hM : ModelsA C blk toBal stacked mle threads nLanes chunkOf chunk run fill)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {hints : T.Hints} {publicInput : E × E} {exec : Orch.Execution T}
    (hR : RunA C stacked threads run fill prog t W program exec
      (C.executeWith program hints publicInput).2) {inputs : Array KeccakState}
    (hsize : inputs.size = W.rows.getD opKeccak 0)
    (hwritten : ProverAsm.Model.KeccakGkr.Witness.WrittenBy
      (ProverAsm.Model.KeccakGkr.Stage.packLog (W.rows.getD opKeccak 0)) inputs
      (W.cols.getD qkeccak #[])) :
    KeccakWitnessEnds (witnessOfRun C program hints publicInput exec) W (W.rows.getD opKeccak 0)
      inputs := by
  obtain ⟨-, -, hq, hred⟩ := build_of C blk hM.layout hM.chunk hM.build hM.columns hW
    hR.logBytecode hR.logMem hR.rows hR.build
  exact ⟨rfl, hq, hred, hsize, hwritten⟩

end

end ProverAsm.Model.OrchA
