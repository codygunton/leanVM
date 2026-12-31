import ProverEnd.Complete
import ProverAsm.Model.End.Shim
import ProverAsm.Model.Bus.Leaves.BalanceBlocks
import ProverAsm.Contract.Prove.FaultRun
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal

/-!
# DRAFT, not a target: the texts that C11.10 lacks

Agents wrote this file. Cody has not fixed any text in it. No row of the contracts names it.

The premises `SegExecutesAs`, `ModelsA` and `RunARest` speak of callees `C` that the theorem's user
chooses. `RunARest` asks for equations with the specification's witness, and nothing in it stops `C`
from copying that witness. So a proof of it says something only for callees that are fixed first.
`codeCallees` fixes them from landed models. The texts are:

1. `SegmentRunSupplied`: `SegExecutesAs`, from the serial run (for any callees with its result).
2. `ModelsSupplied`: `ModelsA`, for every run.
3. `RunSupplied`: `RunARest`, with `LayoutFits` and `KeccakBuildA`, for a run that halts.
4. `ExecutedModelIsProver`: the conclusion that replaces `ModelComputesProve`, for the executions
   that `Exec.execute` returns, over each monad and permutation.
-/

namespace ProverFv.Drafts.C11Beyond

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Model ProverAsm.Model.Orch ProverAsm.Model.OrchA ProverAsm.Model.End ProverAsm.Model.ExecOrch
open ProverAsm.Contract.Prove
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Shim (StartProgram)
open ProverX64V3Clmul.Execute.ExecOnce (serialExec)

/-- The orchestration's types with the shim's program, the run's trace and the layout model's
blocks. The block type is not `Unit`: `ModelsA.blocks` is false there. -/
abbrev T : Types := EntryTypes RunTrace ProverAsm.Model.Layout.Block

/-- A run as `execute_with` returns it: the error or the execution, and the `KECCAK` steps' lanes. -/
abbrev RunOut : Type := Except ExecError (Orch.Execution T) × Orch.Blocks

/-! ## The callees, fixed -/

/-- What `cpu::build` reads of the layout. -/
def stackLayoutOf (l : Orch.Layout T) : ProverAsm.Model.Witness.Columns.StackLayout :=
  ⟨l.placements, l.shape.mu, l.shape.nLanes, l.taus⟩

/-- What `cpu::build` reads of the run, as `BuildArgs.run` has it. -/
def buildRunOf (p : ProverAsm.Model.Shim.Program) (e : Orch.Execution T) (ks : Orch.Blocks) :
    ProverAsm.Model.Witness.Columns.Run :=
  ⟨imageOf e.mem, e.memUsed, (p.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray.size,
    e.trace.counts, e.trace.bytecodeCount, e.trace.rows.keccak.size, ks.lanes.toArray⟩

/-- The tables' columns that `cpu::build` writes, as `BuildArgs.fill` has them. -/
def buildFillOf (p : ProverAsm.Model.Shim.Program) (e : Orch.Execution T) (ks : Orch.Blocks)
    (taus : List Nat) : Nat → Nat → Array K :=
  ProverAsm.Contract.Layout.tableFill e.trace.rows (imageOf e.mem)
    (ProverAsm.Model.Witness.Columns.gPowers (buildRunOf p e ks).span)
    (p.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray
    (ProverAsm.Contract.Layout.keccakInputsOf ks.lanes.toArray (2 ^ taus.getD opKeccak 0)) taus

/-- `cpu::build`: the landed model of the witness build (`Witness.Columns.build`) on the run's data.
Where that model fails, which is a panic of the Rust, the witness is empty. -/
def buildOf (chunk : Nat) (p : ProverAsm.Model.Shim.Program) (e : Orch.Execution T)
    (l : Orch.Layout T) (ks : Orch.Blocks) : Orch.Witness T :=
  let r := buildRunOf p e ks
  let w := (ProverAsm.Model.Witness.Columns.build chunk (buildFillOf p e ks l.taus) r
    (stackLayoutOf l)).getD ⟨#[], #[], #[]⟩
  ⟨w.q, (w.words.toList, w.inputs.toList), l, Nat.log2 e.mem.len,
    ⟨shape r.keccakRows, r.keccakRows⟩⟩

/-- One tree of `build_leaves` with `2^D` leaves: a leaf that the tree does not hold is `1`. -/
def treeOf (out : ProverAsm.Model.Bus.Leaves.TreeLeaves) (D : Nat) : Array E :=
  Array.ofFn (n := 2 ^ D) fun p ↦ ((out.values[p.1]?).join).getD 1

/-- `build_leaves`: the landed model's three trees, each read to the push side's depth. -/
def leavesOf : Leaves := fun P Q R cols bc w β ↦
  let sides := ProverAsm.Model.Bus.Leaves.busSides (P.map ProverAsm.Model.Bus.Leaves.ofBalanceBlock)
    (Q.map ProverAsm.Model.Bus.Leaves.ofBalanceBlock)
    (R.map ProverAsm.Model.Bus.Leaves.ofBalanceBlock) w.toArray β
  let D := (sides.headD default).2.1.mu
  let tree := fun s ↦ treeOf (ProverAsm.Model.Bus.Leaves.buildLeaves sides cols
    (ProverAsm.Model.Bus.Leaves.publicCols bc) s) D
  (tree 0, tree 1, tree 2)

/-- `mle_eval_par`: the multilinear of the stack, with zeros past its end. -/
def mleOf (q : Array K) (z : List E) : E :=
  mleK (Array.ofFn (n := 2 ^ z.length) fun i ↦ q.getD i 0) z

/-- **The callees of `cpu::prove`, fixed by definition**, for the run `run`. Each field is a landed
model. The four Keccak fields are placeholders, which `withKeccakModels` replaces. The run is a
parameter, as the entry's theorems have it (`oneRun`). Nothing here is chosen by a proof. -/
def codeCallees (run : RunOut) (chunk threads nLanes : Nat) (chunkOf : Nat → Nat) : Callees T where
  logBytecode p := ProverAsm.Model.Shim.log2Strict p.decoded.prog.length
  logMemLen m := Nat.log2 m.len
  rowCounts t := [t.rows.xor.size, t.rows.mul.size, t.rows.set.size, t.rows.deref.size,
    t.rows.jump.size, t.rows.keccak.size]
  executeWith _ _ _ := run
  layoutOf := layoutOfA id
  build := buildOf chunk
  committedSize w := (w.layout.placements.filterMap (·.map fun p ↦ 2 ^ p.variableCount)).sum
  columns w := (ProverAsm.Model.Witness.Columns.StackWitness.columns
    ⟨w.q, w.virt.1.toArray, w.virt.2.toArray⟩ (stackLayoutOf w.layout)).toList
  whirCommit := whirCommitA
  oodSample := oodSampleA mleOf
  proveBalance := proveBalanceA blockBal shimStacked leavesOf
  tableSumcheck := tableSumcheckA
  inputWeights _ := #[]
  fromCommitted _ _ _ := ⟨⟨0, 0⟩, [], 0, none⟩
  witnessProve _ _ _ := .ret ⟨[], []⟩
  writeCommitted _ _ := #[]
  openBatch := openBatchA threads nLanes chunkOf
  errorString _ := ""

/-- What the model leaves open and no result may depend on: the memory fill's chunk, the opening's
threads, lanes and chunks, and the bytes that fresh Keccak memory holds. -/
structure Free where
  chunk : Nat
  chunk_pos : 0 < chunk
  threads : Nat
  nLanes : Nat
  chunkOf : Nat → Nat
  freshW : ProverAsm.Model.KeccakGkr.Witness.Buf
  freshR : ProverAsm.Model.KeccakGkr.Witness.Buf

/-- The fixed callees with the Keccak models. `committed` is what the buffer of `write_committed`
holds before the call, and the length `0` leaves its words past the states as they were. -/
def Free.callees (v : Free) (run : RunOut) (committed : ProverAsm.Model.KeccakGkr.Witness.Buf) :
    Callees T :=
  withKeccakModels (codeCallees run v.chunk v.threads v.nLanes v.chunkOf) committed 0 v.freshW
    v.freshR

/-! ## A run that halts -/

/-- **A valid input whose execution has a witness**, with `start`'s program and the serial walk.
`Exec.execute` returns `t`, so `t` is not an arbitrary valid execution. -/
structure Halts (x : Input) (program : ProverAsm.Model.Shim.Program)
    (m : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit)
    (t : Semantics.Execution x.prog) (W : LeanVM.Prover.Witness) : Prop where
  valid : ValidInput x
  started : StartProgram x program
  serial : SerialRun x program m y es
  executed : x.execution = .ok t
  witness : witness? x.prog x.input t = some W
  rate : 1 ≤ x.rho ∧ x.rho ≤ 4

/-- The published run of the serial walk, as `execute_with` returns it. -/
def haltRun (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) :
    RunOut :=
  (.ok (serialExec program y es), ⟨y.2.2.toList⟩)

/-- The witness that `cpu::build` makes of this run. It does not depend on `committed`. -/
def haltWitness (v : Free) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (y : WalkState GPow) (es : List Emit) : Orch.Witness T :=
  witnessOfRun (v.callees (haltRun program y es) fun _ ↦ 0) program program.decoded.witness
    (x.input.word0, x.input.word1) (serialExec program y es)

/-- **The fixed callees for this run.** `write_committed` writes `50` of the `64` slots of
`q_keccak`, and the tables' fill writes the others later. `KeccakBuildA.column` compares all `64`,
so the buffer that `write_committed` gets has to hold the later words in the others. In the build's
model (`Witness.Columns.build`) those slots are not written yet at that point. With other words
there the premise is false. -/
def haltCallees (v : Free) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (y : WalkState GPow) (es : List Emit) : Callees T :=
  v.callees (haltRun program y es)
    (ProverAsm.Model.KeccakGkr.Witness.colBuf (qKeccakOf (haltWitness v x program y es)))

/-! ## The four texts -/

/-- **Draft 1, for `SegExecutesAs`.** Callees that return the published run of the serial walk, or
its error, are a run of the model with segments, for some number of threads. The number is not the
machine's: with the machine's number the model can reserve more pages than the serial run has. The
machine's own run is related to the serial walk by `runExec_same`, which allows for those pages. -/
def SegmentRunSupplied : Prop :=
  ∀ (Block : Type) (C : Callees (EntryTypes RunTrace Block)) (x : Input)
    (program : ProverAsm.Model.Shim.Program), ValidInput x → StartProgram x program →
    let result := C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)
    ((∃ m y es, SerialRun x program m y es ∧ result = (.ok (serialExec program y es), ⟨y.2.2.toList⟩)) ∨
      ∃ e, RunFails x program e ∧ result.1 = .error e) →
    ∃ threads, SegExecutesAs C GPow (onePlan program) threads program program.decoded.witness
      (x.input.word0, x.input.word1)

/-- **Draft 2, for `ModelsA`.** The fixed callees meet it, for every run and every free value. -/
def ModelsSupplied : Prop :=
  ∀ (v : Free) (run : RunOut) (committed : ProverAsm.Model.KeccakGkr.Witness.Buf),
    ModelsA (v.callees run committed) id blockBal shimStacked leavesOf mleOf v.threads v.nLanes v.chunkOf

/-- **Draft 3, for `RunARest`.** On a run that halts with a witness, the fixed callees meet the
run's facts: sizes, rows, columns, stack, and the shape facts of the witness. `LayoutFits` and
`KeccakBuildA` are the two premises beside it in `modelProve_eq_specProve_all`. The witness `W` is
the specification's and `C` does not mention it, so the equations are not true by definition. -/
def RunSupplied : Prop :=
  ∀ (v : Free) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (m : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit)
    (t : Semantics.Execution x.prog) (W : LeanVM.Prover.Witness), Halts x program m y es t W →
    let C := haltCallees v x program y es
    let w := haltWitness v x program y es
    LayoutFits C program (serialExec program y es) ∧
      RunARest C leavesOf v.threads x.prog t W (serialExec program y es) w x.rho ∧
      KeccakBuildA C w ⟨y.2.2.toList⟩ W (W.rows.getD opKeccak 0)

/-- **Draft 4, in the place of `ModelComputesProve`.** On a run that halts with a witness, the model
of `cpu::prove` with the fixed callees returns a script, and the specification's prover is the run
of that script, over each permutation in each monad. It speaks of the executions that `Exec.execute`
returns. It does not speak of every valid choice: a valid execution need not come from any advice,
and then the pinned code has no run for it. With Keccak-f[1600] in `Id` it gives the entry's bytes
(`hScript` of `proveBytes_spec`). C11.12 takes the completeness of the specification's prover and
does not need more. -/
def ExecutedModelIsProver : Prop :=
  ∀ (v : Free) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (m : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit)
    (t : Semantics.Execution x.prog) (W : LeanVM.Prover.Witness), Halts x program m y es t W →
    let C := haltCallees v x program y es
    ∃ S stats,
      Orch.prove C program program.decoded.witness (x.input.word0, x.input.word1) x.rho =
        .ok (S, stats) ∧
      ∀ {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState),
        LeanVM.Prover.prove F x.prog x.input t x.rho = ProverEnd.runModel F x.prog x.input S

end ProverFv.Drafts.C11Beyond
