import ProverEnd.Complete
import ProverAsm.Model.End.Shim
import ProverAsm.Model.Bus.Leaves.BalanceBlocks
import ProverAsm.Contract.Prove.FaultRun
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal

/-!
# C11.10: the prover's model against the specification, on the executions of the executor

- `ExecutedModelIsProver`: the text in the place of `ProverEnd.ModelComputesProve`. The maintainer approved this replacement on 31 December 2026,
  and proofs may rest on the text.
- `ExecutedModelCompleteness`: `ProverEnd.modelCompleteness` for the same executions.

**Neither text has a proof yet.** `ModelComputesProve` has two defects. It is circular: it speaks of any script `S`, and the specification's own
script meets it. It is too wide: it speaks of every valid execution, also of one that no advice makes the executor return, and there the prover's
model has nothing to say. Here the script is the one that a fixed model of the prover returns, and the execution is the one that `Exec.execute`
returns.

The model is fixed by `codeCallees`: each callee is a landed model, given by definition. A user of the texts chooses only what the model leaves open
(`Free`).
-/

namespace Deployment.C11.Target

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
threads, lanes and chunks, the bytes that fresh Keccak memory holds, and what the buffer of
`write_committed` holds before the call, with its length. -/
structure Free where
  chunk : Nat
  chunk_pos : 0 < chunk
  threads : Nat
  nLanes : Nat
  chunkOf : Nat → Nat
  freshW : ProverAsm.Model.KeccakGkr.Witness.Buf
  freshR : ProverAsm.Model.KeccakGkr.Witness.Buf
  committed : ProverAsm.Model.KeccakGkr.Witness.Buf
  len : Nat

/-- The fixed callees with the Keccak models, for the run `run`. -/
def Free.callees (v : Free) (run : RunOut) : Callees T :=
  withKeccakModels (codeCallees run v.chunk v.threads v.nLanes v.chunkOf) v.committed v.len v.freshW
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

/-! ## The script -/

/-- **C11.10, the prover's model is the specification's prover.** For each run that halts with a witness, the fixed model of `cpu::prove` returns a
script `S`, and the specification's `prove` is the run of `S` from the sponge's seed, over every permutation in every monad.

- **Date and source:** 31 December 2026. The maintainer approved this text in the place of `ProverEnd.ModelComputesProve`, which is circular and too
  wide (see the file's head).
- **Premises:** `Halts`: a valid input, the program that `start` makes, the end of the serial walk, the execution of `Exec.execute`, its witness and
  a rate from `1` to `4`.
- **The witness premise removes no input that the prover accepts.** This is by reading, no theorem says it yet. On a valid input with an execution,
  `witness?` is `some` exactly when the stack has at most `2 ^ 30` words (`witness?_isSome_iff`). For a larger stack the prover returns
  `WitnessOutOfRange`, and the specification gives no proof.
- **What it does not say:** anything of a valid execution that the executor does not return, and nothing of the machine code.
- **Not proved.** With Keccak-f[1600] in `Id` it gives the premise `hScript` of `proveBytes_spec`. -/
def ExecutedModelIsProver : Prop :=
  ∀ (v : Free) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (m : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit)
    (t : Semantics.Execution x.prog) (W : LeanVM.Prover.Witness), Halts x program m y es t W →
    ∃ S stats,
      Orch.prove (v.callees (haltRun program y es)) program program.decoded.witness
        (x.input.word0, x.input.word1) x.rho = .ok (S, stats) ∧
      ∀ {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState),
        LeanVM.Prover.prove F x.prog x.input t x.rho = ProverEnd.runModel F x.prog x.input S

/-! ## Completeness -/

/-- **`S` is the script of the prover's model for the choice `c`**: some advice makes `Exec.execute` return
the execution of `c`, the run has a witness, and the model of `cpu::prove` returns `S`. -/
def IsModelScript (v : Free) (c : CompletenessChoice) (S : Script Unit) : Prop :=
  ∃ (adv : Exec.Advice) (program : ProverAsm.Model.Shim.Program) (m : ProverAsm.Model.Execute.Mem GPow)
    (y : WalkState GPow) (es : List Emit) (W : LeanVM.Prover.Witness) (stats : Stats),
    Halts ⟨c.program, adv, c.input, c.ρ⟩ program m y es c.execution W ∧
      Orch.prove (v.callees (haltRun program y es)) program program.decoded.witness
        (c.input.word0, c.input.word1) c.ρ = .ok (S, stats)

/-- A choice that the prover's model answers: its execution is the one that `Exec.execute` returns for some
advice, with a witness, at a rate from `1` to `4`. -/
def Executed (v : Free) (c : CompletenessChoice) : Prop := ∃ S, IsModelScript v c S

open Classical in
/-- The completeness experiment with the model's script on the executed choices, and the specification's
prover on the others, which the event does not count. -/
noncomputable def executedExperiment (v : Free) (S : CompletenessChoice → Script Unit)
    (adversary : CompletenessAdversary) : Rpm.Comp (CompletenessChoice × Bool) := do
  let choice ← adversary
  let accepted ← proveAndVerify Rpm.queryPermutation choice.program choice.input
    (if Executed v choice then
      ProverEnd.runModel Rpm.queryPermutation choice.program choice.input (S choice)
    else LeanVM.Prover.prove Rpm.queryPermutation choice.program choice.input choice.execution choice.ρ)
  return (choice, accepted)

/-- **C11.10, the prover's model is complete.** An adversary of cost at most `Q` chooses an execution that `Exec.execute` returns for some advice. The
verifier rejects the proof of the prover's model, or the model makes none, with probability at most `completenessBound Q`.

- **Date and source:** 31 December 2026. It is `ProverEnd.modelCompleteness` for the choices of `ExecutedModelIsProver`: the old theorem asks for
  `ModelComputesProve`, so nobody can use it with the new text. The maintainer approved the new text; this consequence was not put to him apart.
- **Premises:** on each executed choice `S` is a script that the prover's model returns, and the query bound. Such an `S` exists, as `Executed` asks
  for one script for each such choice.
- **What it does not say:** the bound is over a random permutation, as in `Completeness`. It says nothing of Keccak-f[1600], and it does not count a
  valid choice that is not `Executed`.
- **Not proved.** -/
def ExecutedModelCompleteness : Prop :=
  ∀ (v : Free) (S : CompletenessChoice → Script Unit), (∀ c, Executed v c → IsModelScript v c (S c)) →
    ∀ (adversary : CompletenessAdversary) (Q : Nat),
      adversary.QueryCostAtMost Rpm.permutationCallCost Q →
      Rpm.Pr (Rpm.run (executedExperiment v S adversary))
        (fun outcome ↦ Executed v outcome.1 ∧ outcome.2 = false) ≤ completenessBound Q

end Deployment.C11.Target
