import ProverEnd.Complete
import ProverAsm.Model.End.Shim
import ProverAsm.Model.Bus.Leaves.BalanceBlocks
import ProverAsm.Contract.Prove.FaultRun
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverAsm.Heavy
import LeanVM.Prover.Witness
import Common.Probability
import LeanVM.Protocol.ExperimentRpm
import LeanVM.Protocol.EndToEnd.Complete.Rpm

/-!
# C11.10: the prover's model against the specification, on the executions of the executor

- `ExecutedModelIsProver`: the text in the place of `ProverEnd.ModelComputesProve`. The maintainer approved this replacement on 31 December 2026,
  and proofs may rest on the text.
- `ExecutedModelCompleteness`: `ProverEnd.modelCompleteness` for the same executions.

**The first text has no proof yet**, and the second is proved from it (`executedModelCompleteness_of`). `ModelComputesProve` has two defects. It is circular: it speaks of any script `S`, and the specification's own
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

/-- **A run of the prover for the choice `c`**: an advice with which `Exec.execute` returns the execution of `c`, the program that `start` makes, the
end of the serial walk and the witness. Nothing here speaks of the prover's model. -/
structure ExecutedRun (c : CompletenessChoice) where
  adv : Exec.Advice
  program : ProverAsm.Model.Shim.Program
  mem : ProverAsm.Model.Execute.Mem GPow
  walk : WalkState GPow
  emits : List Emit
  witness : LeanVM.Prover.Witness
  halts : Halts ⟨c.program, adv, c.input, c.ρ⟩ program mem walk emits c.execution witness

/-- The executor returns the execution of the choice for some advice, with a witness, at a rate from `1` to `4`. -/
def Executed (c : CompletenessChoice) : Prop := Nonempty (ExecutedRun c)

/-- A prover: the script that it gives for a run, or nothing. -/
abbrev RunProver : Type := (c : CompletenessChoice) → ExecutedRun c → Option (Script Unit)

/-- **The prover's model on a run**: the script of `Orch.prove`, or nothing where it returns an error. -/
def modelScript (v : Free) : RunProver := fun c r ↦
  match Orch.prove (v.callees (haltRun r.program r.walk r.emits)) r.program r.program.decoded.witness (c.input.word0, c.input.word1) c.ρ with
  | .ok (S, _) => some S
  | .error _ => none

/-- The proof that a script gives. Without a script there is no proof. -/
def proofFrom {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState) (c : CompletenessChoice) :
    Option (Script Unit) → M (Option Proof)
  | some S => ProverEnd.runModel F c.program c.input S
  | none => pure none

open Classical in
/-- **The completeness experiment for the prover `P`.** On an executed choice `P` makes the proof, from the run that `R` picks. The other choices are
not counted; there the specification's prover stands. -/
noncomputable def executedExperiment (P : RunProver) (R : ∀ c, Executed c → ExecutedRun c) (adversary : CompletenessAdversary) :
    Rpm.Comp (CompletenessChoice × Bool) := do
  let choice ← adversary
  let accepted ← proveAndVerify Rpm.queryPermutation choice.program choice.input
    (if h : Executed choice then proofFrom Rpm.queryPermutation choice (P choice (R choice h))
    else LeanVM.Prover.prove Rpm.queryPermutation choice.program choice.input choice.execution choice.ρ)
  return (choice, accepted)

/-- **The prover `P` is complete on the executed choices**, whichever run `R` picks for each: an executed choice whose proof the verifier rejects, or
for which `P` makes no proof, has probability at most `completenessBound Q`. -/
def CompleteOnExecuted (P : RunProver) : Prop :=
  ∀ (R : ∀ c, Executed c → ExecutedRun c) (adversary : CompletenessAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (executedExperiment P R adversary)) (fun outcome ↦ Executed outcome.1 ∧ outcome.2 = false) ≤ completenessBound Q

/-- **C11.10, the prover's model is complete.** An adversary of cost at most `Q` chooses an execution that `Exec.execute` returns for some advice. The
verifier rejects the proof of the prover's model, or the model makes none, with probability at most `completenessBound Q`.

- **Date and source:** 31 December 2026. It is `ProverEnd.modelCompleteness` for the choices of `ExecutedModelIsProver`: the old theorem asks for
  `ModelComputesProve`, so nobody can use it with the new text. The project's coordinator approved it as a consequence of the approved text.
- **A model that fails counts as rejected.** Which choices count (`Executed`) says nothing of the model, and a model that returns an error makes no
  proof. `ExecutedModelCheck.lean` shows that a prover that does nothing does not meet this text, nor does one with the empty script.
- **The run is not unique.** Two advices can give one execution. The text holds for every way to pick the run (`R`).
- **What it does not say:** the bound is over a random permutation, as in `Completeness`. It says nothing of Keccak-f[1600], and it does not count a
  valid choice that is not `Executed`.
- **Proved from `ExecutedModelIsProver`**, which has no proof yet (`executedModelCompleteness_of`). -/
def ExecutedModelCompleteness : Prop := ∀ v : Free, CompleteOnExecuted (modelScript v)

/-- **The prover `P` is the specification's prover on the executed choices**: `ExecutedModelIsProver` for any prover. -/
def ProverOnExecuted (P : RunProver) : Prop :=
  ∀ (c : CompletenessChoice) (r : ExecutedRun c), ∃ S, P c r = some S ∧
    ∀ {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState),
      LeanVM.Prover.prove F c.program c.input c.execution c.ρ = ProverEnd.runModel F c.program c.input S

theorem executedModelIsProver_iff : ExecutedModelIsProver ↔ ∀ v : Free, ProverOnExecuted (modelScript v) := by
  constructor
  · intro h v c r
    obtain ⟨S, stats, h1, h2⟩ := h v _ _ _ _ _ _ _ r.halts
    refine ⟨S, ?_, h2⟩
    unfold modelScript
    rw [h1]
  · intro h v x program m y es t W hx
    obtain ⟨S, h1, h2⟩ := h v ⟨x.prog, x.input, t, x.rho⟩ ⟨x.adv, program, m, y, es, W, hx⟩
    unfold modelScript at h1
    split at h1
    · next S' stats h3 => exact ⟨S', stats, h3, by obtain rfl := Option.some.inj h1; exact h2⟩
    · exact absurd h1 (by simp)

/-- An executed choice is a valid one. -/
theorem Executed.valid {c : CompletenessChoice} (h : Executed c) : c.Valid := by
  obtain ⟨r⟩ := h
  have hw := (isSome_witness?_iff c.program c.input c.execution).1 (Option.isSome_iff_exists.2 ⟨_, r.halts.witness⟩)
  exact ⟨hw.1, hw.2, r.halts.rate⟩

/-- **A prover that is the specification's on the executed choices is complete there.** -/
theorem ProverOnExecuted.complete {P : RunProver} (hP : ProverOnExecuted P) : CompleteOnExecuted P := by
  intro R adversary Q hQ
  have e : executedExperiment P R adversary = completenessExperiment adversary := by
    unfold executedExperiment completenessExperiment
    congr 1
    funext c
    split_ifs with hc
    · obtain ⟨S, h1, h2⟩ := hP c (R c hc)
      rw [h1, h2]
      rfl
    · rfl
  rw [e]
  exact (Rpm.Pr_mono _ fun _ h ↦ ⟨h.1.valid, h.2⟩).trans (completeness_of_vcv completeness_holds_vcv adversary Q hQ)

/-- **The model's completeness follows from the approved text.** -/
theorem executedModelCompleteness_of (h : ExecutedModelIsProver) : ExecutedModelCompleteness :=
  fun v ↦ (executedModelIsProver_iff.1 h v).complete

#guard_axioms executedModelIsProver_iff
#guard_axioms executedModelCompleteness_of

end Deployment.C11.Target
