import ProverAsm.Contract.Whir.PcsOpen
import ProverAsm.Bus.X64.Balance.Stages
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Model.Bus.Stages
import ProverAsm.Model.Table.Prove
import ProverAsm.Model.Orch.Phases
import ProverAsm.Model.OrchA.Pcs
import ProverAsm.Model.Transcript.Prover
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Heavy

/-!
# The values of Prove's run, without the machine

The specification's run from the bus to the opening, in the stages of the code: `BusStart`, `TablesRun`, `DrawsRun`, `KeccakRun`, with the claims that the opening takes. And the two facts on them that the join takes as premises: `OpeningAccepted` and `RunIsProof`. Both are proved in the package `prover_end` (`ProverEnd/Values/EndTarget.lean`), which gives them to the join (`ProverEnd/ProveFromRows.lean`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Contract.Prove
open ProverAsm.Statement.Whir (DataBufs StackClaimsAt pointOf Accepts)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.KeccakGkr.Stage (stageWitness stageLayer toGkrOutputClaim toGkrShape)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Transcript (proveFrom)
open ProverAsm.Contract.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **The specification's state where the bus starts**, for the input `x`: the execution's witness `W`, and after the sizes, the stack's commitment and the out-of-domain value (`opened`) the point and
value `z` and the transcript `ps`.

That this is the state of the specification's own prover beside its verifier is `opened_spec`, for a verifier that reads the sizes, the commitment and the out-of-domain value, and goes on.
`verifyExecution` is one: `ProverEnd.Values.proof_front`. -/
def BusStart (x : ProverAsm.Statement.Input) (W : Witness) (z : List E × E) (ps : ProverAsm.Model.Transcript.ProverState) : Prop :=
  (∃ t, x.execution = .ok t ∧ witness? x.prog x.input t = some W) ∧
    opened keccakF1600 W x.rho (W.layout.stackLog - 6 + x.rho) (.new keccakF1600 (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog)) (LeanVM.publicInputDigest x.input)) = some (z, ps)

/-! ## The specification's run -/

/-- **What the specification's prover has after the table sumcheck**, for the witness `W`: the out-of-domain point and value `z`; the transcript `ps` and the sponge `sp0` where the bus starts; the bus's state `s` and the
challenge `xi`; the sumcheck's point `chi`, and the six tables `ts`. `a` names the layout and the columns as the bus has them. -/
structure LateVals where
  W : Witness
  z : List E × E
  ps : ProverAsm.Model.Transcript.ProverState
  sp0 : Sponge
  a : BalanceArgs
  s : BusState
  xi : E
  chi : List E
  ts : List TableInputData

/-- The tables' points and column values, in the specification's form. -/
def LateVals.evals (v : LateVals) : List (List E × List E) := v.ts.map (tableClaim v.chi)

/-- The bus's claims. -/
def LateVals.busClaims (v : LateVals) : List ColumnClaim := (busProofOf v.a v.s).claims

/-- **The run up to the end of the table sumcheck**: from the bus's start, over the bus, the draw of `ξ` and the sumcheck; `sp` the sponge after it, `bytes` what it sent. -/
structure TablesRun (x : ProverAsm.Statement.Input) (v : LateVals) (sp : Sponge) (bytes : List UInt8) : Prop where
  start : BusStart x v.W v.z v.ps
  sponge : ProverAsm.Model.Transcript.Holds v.ps.fs v.sp0
  data : v.a.L = v.W.layout ∧ v.a.colsA = v.W.cols
  tables : v.ts.map ProverAsm.Contract.Bus.toInput = busInputs v.a v.s v.xi
  run : transcriptRun ((tableStart v.a.L v.a.colsA).bind fun y ↦ (tableSumcheckA y.1.point v.ts).bind fun c ↦ .ret (y, c)) v.sp0 =
    some (((v.s, v.xi), v.chi, v.ts.flatMap fun t ↦ (tableClaim v.chi t).2), sp, bytes)

/-- **The claim on the Keccak table's output** (`keccak_output_claim`) at the seven challenges `zs`: its point, the weights of the output's bits, the claimed value, and the weights on the committed block. -/
def outputAt (zs : List E) (evals : List (List E × List E)) : ProverAsm.Model.Orch.OutputClaim :=
  let c := evals.getD opKeccak default
  let w := (eqTable zs).toList
  let out := w.take keccakOutputWords
  ⟨c.1, keccakOutputWeights out, (List.zipWith (· * ·) out ((c.2.drop keccakOut).take keccakOutputWords)).foldl (· + ·) 0,
    ProverAsm.Model.KeccakGkr.Stage.inputWeights ((w.drop keccakInputBase).take keccakInputWords)⟩

/-- **The draws after the table sumcheck**: the public input's challenge `r_pi`, then seven challenges for the output claim. Nothing is sent. -/
def lateDraws (evals : List (List E × List E)) : Script (E × ProverAsm.Model.Orch.OutputClaim) :=
  Script.sampleE.bind fun r ↦ (Script.sampleN keccakWordBits).map fun zs ↦ (r, outputAt zs evals)

/-- **The run up to the Keccak reduction**: the tables' run, then the draws `r` and the output claim `o`. -/
def DrawsRun (x : ProverAsm.Statement.Input) (v : LateVals) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp : Sponge) (bytes : List UInt8) : Prop :=
  ∃ sp1, TablesRun x v sp1 bytes ∧ transcriptRun (lateDraws v.evals) sp1 = some ((r, o), sp, [])

/-- The steps of the Keccak table. -/
def keccakSteps (W : Witness) : Nat := W.rows.getD opKeccak 0

/-- The committed column `q_keccak`. -/
def keccakColumn (W : Witness) : Array K := W.cols.getD qkeccak #[]

/-- **The Keccak reduction** (`Witness::prove`), on the witness that `from_committed` makes of the committed column.

The model's buffer starts at `0`, as in `from_committed`'s contract (`FromCommittedPost`): the callee writes each word of the extent and of the padding, so the memory that `Witness::prove` reads is this witness, and no word
of it is left to the allocator. The layers do not depend on the start values in any case (`layerEnds_of`, for each `fresh`). -/
def keccakScript (W : Witness) (o : ProverAsm.Model.Orch.OutputClaim) : Script ProverAsm.Model.KeccakGkr.Opening :=
  (stageWitness (keccakSteps W) (keccakColumn W) fun _ ↦ 0).prove stageLayer (keccakColumn W) (toGkrOutputClaim o)

/-- **The run up to the opening**: the draws' run, then the Keccak reduction with its opening `op` of `q_keccak`. -/
def KeccakRun (x : ProverAsm.Statement.Input) (v : LateVals) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (op : ProverAsm.Model.KeccakGkr.Opening) (sp : Sponge) (bytes : List UInt8) : Prop :=
  ∃ sp1 b1 b2, DrawsRun x v r o sp1 b1 ∧ transcriptRun (keccakScript v.W o) sp1 = some (op, sp, b2) ∧ bytes = b1 ++ b2

/-- **The claims that the opening takes** (`finish_claims`), in the specification's own order: the bus's, each table's on its committed columns, and the three of the public input at `r`; less those on the Keccak table's
virtual columns, which the Keccak reduction takes. -/
def openingClaims (x : ProverAsm.Statement.Input) (v : LateVals) (r : E) : List ClaimDesc :=
  ((v.busClaims ++ tableColumnClaims v.evals ++ ProverAsm.Model.Orch.publicClaimsAt v.W.layout (LeanVM.publicInputDigest x.input) r).filter fun c ↦ decide (c.column ∉ keccakVirtualColumns)).map (.column v.W.layout)

/-! ## The opening's run -/

/-- The executable state stores the next permutation input, rather than the verifier's pending list. -/
def transcriptState (sp : Sponge) (proof : List UInt8) (openings : List (List UInt8)) : ProverAsm.Model.Transcript.ProverState :=
  ⟨⟨duplexInput sp, sp.pending.length, sp.ground⟩, proof, openings⟩

/-- The result of the specification's opening from the call with the arguments `a`. -/
def openingRun (a : PcsOpenArgs) : Option ProverAsm.Model.Transcript.ProverState := proveFrom keccakF1600 a.program (some a.script) (transcriptState a.sponge a.proof a.openings) a.trees

/-! ## The two facts on values -/

/-- **What the opening's call has of the specification**: the run up to there, and the arguments that are those of the witness's stack and of the claims. No machine state is in it. -/
structure OpeningValues (x : ProverAsm.Statement.Input) (v : LateVals) (e : E) (o : ProverAsm.Model.Orch.OutputClaim) (op : ProverAsm.Model.KeccakGkr.Opening) (sp : Sponge) (bytes : List UInt8) (a : PcsOpenArgs) : Prop where
  run : KeccakRun x v e o op sp bytes
  stack : ProverAsm.Model.OrchA.StackCut a.stack.toArray v.W.stack v.W.layout.stackLog
  size : a.μ = v.W.layout.stackLog ∧ a.ρ = x.rho ∧ a.layout = v.W.layout
  lanes : a.layout.stackLanes = a.nLanes
  ood : (a.z, a.v) = v.z
  claims : a.rest = openingClaims x v e ∧ a.rest.length < maxStackedClaims
  ring : a.point = op.point ∧ a.slices = op.slices
  transcript : a.sponge = sp ∧ a.proof = v.ps.proof ++ bytes ∧ a.openings = []

/-- **C11.08: the verifier accepts the opening's script** at these values: each claim is true of the stack's columns. It is a fact of the specification. Proof: `ProverEnd.Values.openingAccepted`. -/
def OpeningAccepted : Prop := ∀ x v e o op sp bytes a, ValidInput x → x.RateOk → OpeningValues x v e o op sp bytes a → Accepts a.program (some a.script) a.sponge a.trees

/-- **C11.10: the stages' runs are the specification's prover**: its proof is the bytes sent up to the opening and those of the opening, with the openings of the trees at the end; and it makes none where the opening makes none. It is a fact of the specification and of its script. Proof: `ProverEnd.Values.runIsProof`. -/
def RunIsProof : Prop := ∀ x v e o op sp bytes a, ValidInput x → x.RateOk → OpeningValues x v e o op sp bytes a → x.proof = (openingRun a).map ProverAsm.Model.Transcript.ProverState.intoProof

end ProverX64V3Clmul.Shim.ProveJoin.Rows
