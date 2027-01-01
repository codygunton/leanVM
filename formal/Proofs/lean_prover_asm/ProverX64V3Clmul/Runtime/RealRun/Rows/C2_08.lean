module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
public import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateShim

/-!
# C2.08: the placed direct calls of the keccak matrix

`Deployment.C2.Target.C208PlacedMatrix`. The text says of each row of its list `callRows` (private to its file; `callRows` below is a copy of its caller, callee, label and occurrence, without the assembly line): the
`occurrence`-th direct call of `label` in the caller is at a directive `i`, and for each placement `kc` of the caller and `kt` of the callee on a host, the directive `kc + i` of the host's program is that call, and the label's address is the callee's.

The statement has one premise, `row ∈ callRows`, and has no state of a run in it. The row checks its conclusion on the record's host, which the record's layout makes (`Host.prog` and the addresses of the labels are the process's), for each of the rows of the copy: a check of
the host, not of a state. `mem` is by construction: the row is each of the copy's.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverX64V3Clmul ProverAsm.Statement.Keccak

@[expose] public section

/-- The target's `directCall`. -/
def directCall (d : Directive) (l : Kraken.Label) : Bool :=
  d == .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) ||
  d == .instr (.regular .W64 .W64 (.call (.rel (.label l))))

/-- A row of the target's `callRows`. -/
structure CallRowCopy where
  caller : List Directive
  callee : List Directive
  label : Kraken.Label
  occurrence : Nat

/-- A copy of the target's `callRows`. -/
def callRowsCopy : List CallRowCopy :=
  [⟨Commit.MerkleBuilderNew.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0⟩,
   ⟨Keccak.LanesHashManyFromStateUninit.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0⟩,
   ⟨Keccak.LanesHashManyFromStateUninit.code, Keccak.Keccak256KeccakF.code, keccakFSym, 1⟩,
   ⟨Commit.LeafHasherHash.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0⟩,
   ⟨Commit.LeafHasherHash.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 1⟩,
   ⟨Commit.MerkleBuilderAbsorb.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0⟩,
   ⟨Commit.MerkleBuilderComplete.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0⟩,
   ⟨Commit.MerkleBuilderComplete.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 1⟩,
   ⟨Commit.MerkleBuilderAbsorb.code, Commit.LeafHasherHash.code, leafHashSym, 0⟩,
   ⟨Commit.MerkleBuilderAbsorb.code, Commit.LeafHasherHash.code, leafHashSym, 1⟩,
   ⟨Transcript.ProverStateGrind.code, Keccak.LanesFirstNonce.code, firstNonceSym, 0⟩,
   ⟨Transcript.ProverStateGrind.code, Keccak.LanesFirstNonce.code, firstNonceSym, 1⟩,
   ⟨Transcript.FiatShamirProverFiatShamirStateClosure0.code, Keccak.LanesFirstNonce.code, firstNonceSym, 0⟩,
   ⟨KeccakGkr.RunClosure1Closure0.code, Keccak.WitnessXor.code, linearSym, 0⟩,
   ⟨Witness.Closure0Closure2.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0⟩,
   ⟨KeccakGkr.WitnessBlockLanesInto.code, Keccak.WitnessXor.code, linearSym, 0⟩,
   ⟨Whir.LigeroWitnessOpen.code, Commit.LeafHasherHash.code, leafHashSym, 0⟩,
   ⟨Whir.LigeroWitnessOpen.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0⟩,
   ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0⟩,
   ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, Commit.LeafHasherHash.code, leafHashSym, 0⟩,
   ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0⟩,
   ⟨KeccakGkr.WitnessWitnessClosure0.code, Keccak.WitnessXor.code, linearSym, 0⟩,
   ⟨Transcript.FiatShamirProverFiatShamirStateShim.code, Keccak.LanesFirstNonce.code, firstNonceSym, 0⟩]

/-- The conclusion of the text for one row, on the host. -/
def matrixRowHolds [Host] (r : CallRowCopy) : Bool :=
  match placeOf r.caller, placeOf r.callee with
  | some kc, some kt =>
    match ((r.caller.zipIdx.filter fun p ↦ directCall p.1 r.label)[r.occurrence]?).map Prod.snd with
    | some i => (match Host.prog[kc + i]? with | some d => directCall d r.label | none => false) && decide (Kraken.label! r.label = Host.addrOf kt)
    | none => false
  | _, _ => false

def rowC2_08 : Row where
  id := "C2.08"
  thm := "Deployment.C2.Target.C208PlacedMatrix"
  work := ["C2.08"]
  stops := []
  premises := [
    .notChecked "mem" "a statement on the model: the row is each row of the list (the check below takes the copy's)",
    { name := "+ the conclusion for each row of callRows, on the record's host", check := fun c ↦ c.onHost fun h ↦ letI : Host := h
        (verdictOf (callRowsCopy.all matrixRowHolds) "a row's call or label is not as the text says",
          s!"{callRowsCopy.length} rows; failing: {(callRowsCopy.zipIdx.filter fun p ↦ !matrixRowHolds p.1).map (·.2)}") } ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
