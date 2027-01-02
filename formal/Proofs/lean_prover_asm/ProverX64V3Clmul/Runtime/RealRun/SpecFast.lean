module

public import Spec.Prover.Prove
public import Spec.Prover.Run
public import Spec.Prover.Witness
public import Spec.Verifier.RingSwitch
public import Bridge.ProverAsm.Statement.Transcript.Layout
public import ProverAsm.Model.Merkle.Builder
public import ProverAsm.Model.KeccakGkr.Stage.LayerAt
public import ProverAsm.Bus.X64.Balance.Stages
public import ProverAsm.Model.KeccakGkr.Stage.Follows
public import ProverAsm.Model.KeccakGkr.Stage.OpenAt
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import Bridge.ProverAsm.Statement.Whir.Spec
public import Fast.FieldCopy
public import Fast.Keccak
public import Fast.Copy
public meta import Fast.Copy

/-!
# The specification and the models that the rows run, compiled with the fast forms

A row's checks compute the specification's own states. Each definition that they run and that reaches a slow form of the statement is copied here once (`Fast/Copy.lean`).
A file whose checks run one imports this module: only then does its compiled code call the copies.
-/

@[expose] public section

fast_copy_modules Spec Bridge.ProverAsm ProverAsm.Model ProverAsm.Bus ProverX64V3Clmul.KeccakGkr.Prove.Contract

end
