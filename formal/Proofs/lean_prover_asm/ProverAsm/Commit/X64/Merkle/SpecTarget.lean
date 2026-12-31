import ProverAsm.Commit.X64.Merkle.Spec
import ProverAsm.Heavy

/-!
# C5.02's target against `new_spec`

`Deployment.C5.Target.C502` is the statement of `ProverAsm.Commit.X64.Merkle.new_spec`, under its file's opens, so that
theorem proves it (`c502`). No text was fixed in advance for this row.
-/

namespace Deployment.C5.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Commit.MerkleBuilderNew

/-- C5.02 — `MerkleBuilder::new`. The text was not fixed in advance: it repeats the landed statement.
Scope: "The conditional Merkle constructor. Does not prove the caller's transform windows."
Covered: the statement is `MerkleBuilder::new`'s contract (`NewSpec`) from its placed code and the contracts of
`malloc`, `calloc` and `keccak_f`. -/
def C502 [Host] : Prop :=
  ∀ {k : Nat}, Placed code k → Kraken.label! newLabel = Host.addrOf k →
    ∀ {rt : Runtime} {S Srt lanes : Nat}, 608 + ProverAsm.Commit.X64.Merkle.Sc Srt ≤ S → MallocSpec rt Srt →
      CallocSpec rt Srt → ProverAsm.Statement.Keccak.KeccakFSpec → NewSpec rt S lanes

/-- **`new`'s contract**, in the row's target. -/
theorem c502 [Host] : Deployment.C5.Target.C502 := ProverAsm.Commit.X64.Merkle.new_spec

#guard_axioms C502
#guard_axioms c502

end Deployment.C5.Target
