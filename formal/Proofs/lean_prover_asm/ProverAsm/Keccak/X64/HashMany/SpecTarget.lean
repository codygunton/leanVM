import ProverAsm.Keccak.X64.HashMany.Spec
import ProverAsm.Heavy

/-!
# C2.03, C2.03:confined: the landed statement as the target

No text was fixed in advance for C2.03, C2.03:confined. `Deployment.C2.Target.<name>` repeats the statement of the
landed theorem of the same name (`hash_many_spec_placed`, `hash_many_specIn`), which proves it (`<name>_holds`).
-/

namespace Deployment.C2.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Keccak

/-- C2.03. The text was not fixed in advance: it repeats the landed statement.

Hashes a batch from the represented start state under the placed code and copy contract. Each real caller still owes its
buffer and runtime facts.

The statement covers it: from the two placements and `memcpy`'s contract, `HashManySpec`; the callers' buffer and
runtime facts stay in its precondition. -/
def hash_many_spec_placed [Host] : Prop :=
  ∀ k kf rt S, Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k →
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf → MemcpySpec rt S → HashManySpec rt S

/-- C2.03, by the landed `hash_many_spec_placed`. -/
theorem hash_many_spec_placed_holds [Host] : Deployment.C2.Target.hash_many_spec_placed :=
  fun _ _ _ _ hp hpf hmc => ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hp hpf hmc

/-- C2.03:confined. The text was not fixed in advance: it repeats the landed statement.

Confined batch hashing under placed code. Its scalar supplier is the confined permutation proof, not the normal-return
theorem.

The statement covers it: from the two placements alone, the confined contract `HashManySpecIn`; no normal-return premise
on `keccak_f` is taken. -/
def hash_many_specIn [Host] : Prop :=
  ∀ k kf S, Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k →
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf → ProverAsm.Keccak.X64.HashManySpecIn S

/-- C2.03:confined, by the landed `hash_many_specIn`. -/
theorem hash_many_specIn_holds [Host] : Deployment.C2.Target.hash_many_specIn :=
  fun _ _ _ hp hpf => ProverAsm.Keccak.X64.HashMany.hash_many_specIn hp hpf

#guard_axioms hash_many_spec_placed_holds
#guard_axioms hash_many_specIn_holds

end Deployment.C2.Target
