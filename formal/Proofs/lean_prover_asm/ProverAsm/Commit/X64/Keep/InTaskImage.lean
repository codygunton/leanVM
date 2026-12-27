module

public import Bridge.ProverAsm.Statement.Commit.X64
import ProverAsm.Heavy

/-!
# `IN_TASK`'s byte against the image

`InTaskImage T it` says that `IN_TASK`'s byte `it` of the dispatching thread is not in the `call` slot of a vtable that
`transform` or a callee of it uses for its jobs, and in none of the tables that `transform` reads. `transform`
publishes jobs with four of them: the transpose's, the gathered passes', `DeepPass::in_place`'s (1077) and
`hand_over`'s (1286). So the thread's block of thread-local memory is off these parts of the image. `CommitPre` does not
give this. The condition on Prove's loaded image gives it (`HeldApart.inTaskImage`,
`Contract/Prove/ImageTransform.lean`), and `ImageSource` carries it (`ImageKept.inTask`, `Keep/ImageSource.lean`).

A user is `first_call_transpose_end` (`Keep/CallTpEnd.lean`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **`IN_TASK`'s byte `it` is off the vtables' `call` slots** (needed with two threads or more) **and off
`transform`'s tables.** -/
structure InTaskImage [Kraken.Labels] (T : Nat) (it : BitVec 64) : Prop where
  vtables : 2 ≤ T → ∀ v ∈ transformVtables, ¬ InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 it
  tables : ∀ t ∈ transformTables, ¬ InRange (addrOf t.1) t.2.length it

end

end ProverAsm.Commit.X64.Keep
