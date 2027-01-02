module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# What the commitment kept of its codeword

`L0RowsBacking`: the plan in a `Codeword`, and what each tag keeps. `DataBacking`: the same of a `ProverData`, for its message. `CodewordAt` lets the plan's two numbers be any; `rows` rebuilds rows from them.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters

@[expose] public section

/-- C4.08 body geometry exported by C4.07/C5.05 for L0. `CodewordAt` alone does not require a
rebuildable plan for tag 2, or say a before-deep buffer has the initialized full extent. Those
facts matter to the live-row layer call; a periodic value equation is not a length guarantee. -/
def L0RowsBacking (d : DataMem) (packet : BitVec 64) (T N ρ rw nLanes : Nat) : Prop :=
  let deep := planDeepStart T N rw ρ
  UsizeAt d (off packet 32) deep ∧ UsizeAt d (off packet 40) (planFit (2 ^ 17) rw) ∧
    (UsizeAt d packet 0 ∨
      UsizeAt d packet 1 ∧ UsizeAt d (off packet 64) (2 ^ N * rw) ∨
      UsizeAt d packet 2 ∧ UsizeAt d (off packet 48) nLanes ∧ RebuildsFromLanes T N rw ρ)

/-- **The `ProverData` at `p` of the message `msg` has the plan of its commitment** (`L0RowsBacking`), at the rate `2^-ρ` with `2^logN` words. `T` is the count of threads at the commitment: the plan's number of deep layers
depends on it. The count of a process does not change once `TOPOLOGY` has it, so at each later place of the run it is the count there, and the callers name that one. -/
def DataBacking (d : DataMem) (p : BitVec 64) (T logN ρ : Nat) (msg : List K) : Prop :=
  L0RowsBacking d p T (logN - 6 + ρ) ρ (rowWordsOf (msg.length / 2 ^ (logN - 6))) (msg.length / 2 ^ (logN - 6))

end

end Deployment.C4.Target
