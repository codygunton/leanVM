module

public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.StatementX64.Functions

/-!
# End statements of the pinned prover's entry points

`ProveCorrect` and `ExecuteCorrect`: on any x86-64 host that places the pinned prover's ingested
functions (`AllPlaced`), what the entries do there (`ProveCorrectOn`, `ExecuteCorrectOn`): under the
runtime's contracts, `leanvm_prover_prove` and
`leanvm_prover_execute` called on an input that spells a valid `x` return one of the statuses of
`ProveOutcome` and `ExecuteOutcome` (`Bridge.ProverAsm.Statement.Prove`), or stop at an allocation
failure. The stack the entries use (`stackSize`) is a parameter until a proof bounds it.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics ProverAsm.Statement

@[expose] public section

/-- What `leanvm_prover_prove` does on the host `Host`: under the runtime's contracts, called on an
input that spells a valid `x` with a rate below `2^32`, it returns one of `ProveOutcome`'s statuses
(never `BAD_INPUT` or `BAD_PROGRAM`), or it stops on an allocation failure. -/
def ProveCorrectOn [Host] (stackSize : Nat) : Prop :=
  ∀ (x : Input) (_hValid : ValidInput x) (_hRate : x.rho < 2 ^ 32)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (initState : MachineData)
    (retAddr : Int64) (_hPre : EntryPre stackSize 1 x R own buf cap initState retAddr),
    Returns proveLabel stackSize 1 own buf cap initState retAddr
      (fun m ↦ ProveOutcome x (reg initState .rsi) buf cap m.dmem (status m))

/-- What `leanvm_prover_execute` does on the host `Host`: under the runtime's contracts, called on
an input that spells a valid `x` and a buffer of fewer than `2^32` words, it returns one of
`ExecuteOutcome`'s statuses (never `BAD_INPUT` or `BAD_PROGRAM`), or it stops on an allocation
failure. -/
def ExecuteCorrectOn [Host] (stackSize : Nat) : Prop :=
  ∀ (x : Input) (_hValid : ValidInput x)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (_hCap : cap < 2 ^ 32)
    (initState : MachineData) (retAddr : Int64)
    (_hPre : EntryPre stackSize 8 x R own buf cap initState retAddr),
    Returns executeLabel stackSize 8 own buf cap initState retAddr
      (fun m ↦ ExecuteOutcome x (reg initState .rsi) buf cap m.dmem (status m))

/-- **Functional correctness of `leanvm_prover_prove`**, on any host placing the pinned functions
(`AllPlaced`): `ProveCorrectOn`. -/
def ProveCorrect (stackSize : Nat) : Prop :=
  ∀ [Host], AllPlaced → ProveCorrectOn stackSize

/-- **Functional correctness of `leanvm_prover_execute`**, on any host placing the pinned
functions (`AllPlaced`): `ExecuteCorrectOn`. -/
def ExecuteCorrect (stackSize : Nat) : Prop :=
  ∀ [Host], AllPlaced → ExecuteCorrectOn stackSize

/-- **The end statements of the pinned prover.** -/
structure Theorems (stackSize : Nat) : Prop where
  proveCorrect : ProveCorrect stackSize
  executeCorrect : ExecuteCorrect stackSize

end

end ProverAsm.Statement.X64
