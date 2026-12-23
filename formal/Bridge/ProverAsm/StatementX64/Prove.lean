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
failure. The runtime's contracts hold at the stack budget `S` (`drain`'s up to the workers' `Sw`), and
the entries get `S + frames` bytes of stack, `frames` a parameter until a proof bounds it.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics ProverAsm.Statement

@[expose] public section

/-- What `leanvm_prover_prove` does on the host `Host`: under the runtime's contracts, called on an
input that spells a valid `x` with a rate below `2^32`, it returns one of `ProveOutcome`'s statuses
(never `BAD_INPUT` or `BAD_PROGRAM`), or it stops on an allocation failure. The runtime's contracts
hold at the stack budgets `S` and `Sw`; the entry has `stackSize` bytes of stack. -/
def ProveCorrectOn [Host] (S Sw stackSize : Nat) : Prop :=
  ∀ (x : Input) (_hValid : ValidInput x) (_hRate : x.rho < 2 ^ 32)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (initState : MachineData)
    (retAddr : Int64) (_hPre : EntryPre S Sw stackSize 1 x R own buf cap initState retAddr),
    Returns proveLabel stackSize 1 own buf cap initState retAddr
      (fun m ↦ ProveOutcome x (reg initState .rsi) buf cap m.dmem (status m))

/-- What `leanvm_prover_execute` does on the host `Host`: under the runtime's contracts, called on
an input that spells a valid `x` and a buffer of fewer than `2^32` words, it returns one of
`ExecuteOutcome`'s statuses (never `BAD_INPUT` or `BAD_PROGRAM`), or it stops on an allocation
failure. The premises are `ProveCorrectOn`'s, with a buffer of words. -/
def ExecuteCorrectOn [Host] (S Sw stackSize : Nat) : Prop :=
  ∀ (x : Input) (_hValid : ValidInput x)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (_hCap : cap < 2 ^ 32)
    (initState : MachineData) (retAddr : Int64)
    (_hPre : EntryPre S Sw stackSize 8 x R own buf cap initState retAddr),
    Returns executeLabel stackSize 8 own buf cap initState retAddr
      (fun m ↦ ExecuteOutcome x (reg initState .rsi) buf cap m.dmem (status m))

/-- **Functional correctness of `leanvm_prover_prove`**, on any host placing the pinned functions
(`AllPlaced`), with the runtime's contracts at the stack budgets `S` and `Sw` and `S + frames` bytes of
stack: `ProveCorrectOn`. -/
def ProveCorrect (S Sw frames : Nat) : Prop :=
  ∀ [Host], AllPlaced → ProveCorrectOn S Sw (S + frames)

/-- **Functional correctness of `leanvm_prover_execute`**, on any host placing the pinned
functions (`AllPlaced`), with the runtime's contracts at the stack budgets `S` and `Sw` and
`S + frames` bytes of stack: `ExecuteCorrectOn`. -/
def ExecuteCorrect (S Sw frames : Nat) : Prop :=
  ∀ [Host], AllPlaced → ExecuteCorrectOn S Sw (S + frames)

/-- **The end statements of the pinned prover**, with the runtime's contracts at the stack budget
`S` (`drain`'s up to the workers' `Sw`) and `S + frames` bytes of stack for the entries. These
parameters can make the statements vacuous: `EntryPre`'s `StackOk` asks for `S + frames ≤ RSP`, so
no entry state meets it when `S + frames` is above `2^64 - 8`, and `RuntimeOk` asks for the runtime's
contracts at `S` and `Sw`, which no real runtime meets at too small a budget. The final instance
must fix all three, with witnesses (owed): a concrete `S ≤ Sw` that `TCB-runtime.md` justifies (`S`
the stack the C library's functions use under `ProverAsm.Runtime.Contracts`, `Sw` the stack a
worker thread gives a job: the workers' stack size less the pool's frames), and a feasible
`S + frames`, with `frames` from the proof that bounds the entries' frames (the entry's own, `912`
bytes in `leanvm_prover_prove`, down the deepest call chain to a runtime call). -/
structure Theorems (S Sw frames : Nat) : Prop where
  proveCorrect : ProveCorrect S Sw frames
  executeCorrect : ExecuteCorrect S Sw frames

end

end ProverAsm.Statement.X64
