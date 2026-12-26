module

public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.Image

/-!
# End statements of the pinned prover's entry points

`ProveCorrect` and `ExecuteCorrect`: on any x86-64 host that places the pinned prover's ingested
functions (`AllPlaced`) and its relocated tables where the code needs them (`LinkedPlaces`), what the entries do there
(`ProveCorrectOn`, `ExecuteCorrectOn`): under the runtime's contracts, `leanvm_prover_prove` and
`leanvm_prover_execute` called on an input that spells a valid `x` return one of the statuses of
`ProveOutcome` and `ExecuteOutcome` (`Bridge.ProverAsm.Statement.Prove`), or stop at an allocation
failure; a return leaves the program's statics in a state the next call accepts. The premises take the
loaded image's bytes (`ImageData`), the thread-locals' offset words (`LoaderTls`), the image apart from the call's
objects and the runtime
(`ImageApart`) and the statics' state (`StaticsOk`), and a return gives what the next call needs of them
(`LeftForNext`, `Bridge.ProverAsm.StatementX64.Image`). The runtime's
contracts hold at the stack budget `S` (`drain`'s up to the workers' `Sw`), and the entries get
`S + frames` bytes of stack, `frames` a parameter until a proof bounds it.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics ProverAsm.Statement

@[expose] public section

/-- What `leanvm_prover_prove` does on the host `Host`: under the runtime's contracts, called on an
input that spells a valid `x` with a rate below `2^32`, it returns one of `ProveOutcome`'s statuses
(never `BAD_INPUT` or `BAD_PROGRAM`) and leaves the runtime and the statics in a state the next call
accepts (`LeftForNext`), or it stops on an allocation failure. The runtime `rt`'s contracts hold at the
stack budgets `S` and `Sw` with the dispatcher's thread-local block `tb`, and its `WORKER_ID` and `SCRATCH` where
the code looks for them (`hostWorkerCell tb`, `hostScratchOff`: the linked `…@DTPOFF`s, the same in the premises
and in what the call leaves; the statement says nothing of a runtime that keeps them at other addresses);
the entry has `stackSize` bytes of stack; the loaded image holds its bytes
(`ImageData`) apart from the call's objects and the runtime, the offset word of each `tls_index` that the pinned
assembly names is `0` (`LoaderTls`), and the statics are as the image or an
earlier call left them, with the scratches `L`, their memory `M` apart from the call's objects, and the live heap
blocks within `Lv`, apart from the stack (`EntryImg`). -/
def ProveCorrectOn [Host] (S Sw stackSize : Nat) : Prop :=
  ∀ (x : Input) (_hValid : ValidInput x) (_hRate : x.rho < 2 ^ 32)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (initState : MachineData)
    (retAddr : Int64) (rt : ProverAsm.Runtime.Runtime) (tb : BitVec 64)
    (L : ScratchList) (M Lv : BitVec 64 → Prop) (_hImg : ImageData initState)
    (_hLd : LoaderTls initState)
    (_hPre : EntryPre S Sw stackSize 1 rt tb (hostWorkerCell tb) hostScratchOff
      (EntryImg tb (hostWorkerCell tb) hostScratchOff L M Lv stackSize 1 R buf cap)
      x R own buf cap initState retAddr),
    Returns proveLabel stackSize 1 own (StaticsMem M) buf cap initState retAddr
      (fun m ↦ ProveOutcome x (reg initState .rsi) buf cap m.dmem (status m) ∧
        LeftForNext rt tb (hostWorkerCell tb) hostScratchOff L own M Lv initState m.dmem)

/-- What `leanvm_prover_execute` does on the host `Host`: under the runtime's contracts, called on
an input that spells a valid `x` and a buffer of fewer than `2^32` words, it returns one of
`ExecuteOutcome`'s statuses (never `BAD_INPUT` or `BAD_PROGRAM`) and leaves the statics in a state the
next call accepts (`LeftForNext`), or it stops on an allocation failure. The premises are
`ProveCorrectOn`'s, at the same linked addresses, with a buffer of words. -/
def ExecuteCorrectOn [Host] (S Sw stackSize : Nat) : Prop :=
  ∀ (x : Input) (_hValid : ValidInput x)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (_hCap : cap < 2 ^ 32)
    (initState : MachineData) (retAddr : Int64) (rt : ProverAsm.Runtime.Runtime) (tb : BitVec 64)
    (L : ScratchList) (M Lv : BitVec 64 → Prop) (_hImg : ImageData initState)
    (_hLd : LoaderTls initState)
    (_hPre : EntryPre S Sw stackSize 8 rt tb (hostWorkerCell tb) hostScratchOff
      (EntryImg tb (hostWorkerCell tb) hostScratchOff L M Lv stackSize 8 R buf cap)
      x R own buf cap initState retAddr),
    Returns executeLabel stackSize 8 own (StaticsMem M) buf cap initState retAddr
      (fun m ↦ ExecuteOutcome x (reg initState .rsi) buf cap m.dmem (status m) ∧
        LeftForNext rt tb (hostWorkerCell tb) hostScratchOff L own M Lv initState m.dmem)

/-- **Functional correctness of `leanvm_prover_prove`**, on any host placing the pinned functions
(`AllPlaced`) and the relocated tables where the code needs them (`LinkedPlaces`), with the runtime's
contracts at the stack budgets `S` and `Sw` and `S + frames` bytes of stack: `ProveCorrectOn`. -/
def ProveCorrect (S Sw frames : Nat) : Prop :=
  ∀ [Host], AllPlaced → LinkedPlaces → ProveCorrectOn S Sw (S + frames)

/-- **Functional correctness of `leanvm_prover_execute`**, on any host placing the pinned
functions (`AllPlaced`) and the relocated tables where the code needs them (`LinkedPlaces`), with the runtime's
contracts at the stack budgets `S` and `Sw` and `S + frames` bytes of stack: `ExecuteCorrectOn`. -/
def ExecuteCorrect (S Sw frames : Nat) : Prop :=
  ∀ [Host], AllPlaced → LinkedPlaces → ExecuteCorrectOn S Sw (S + frames)

/-- **The end statements of the pinned prover**, with the runtime's contracts at the stack budget
`S` (`drain`'s up to the workers' `Sw`) and `S + frames` bytes of stack for the entries. These
parameters can make the statements vacuous: `EntryPre`'s `StackOk` asks for `S + frames ≤ RSP`, so
no entry state meets it when `S + frames` is above `2^64 - 8`, and `RuntimeOk` asks for the runtime's
contracts at `S` and `Sw`, which no real runtime meets at too small a budget. The final instance
must fix all three, with witnesses (owed): a concrete `S ≤ Sw` that `TCB-runtime.md` justifies (`S`
the stack the C library's functions use under `ProverAsm.Runtime.Contracts`, `Sw` the stack a
worker thread gives a job: the workers' stack size less the pool's frames), and a feasible
`S + frames`, with `frames` from the proof that bounds the entries' frames (the entry's own, `912`
bytes in `leanvm_prover_prove`, down the deepest call chain to a runtime call).

A return leaves the runtime and the statics in a state the next call's premises accept (`LeftForNext`);
`ProverAsm.Statement.X64.entryPre_of_left` derives the next call's `EntryPre` from it when the next call's
objects are memory the caller held at the first call's entry. A caller that allocates new objects between
two calls, from memory the runtime owned, is not covered by that chain: it needs the caller's own code
between the calls to follow the runtime's contracts. -/
structure Theorems (S Sw frames : Nat) : Prop where
  proveCorrect : ProveCorrect S Sw frames
  executeCorrect : ExecuteCorrect S Sw frames

end

end ProverAsm.Statement.X64
