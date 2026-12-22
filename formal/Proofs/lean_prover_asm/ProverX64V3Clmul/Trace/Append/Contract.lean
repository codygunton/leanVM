module

public import ProverX64V3Clmul.Trace.Append.Link

/-!
# `RowSet::append`'s contract (x86-64)

`RowSetAppendSpec`: for the ghosts `A` a caller chooses, from a call of `RowSet::append` whose entry
state satisfies the function's precondition (`AppendPre`), the machine returns to the caller with RSP
8 above the entry's, the callee-saved registers the entry's, the direction flag clear, the runtime
in memory again and memory changed only where the run may (`RowSetAppendPost`), or stops. A caller
(`segments::finish`) takes it as a hypothesis.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `<RowSet>::append`'s symbol in the pinned assembly. -/
def rowSetAppendSym : Label :=
  "_RNvMs0_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceNtB5_6RowSet6append"

/-- **`RowSet::append`'s postcondition** for the ghosts `A`, from its entry `m` to its return `m'`:
the callee-saved registers `m`'s and data memory kept (`Saved`), the direction flag clear; the
runtime's return (`RtPost` with the call's `S + 224` bytes of stack) from the entry's state `A.σ0`,
memory changed only in the runtime's memory, the stack and the bytes the run writes (`AppW`); the
runtime owning only what it owned, was unmapped or was a worker's lines (`AGhost.Fresh`); the
workers' scratches in place; every block live
at the entry but the tables' old chunks' buffers and the workers' old lines still live. -/
def RowSetAppendPost [Kraken.Labels] (rt : Runtime) (S : Nat) (A : AGhost) (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧ ∃ σ' lines',
    RtPost rt (S + 224) A.σ0 σ' (AppW A m) m m' ∧
    (∀ q, σ'.own q → A.Fresh m q) ∧
    (2 ≤ A.T → TlsScratch σ' A.T A.tbs A.off lines' m'.dmem) ∧
    ∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ'.live

/-- **`RowSet::append`'s contract** for the thread whose block of thread-local storage is at `tbk`:
for every choice of the ghosts with that block, from an entry satisfying `AppendPre`, the return with
`RowSetAppendPost`, or a stop. -/
def RowSetAppendSpec [Host] (rt : Runtime) (S Sw Sd : Nat) (tbk : BitVec 64) : Prop :=
  ∀ A : AGhost, A.tbk = tbk →
    SpecOrStop (Kraken.label! rowSetAppendSym) (AppendPre rt S Sw Sd A) (RowSetAppendPost rt S A)

end

end ProverX64V3Clmul.Trace.Append
