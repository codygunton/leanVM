module

public import ProverX64V3Clmul.Trace.Append.Link

/-!
# `RowSet::append`'s contract (x86-64)

`RowSetAppendSpec`: for the ghosts `A` a caller chooses, from a call of `RowSet::append` whose entry
state satisfies the function's precondition (`AppendPre`), the machine returns to the caller with RSP
8 above the entry's, the callee-saved registers the entry's, the direction flag clear, the runtime
in memory again, memory changed only where the run may and each table's rows appended
(`RowSetAppendPost`), or stops. A caller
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
runtime owning only what it owned, was unmapped, was a worker's lines or a table's old chunks' buffer
(`AGhost.FreshN`); the workers' scratches in place; every block live at the entry but the tables' old
chunks' buffers and the workers' old lines still live, and a block live since made of bytes the runtime may
own (`FreshN`); and **each table's rows appended** (`Appended`):
its chunks' `Vec` and chunks in live blocks, its rows `start` to `E` with their bytes (`TG.bytes`, by the
row's index in the table), its old rows and chunks as at the entry, its lengths. -/
def RowSetAppendPost [Kraken.Labels] (rt : Runtime) (S : Nat) (A : AGhost) (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧ ∃ σ' lines',
    RtPost rt (S + 224) A.σ0 σ' (AppW A m) m m' ∧
    (∀ q, σ'.own q → A.FreshN (Tbl.kec.idx + 1) m q) ∧
    (2 ≤ A.T → TlsScratch σ' A.T A.tbs A.off lines' m'.dmem) ∧
    (∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ'.live) ∧
    (∀ b ∈ σ'.live, b ∉ A.σ0.live → ∀ q, InRange b.1 b.2 q → A.FreshN (Tbl.kec.idx + 1) m q) ∧
    Appended S (Tbl.kec.idx + 1) A m σ' m'.dmem

/-- **The bytes `AppendPre` reads at the entry `m`**, besides the call's frame and the runtime's: each
table's footprint and kept bytes, the pool's memory, the workers' scratches. -/
def AppReads (A : AGhost) (m : MachineData) (q : BitVec 64) : Prop :=
  (∃ t, (A.g t).FP q ∨ (A.g t).K q) ∨ (2 ≤ A.T ∧ PoolMem A.p A.wp A.T m.dmem q) ∨
    (2 ≤ A.T ∧ ∃ i < A.T, InScratch (scratchCell (A.tbs i) A.off) (A.lines0 i) q)

/-- **`AppendPre` survives a frame** (the statement; to be proved): from an entry `m` where it holds
to a later entry `m'` with the same RSP, arguments and direction flag, the runtime at a state `σ'`
with its call precondition and the stack in no live block, the bytes `AppReads` unchanged and not the
runtime's, each table's bytes in no live block still in none, its blocks, the workers' lines and every
block live at the entry that the run keeps (`KeepBlk`) still live: `AppendPre` at `m'` with the
runtime at `σ'`. -/
def AppendPreFrame [Kraken.Labels] (rt : Runtime) (S Sw Sd : Nat) : Prop :=
  ∀ (A : AGhost) (m m' : MachineData) (σ' : RtState), AppendPre rt S Sw Sd A m →
    reg m' .rsp = reg m .rsp → reg m' .rdi = reg m .rdi → reg m' .rsi = reg m .rsi →
    reg m' .rdx = reg m .rdx → m'.df = false →
    RtPre rt (S + 224) σ' m' → (∀ q, scratchRet m' (S + 224) q → ¬ InLive σ' q) →
    (∀ q, AppReads A m q → m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q) →
    (∀ t q, (A.g t).Z q → ¬ InLive σ' q) → (∀ t, ∀ b ∈ (A.g t).B, b ∈ σ'.live) →
    (2 ≤ A.T → ∀ i < A.T, 0 < (A.lines0 i).2 → lineBlock (A.lines0 i) ∈ σ'.live) →
    (∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ'.live) →
    AppendPre rt S Sw Sd { A with σ0 := σ' } m'

/-- **`RowSet::append`'s contract** for the thread whose block of thread-local storage is at `tbk`,
`WORKER_ID` at `cell` and `SCRATCH` at the `@DTPOFF` `off` (the ones the runtime's `drain` contract
is for): for every choice of the ghosts with these three, from an entry satisfying `AppendPre`, the
return with `RowSetAppendPost`, or a stop. -/
def RowSetAppendSpec [Host] (rt : Runtime) (S Sw Sd : Nat) (tbk cell : BitVec 64) (off : Nat) :
    Prop :=
  ∀ A : AGhost, A.tbk = tbk → A.cell = cell → A.off = off →
    SpecOrStop (Kraken.label! rowSetAppendSym) (AppendPre rt S Sw Sd A) (RowSetAppendPost rt S A)

end

end ProverX64V3Clmul.Trace.Append
