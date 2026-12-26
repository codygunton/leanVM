module

public import ProverX64V3Clmul.Trace.Append.Link
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `RowSet::append`'s contract (x86-64)

`RowSetAppendSpec`: for the ghosts `A` a caller chooses, from a call of `RowSet::append` whose entry
state satisfies the function's precondition (`AppendPre`), the machine returns to the caller with RSP
8 above the entry's, the callee-saved registers the entry's, the direction flag clear, the runtime
in memory again, memory changed only where the run may and each table's rows appended
(`RowSetAppendPost`) and the hole left alone, or stops. A caller
(`segments::finish`) takes it as a hypothesis.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `<RowSet>::append`'s symbol in the pinned assembly. -/
def rowSetAppendSym : Label :=
  "_RNvMs0_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceNtB5_6RowSet6append"

/-- What a function's return says of its data memory. -/
theorem savedRel_kept {rel : Option (BitVec 64 → Prop)} {m m' : MachineData} (h : SavedRel rel m m') :
    KeptRel rel m.dmem m'.dmem := by
  cases rel with
  | none => exact h.2
  | some R => exact h.2

/-- **`RowSet::append`'s postcondition** for the ghosts `A`, from its entry `m` to its return `m'`:
the callee-saved registers `m`'s and data memory kept, but for what the C library may unmap (`SavedRel`): its
own memory, the workers' lines and the tables' old chunks' buffers (`AGhost.FreshN`), which the call may give
back. No byte that the pool's threads may write is among them (`AppendPre.x_fresh`), though the gift of the next clause
holds these bytes: this first clause is the stronger one on what stays mapped. The direction flag clear; the
runtime's return (`RtPostFree` with the call's `S + 224` bytes of stack) from the entry's state `A.σ0`,
memory changed only in the runtime's memory, the stack and the bytes the run writes (`AppW`); the
runtime owning only what it owned, was unmapped, was a worker's lines or a table's old chunks' buffer
(`AGhost.FreshN`); the workers' scratches in place; every block live at the entry but the tables' old
chunks' buffers and the workers' old lines still live, and a block live since made of bytes the runtime may
own (`FreshN`); and **each table's rows appended** (`Appended`):
its chunks' `Vec` and chunks in live blocks, its rows `start` to `E` with their bytes (`TG.bytes`, by the
row's index in the table), its old rows and chunks as at the entry, its lengths. With two threads or
more the pool is between two dispatches, its entry closed, worker 0's entry of the array as at the entry, a
worker started since with the record the runtime names (`Woken`); the workers' lines are made of bytes the
runtime may own. -/
def RowSetAppendPost [Kraken.Labels] (rt : Runtime) (S : Nat) (A : AGhost) (m m' : MachineData) : Prop :=
  SavedRel (Sym.Cfg.rtRel (A.FreshN (Tbl.kec.idx + 1) m)) m m' ∧ m'.df = false ∧ ∃ σ' lines',
    Sym.Cfg.RtPostFree rt (S + 224) A.σ0 σ' (AppW A m) m m' ∧
    (∀ q, σ'.own q → A.FreshN (Tbl.kec.idx + 1) m q) ∧
    (2 ≤ A.T → TlsScratch σ' A.T A.tbs A.off lines' m'.dmem) ∧
    (∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ'.live) ∧
    (∀ b ∈ σ'.live, b ∉ A.σ0.live → ∀ q, InRange b.1 b.2 q → A.FreshN (Tbl.kec.idx + 1) m q) ∧
    Appended S (Tbl.kec.idx + 1) A m σ' m'.dmem ∧
    (2 ≤ A.T → PoolAt A.p A.wp A.T m'.dmem ∧
      (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (A.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      ProverAsm.Runtime.Woken A.T A.wp A.σ0.thr m.dmem m'.dmem ∧
      ∀ q, InRange A.wp workerBytes q → m'.dmem.get? q = m.dmem.get? q) ∧
    (2 ≤ A.T → ∀ i < A.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      A.FreshN (Tbl.kec.idx + 1) m q)

/-- **`RowSet::append`'s run** for the thread whose block of thread-local storage is at `tbk`,
`WORKER_ID` at `cell` and `SCRATCH` at the `@DTPOFF` `off` (the ones the runtime's `drain` contract
is for): for every choice of the ghosts with these three, from an entry satisfying `AppendPre`, the
return with `RowSetAppendPost`, or a stop. -/
def RowSetAppendRun [Host] (rt : Runtime) (S Sw Sd : Nat) (tbk cell : BitVec 64) (off : Nat) :
    Prop :=
  ∀ A : AGhost, A.tbk = tbk → A.cell = cell → A.off = off →
    SpecOrStop (Kraken.label! rowSetAppendSym) (AppendPre rt S Sw Sd A) (RowSetAppendPost rt S A)

/-- **`RowSet::append`'s contract**: its run (`RowSetAppendRun`) with the hole left alone (`HoleKept`). A caller takes
this one; `appendSpec_of_holed` gives it from the runs at the runtimes that also own bytes of the hole. -/
def RowSetAppendSpec [Host] (rt : Runtime) (S Sw Sd : Nat) (tbk cell : BitVec 64) (off : Nat) :
    Prop :=
  ∀ A : AGhost, A.tbk = tbk → A.cell = cell → A.off = off →
    SpecOrStop (Kraken.label! rowSetAppendSym) (AppendPre rt S Sw Sd A)
      (fun m m' ↦ RowSetAppendPost rt S A m m' ∧ HoleKept m m')

end

end ProverX64V3Clmul.Trace.Append
