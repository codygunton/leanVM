module

public import ProverX64V3Clmul.Trace.Append.Link

/-!
# `RowSet::append`'s contract (x86-64)

`RowSetAppendSpec`: from a call of `RowSet::append` whose entry state satisfies the function's
precondition for some ghosts (`RowSetAppendPre`, `AppendPre`), the machine returns to the caller with
RSP 8 above the entry's, the callee-saved registers the entry's and the direction flag clear
(`RowSetAppendPost`), or stops. A caller (`segments::finish`) takes it as a hypothesis.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `<RowSet>::append`'s symbol in the pinned assembly. -/
def rowSetAppendSym : Label :=
  "_RNvMs0_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceNtB5_6RowSet6append"

/-- **`RowSet::append`'s precondition** at its entry `m`: `AppendPre` for some ghosts. -/
def RowSetAppendPre [Kraken.Labels] (rt : Runtime) (S Sw Sd : Nat) (m : MachineData) : Prop :=
  ∃ A, AppendPre rt S Sw Sd A m

/-- **`RowSet::append`'s postcondition**, from its entry `m` to its return `m'`: the callee-saved
registers `m`'s, the direction flag clear. -/
def RowSetAppendPost (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = false

/-- **`RowSet::append`'s contract**. -/
def RowSetAppendSpec [Host] (rt : Runtime) (S Sw Sd : Nat) : Prop :=
  SpecOrStop (Kraken.label! rowSetAppendSym) (RowSetAppendPre rt S Sw Sd) RowSetAppendPost

end

end ProverX64V3Clmul.Trace.Append
