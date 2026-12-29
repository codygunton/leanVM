module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainFactsDef
public import ProverX64V3Clmul.Trace.Append.Body.XDrainJob
public import ProverX64V3Clmul.Trace.Append.Body.XDrainJobAt
public import ProverX64V3Clmul.Trace.Append.Body.XDrainPreOf

/-!
# `DrainPre` at `drain`'s entry in the `XOR` table's publication (x86-64)

`XDrainFacts.drainPre`, by the generic `drainPre_of` and `jobAt_of`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`DrainPre` at `drain`'s entry**, for the `XOR` table's job and `WORKER_ID` `0`, and `entry`, `exited` `0` at RDI. -/
theorem XDrainFacts.drainPre {n : Nat} {md : MachineData} (f : XDrainFacts Sd C n md) :
    DrainPre Sd C.T (appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) n) C.cell 0 0 md ∧
      WordAt md.dmem (reg md .rdi + BitVec.ofNat 64 poolEntry) 8 0 ∧
      WordAt md.dmem (reg md .rdi + BitVec.ofNat 64 poolExited) 8 0 := by
  rw [f.rdi]
  exact ⟨drainPre_of f.rdi f.stack f.align f.topo f.noWrap f.counter
    (jobAt_of f.data0 f.data f.vtable f.tasks f.vtSlot f.vtNw) f.cell (by have := f.two; omega) f.df, f.entry, f.exited⟩

end

end

#guard_axioms XDrainFacts.drainPre

end ProverX64V3Clmul.Trace.Append.Body
