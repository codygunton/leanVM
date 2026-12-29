module

public import ProverX64V3Clmul.Trace.Append.Body.XSite
public import ProverX64V3Clmul.Trace.Append.Body.XLock
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Trace.Append.States
public import ProverX64V3Clmul.Trace.Append.Copy
public import ProverX64V3Clmul.Trace.Append.Seg
public import ProverX64V3Clmul.Trace.Append.CallPre
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverX64V3Clmul.Trace.Append.Tasks
public import ProverX64V3Clmul.Trace.Append.Leaves
public import Elf.X64.Sym.Walk
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Trace.Append.Resize
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Trace.Append.Publish
public import ProverX64V3Clmul.Trace.Common
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Trace.Append.Mul
public import ProverX64V3Clmul.Trace.Append.Set
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.OpenSat
public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import ProverX64V3Clmul.Trace.Append.Deref
public import ProverX64V3Clmul.Trace.Append.Jump
public import ProverX64V3Clmul.Runtime.WakeLoop
public import Elf.X64.Sym.Cfg.Acc
public import ProverX64V3Clmul.Trace.Drow
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.Order
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.PoolCarry

/-!
# The known registers of a `PSite` (x86-64)

`mem_of_lookup`: a known register's value is in the list.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {P : PSite} {σ : RtState}
  {l : Nat → BitVec 64 × Nat} {st o : MachineState} {mL : MachineData} {n : Nat}

omit [Host] in
/-- A known register's value is in the list. -/
theorem mem_of_lookup : ∀ {l : List (Reg64 × Nat)} {r : Reg64} {n : Nat}, l.lookup r = some n → (r, n) ∈ l
  | [], _, _, h => nomatch h
  | (a, b) :: l, r, n, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      obtain rfl : r = a := by cases r <;> cases a <;> first | rfl | exact nomatch e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

end

end

end ProverX64V3Clmul.Trace.Append.Body

