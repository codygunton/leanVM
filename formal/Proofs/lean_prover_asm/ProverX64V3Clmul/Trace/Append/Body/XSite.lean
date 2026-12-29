module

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
public import ProverX64V3Clmul.Trace.Append.Deref
public import ProverX64V3Clmul.Trace.Append.Jump
public import ProverX64V3Clmul.Runtime.WakeLoop
public import ProverAsm.Runtime.OpenSat
public import ProverAsm.Runtime.OpenSite
public import Elf.X64.Sym.Cfg.Acc
public import ProverAsm.Runtime.QuietKit
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import ProverX64V3Clmul.Trace.Drow
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.Order
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.PoolCarry

/-!
# A table's pooled dispatch as data (x86-64)

`PSite`: what a table's pooled path is, but for its walks: the layout `L` (`LockLay`), the opening store, the window's
certificate and the wait.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **A table's pooled dispatch**: its layout `L` and table `tb`; the opening store `movq $0, 256(pool)` at directive
`win` and the
window's certificate `cert`, to `drain`'s call; the wait's `last` directives from the call's return to its end, and
what the code
knows of the registers at the call (`kn`). -/
structure PSite where
  L : LockLay
  tb : Tbl
  win : Nat
  cert : Open.Cert
  last : Nat
  kn : List (Reg64 × Nat)

namespace PSite
variable (P : PSite)

section
variable [Host]

end

end PSite

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {P : PSite} {σ : RtState}
  {l : Nat → BitVec 64 × Nat} {st o : MachineState} {mL : MachineData} {n : Nat}

/-! ## From `POOL`'s test to the opening -/

/-! ## The site at the opening -/

end

end

end ProverX64V3Clmul.Trace.Append.Body

