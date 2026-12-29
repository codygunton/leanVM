module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSymsDef
public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.Runtime.Register

/-!
# Part of `Facts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Worker.Facts`:
`fullBits`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

variable {T : Type}

/-- Group `G`'s full buckets, as hashbrown's `match_full` bitmask: bit `j` for bucket `16 G + j`. -/
def fullBits (t : RawTable Nat Cell) (G : Nat) : Nat :=
  ((List.range 16).map fun j ↦
    if 16 * G + j ≤ t.mask ∧ t.Full (16 * G + j) then 2 ^ j else 0).sum

end

end ProverX64V3Clmul.Execute.SegRun.Worker
