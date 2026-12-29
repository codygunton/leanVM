module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
public import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public import Bridge.ProverX64V3Clmul.Code.Execute.MemLink
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
public import ProverAsm.Runtime.X64.Fmt.Placed
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public import ProverX64V3Clmul.Hints.Words
public import Elf.X64.Sym.Cfg.NoNew
public import ProverAsm.Runtime.ClaimAlloc
import ProverAsm.Runtime.QuietKit
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import Elf.X64.Sym.Cfg.EdgeFast
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
public import ProverX64V3Clmul.Field.Inv

/-!
# Part of `Placed` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Placed`:
`MemFnsPlaced`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64

@[expose] public section

/-- **The code of the functions on the `Mem`** (`Mem::grow`, `link`, `conflict`, `spread`) and of their callees is in
the program: what `segments::run`'s merge calls of `walk::<Mem>`'s functions. -/
structure MemFnsPlaced [Host] : Prop where
  memGrow : ∃ k, Placed ProverX64V3Clmul.Execute.MemGrow.code k
  memLink : ∃ k, Placed ProverX64V3Clmul.Execute.MemLink.code k
  conflict : ∃ k, Placed ProverX64V3Clmul.Execute.MemConflict.code k
  spread : ∃ k, Placed ProverX64V3Clmul.Execute.MemSpread.code k
  cellGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k
  u32GrowOne : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k
  u32Reserve : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveCore.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k
  linksRehash : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k
  fallibleCapacity : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal.code k
  execErrorNew : ∃ k, Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k
  format : ProverAsm.Runtime.X64.Fmt.FmtPlaced

end

end ProverX64V3Clmul.Execute.WalkMem
