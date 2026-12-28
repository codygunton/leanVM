module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
public import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public import Bridge.ProverX64V3Clmul.Code.Execute.MemLink
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
public import ProverAsm.Runtime.X64.Fmt.Placed
public import ProverX64V3Clmul.Hints.Placed

/-!
# `walk::<Mem>`'s functions are placed

`WalkMemPlaced`: `walk::<Mem>` and every function of the prover's that it reaches, a part of the image's placement.
`MemFnsPlaced`: the functions on the `Mem` alone.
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

/-- **The code of `walk::<Mem>`** and of its callees is in the program. -/
structure WalkMemPlaced [Host] : Prop where
  walk : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteMem.code k
  hints : ProverX64V3Clmul.Hints.HintsPlaced
  heapBase : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteMem2.code k
  memGrow : ∃ k, Placed ProverX64V3Clmul.Execute.MemGrow.code k
  memLink : ∃ k, Placed ProverX64V3Clmul.Execute.MemLink.code k
  conflict : ∃ k, Placed ProverX64V3Clmul.Execute.MemConflict.code k
  spread : ∃ k, Placed ProverX64V3Clmul.Execute.MemSpread.code k
  keccakFault : ∃ k, Placed ProverX64V3Clmul.Execute.MemClosure20.code k
  shuntNext : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteWalkNext.code k
  pop : ∃ k, Placed ProverX64V3Clmul.Execute.StreamPop.code k
  rowSetDrop : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowSetRowSet.code k
  cellGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k
  drowVecGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k
  lanesGrowOne : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k
  u32GrowOne : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k
  u32Reserve : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveCore.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k
  keccakInput : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakKeccakInput.code k
  linksRehash : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k
  fallibleCapacity : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal.code k
  execErrorNew : ∃ k, Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k
  format : ProverAsm.Runtime.X64.Fmt.FmtPlaced

/-- `walk::<Mem>`'s code has them. -/
theorem WalkMemPlaced.mem [Host] (h : WalkMemPlaced) : MemFnsPlaced :=
  ⟨h.memGrow, h.memLink, h.conflict, h.spread, h.cellGrowOne, h.u32GrowOne, h.u32Reserve,
    h.finishGrow, h.linksRehash, h.fallibleCapacity, h.execErrorNew, h.format⟩

end

end ProverX64V3Clmul.Execute.WalkMem
