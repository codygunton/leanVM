module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.Budget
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
public import ProverX64V3Clmul.Runtime.AllocAbort
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public import ProverX64V3Clmul.Hints.Words
public import Elf.X64.Sym.Cfg.NoNew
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
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import Elf.X64.Sym.Cfg.EdgeFast
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
public import ProverX64V3Clmul.Field.Inv
public import ProverX64V3Clmul.Execute.LibSpecsDef

/-!
# Part of `MergePlaced` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced`:
`of_contracts`.
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

public section

variable [Host] {rt : Runtime} {S0 Sw off : Nat} {tb cell : BitVec 64}

/-- The C library's contracts that the compiled functions take. -/
theorem LibSpecs.of_contracts (h : RuntimeContracts rt S0 Sw tb cell off) : LibSpecs rt S0 := by
  obtain ⟨⟨-, -, hcpy, hmv, hms, -, hmal, hcal, hre, -, hfree, -⟩, -⟩ := h
  exact ⟨hmal, hcal, hre, hfree, hcpy, hmv, hms⟩

end

end ProverX64V3Clmul.Execute
