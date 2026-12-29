module

public import ProverAsm.Runtime.X64.Fmt.Spec
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.ExecOnce.Format
public import ProverX64V3Clmul.Execute.LibSpecsDef
public import ProverX64V3Clmul.Execute.WalkMem.Callee.PagesGrow
public import ProverAsm.Runtime.X64.AllocCut
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
public import ProverAsm.Runtime.LibcWitness.Pool
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public import ProverAsm.Witness.X64.Lanes.Tpl
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheModel
public import ProverX64V3Clmul.Pool.Fixups.GroupScan
public import ProverAsm.Model.Segments.MergeHypsOf
public import ProverAsm.Commit.X64.Arith
public import ProverX64V3Clmul.BitFold.Inv
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverX64V3Clmul.Runtime.AllocAbortOf
import Mathlib.Data.Finset.Range
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.Execute.WalkMem.PlacedDef

/-!
# Part of `MemOfCalls` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.MemOfCalls`:
`memGrow_of_lib`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`Mem::grow`.** -/
theorem memGrow_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 176 ≤ S) : MemGrowSpec rt S := by
  obtain ⟨_, hg⟩ := hp.memGrow
  obtain ⟨_, hcg⟩ := hp.cellGrowOne
  obtain ⟨_, hf⟩ := hp.finishGrow
  obtain ⟨T, rfl⟩ : ∃ T, S = T + Grow.growFrame := ⟨S - Grow.growFrame, by unfold Grow.growFrame; omega⟩
  have hT : S0 + 128 ≤ T := by unfold Grow.growFrame at hS; omega
  exact Swap.memGrow_spec (GrowOne.grow_spec_alloc hg hcg hf (hc.calloc.up (by omega)) hc.malloc hc.realloc hT)

end

end ProverX64V3Clmul.Execute.WalkMem
