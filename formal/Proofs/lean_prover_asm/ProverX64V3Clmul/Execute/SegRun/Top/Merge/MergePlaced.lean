module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverX64V3Clmul.Execute.LibSpecs
public import ProverX64V3Clmul.Execute.WalkMem.Placed
import ProverAsm.Heavy

/-!
# The code that the merge in `segments::run` reaches, and the C library's contracts for it (x86-64)

- `MergePlaced`: the code of every function that the merge reaches; `MergePlaced.of_codes`: from the list
  `mergeFnCodes`;
- `LibSpecs.of_contracts`, `loneLib_of_contracts`: the C library's part of `RuntimeContracts`, for a function's calls
  and for a function that runs alone.
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

public section

variable [Host] {rt : Runtime} {S0 Sw off : Nat} {tb cell : BitVec 64}

/-- The C library's contracts that the compiled functions take. -/
theorem LibSpecs.of_contracts (h : RuntimeContracts rt S0 Sw tb cell off) : LibSpecs rt S0 := by
  obtain ⟨⟨-, -, hcpy, hmv, hms, -, hmal, hcal, hre, -, hfree, -⟩, -⟩ := h
  exact ⟨hmal, hcal, hre, hfree, hcpy, hmv, hms⟩

/-- The same from those of a function that runs alone. -/
theorem LibSpecs.of_lone (h : LoneLib (rt.withBudget S0) tb) : LibSpecs rt S0 :=
  ⟨h.malloc, h.calloc, h.realloc, h.free, h.mem.copy, h.mem.move, h.mem.fill⟩

/-- **The C library's contracts for a function that runs alone**, at the runtime whose budget is the contracts' own. -/
theorem loneLib_of_contracts (h : RuntimeContracts rt S0 Sw tb cell off) (hdk : BcmpSpecDf S0) :
    LoneLib (rt.withBudget S0) tb := by
  have hC := h.withBudget.1
  obtain ⟨-, -, -, -, -, -, hmal, hcal, hre, hpm, hfree, -, htls, hplt, -, hcxa, -⟩ := id hC
  exact ⟨.of_contracts hC hdk, hplt, htls, hcxa, hpm, hmal, hcal, hfree, hre⟩

end

end ProverX64V3Clmul.Execute

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **The code of every function that the merge reaches** is in the program. -/
structure MergePlaced [Host] : Prop where
  mem : MemFnsPlaced
  errDrop : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code k
  rustAlloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k
  args : ∃ k, Placed ProverX64V3Clmul.Execute.PredictionArgs.code k
  seedsRehash : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellClosure0.code k
  outDrop : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code k
  segDrop : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code k
  rowSetDrop : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowSetRowSet.code k

/-- The functions of `MergePlaced`. -/
def mergeFnCodes : List (List Directive) :=
  [ProverX64V3Clmul.Execute.MemGrow.code, ProverX64V3Clmul.Execute.MemLink.code,
    ProverX64V3Clmul.Execute.MemConflict.code, ProverX64V3Clmul.Execute.MemSpread.code,
    ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code, ProverX64V3Clmul.Std.RawVecGrowOne7.code,
    ProverX64V3Clmul.Runtime.ReserveCore.code, ProverX64V3Clmul.Runtime.FinishGrowCore.code,
    ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code, ProverX64V3Clmul.Std.AllocGlobal.code,
    ProverX64V3Clmul.Execute.ExecErrorNew.code, ProverX64V3Clmul.Runtime.FormatInner.code,
    ProverX64V3Clmul.Runtime.FmtWrite.code, ProverX64V3Clmul.Runtime.StringWriteStr.code,
    ProverX64V3Clmul.Runtime.ReserveAlloc.code, ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code,
    ProverX64V3Clmul.Runtime.FmtPad.code, ProverX64V3Clmul.Runtime.FmtPadIntegral.code,
    ProverX64V3Clmul.Runtime.FmtWritePrefix.code, ProverX64V3Clmul.Runtime.FmtStrVerifier.code,
    ProverX64V3Clmul.Runtime.FmtStrCore.code, ProverX64V3Clmul.Runtime.FmtString.code,
    ProverX64V3Clmul.Runtime.FmtUsize.code, ProverX64V3Clmul.Runtime.FmtU32.code,
    ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code, ProverX64V3Clmul.Isa.RustcRustAlloc.code,
    ProverX64V3Clmul.Execute.PredictionArgs.code, ProverX64V3Clmul.Execute.ExecuteCellClosure0.code,
    ProverX64V3Clmul.Execute.ExecuteRunVec2.code, ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code,
    ProverX64V3Clmul.Execute.TraceRowSetRowSet.code]

end

public section

variable [Host]

theorem MergePlaced.of_codes (h : ∀ code ∈ mergeFnCodes, ∃ k, Placed code k) : MergePlaced := by
  simp only [mergeFnCodes, List.forall_mem_cons] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, h12,
    h13, h14, h15, h16, h17, h18, -⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩⟩,
    h12, h13, h14, h15, h16, h17, h18⟩

end

#guard_axioms ProverX64V3Clmul.Execute.loneLib_of_contracts
#guard_axioms MergePlaced.of_codes

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
