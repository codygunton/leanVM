module

public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure03
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldInsert
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.FinishClosure2Closure0
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentClosure17
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
public import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
import ProverAsm.Heavy

/-!
# The placed bodies that the frozen lists do not name (x86-64)

`ExtraPlaced`: `drafts/placement-delta.md` gives for each body its caller, the lists and the theorem that needs it. `ExtraPlaced.of_inventory`: a list of placed
functions that has them all gives it. The list of the linked file's checker does (`Wave0/ExtraInventory.lean`).
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64

@[expose] public section

/-- **The bodies that the real callers need and that a frozen list lacks**, each once. The first twelve: those that `workerCode` lacks (P.06). Two of these
(`RawVecGrowOne4`, `LeafSourceGrowOne`) and the others: those that `PublicationCalleesPlaced` lacks (P.08). -/
def extraCode : List (List Directive) :=
  [Execute.ExecuteFoldInsert.code, Execute.ExecuteFoldClosure03.code, Execute.SegmentClosure17.code, Execute.SegmentsSegment2.code,
    Std.RawVecGrowOne4.code, Bus.LeafSourceGrowOne.code, Execute.ExecuteRunClosure02.code, Execute.FinishClosure2Closure0.code,
    Execute.RowSetAppend.code, Execute.TraceRowsClosure0.code, Execute.TraceRowsClosure02.code, Execute.TraceRowsClosure03.code,
    Isa.RustcRustAlloc.code, Execute.SegmentsOverClosure0.code, Field.Gf264F64GrowOne.code, Std.RawVecInnerFinishGrow.code,
    Isa.RawVecInnerFinishGrow.code, Isa.RawVecInnerFinishGrow2.code, Bus.LeafBlockGrowOne.code, Runtime.ReserveAlloc.code, Runtime.FormatInner.code,
    Runtime.FmtWrite.code, Runtime.StringWriteStr.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code, Runtime.FmtWritePrefix.code,
    Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code, Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code]

/-- **They are in the program.** The one name of this premise. -/
def ExtraPlaced [Host] : Prop := ∀ b ∈ extraCode, ∃ k, Placed b k

end

public section

/-- From an inventory whose functions are all placed. -/
theorem ExtraPlaced.of_inventory [Host] {fns : List (Kraken.Label × List Directive)} (hs : extraCode ⊆ fns.map Prod.snd) (h : ∀ f ∈ fns, ∃ k, Placed f.2 k) :
    ExtraPlaced := fun _ hb ↦ by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (hs hb)
  exact h f hf

end

end ProverX64V3Clmul.Execute

#guard_axioms ProverX64V3Clmul.Execute.ExtraPlaced.of_inventory
