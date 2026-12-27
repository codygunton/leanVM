module

public import ProverX64V3Clmul.Trace.Append.Body.XInline
public import ProverX64V3Clmul.Trace.Append.Body.XTask
public import ProverX64V3Clmul.Trace.Append.Body.XClear
public import ProverX64V3Clmul.Trace.Append.Body.XDropEnd

/-!
# The `XOR` table's inline path in one step (x86-64)

`xinline_dropped`: from the inline path's entry to the end of its frees.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **The `XOR` table's inline path to its frees' end** (x86-64): from `.LBB507_66` (`AtXInline`), the tasks' loop or none, the
dispatch's end and the frees, to `.LBB507_105` (`AtXDropped`). -/
theorem xinline_dropped [Host] {K0 S Sw Sd : Nat} {rt : Runtime} {C : CallG} {m : MachineData}
    (hcode : Placed code K0) (hfree : FreeSpec rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXInline rt S C m st) : Eventually (step1 Host.exe) (AtXDropped K0 rt S C m) st := by
  have hP := h.toAppendCallPre
  refine (append_xinline hcode hP hs).bind fun s1 h1 ↦ ?_
  refine Eventually.bind ?_ fun s2 h2 ↦ (append_xclear hcode hP h2).bind fun s3 h3 ↦ append_xdrop hcode hP hfree h3
  rcases h1 with h1 | h1
  · exact (append_xloop hcode hP (h1.task hcode)).mono fun _ ↦ .inl
  · exact .done _ (.inr h1)

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xinline_dropped
