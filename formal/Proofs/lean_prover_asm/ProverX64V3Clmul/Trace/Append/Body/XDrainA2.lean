module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# The return slot below the frame is in the frame's region (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

theorem xslot8_frame {F q : BitVec 64} (h : InRange (F - 8#64) 8 q) : InRange (F - 8#64) 176 q := by
  unfold InRange at *; omega

end

#guard_axioms xslot8_frame

end ProverX64V3Clmul.Trace.Append.Body
