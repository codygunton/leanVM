module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# The job's environment `F + 96` is not `0` (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

theorem slot96_ne {F : BitVec 64} (hhi : F.toNat + 176 ≤ 2 ^ 64) : slot F 96 ≠ 0 := fun e ↦ by
  have := congrArg BitVec.toNat e
  unfold slot at this
  bv_omega

end

#guard_axioms slot96_ne

end ProverX64V3Clmul.Trace.Append.Body
