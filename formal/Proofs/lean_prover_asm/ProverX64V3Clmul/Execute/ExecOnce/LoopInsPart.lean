module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps4
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Word
public import ProverAsm.Heavy

/-!
# Part of `LoopIns` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.LoopIns`:
`inRange_one`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime

public section

theorem inRange_one {a b : BitVec 64} (h : InRange b 1 a) : a = b := by
  obtain ⟨j, hj, rfl⟩ := SegRun.inRange_addr h
  obtain rfl : j = 0 := by omega
  exact BitVec.add_zero _

end

end ProverX64V3Clmul.Execute.ExecOnce
