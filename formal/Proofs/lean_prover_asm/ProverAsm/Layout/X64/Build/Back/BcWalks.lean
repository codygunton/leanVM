module

public import ProverAsm.Layout.X64.Build.Back.BcCuts
public import ProverAsm.Layout.X64.Build.Back.DivWalk
import ProverAsm.Heavy

/-!
# The bytecode counters (S5 and D5), 2382 to 2581 (x86-64): the walks
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.S3
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- To the task count (2447). -/
def chkT (s : Bool) (lf : Leaf) : Bool :=
  oldTo 277 c2421 tgt5 lf && lf.stop == .at 2447 &&
    (σB { B := c2447 } lf.S).lookup 277 == some (if s then .un .trunc .W32 (.var 278) else .var 278)

end

public section

theorem c2_ok : divWalk c2421 cuts5 limF true tgt5 chkT 278 2421 2445 2439 .r15 sumS (.var 276) none = true :=
    by decide +kernel

theorem div2439 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2439]? = some (divDir .W64 .r15) := by decide +kernel
theorem div2445 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2445]? = some (divDir .W32 .r15) := by decide +kernel

end

end ProverAsm.Layout.X64.Build.Back
