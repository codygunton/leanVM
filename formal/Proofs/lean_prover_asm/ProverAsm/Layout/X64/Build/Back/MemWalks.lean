module

public import ProverAsm.Layout.X64.Build.Back.MemCuts
import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.Back.MemCuts
public meta import ProverAsm.Layout.X64.Build.T.Kit

/-!
# The memory's columns (D4), 2126 to 2382 (x86-64): the walks
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T

public section

theorem m0_ok : walkT c2126 cuts4 limF true tgt4 chkM0 2126 c2126.S = true := by heavy_decide
theorem m1_ok : walkT c2164 cuts4 limF false tgt4 chkM1 2164 c2164.S = true := by heavy_decide
theorem m2_ok : walkT c2341 cuts4 limF false tgt4 chkM2 2341 c2341.S = true := by heavy_decide
theorem m3_ok : walkT c2348 cuts4 limF true tgt4 chkM3 2348 c2348.S = true := by heavy_decide
theorem m4_ok : walkT c2361 cuts4 lim4 true tgt4 chkM4 2361 c2361.S = true := by heavy_decide
theorem m5_ok : walkT c2379 cuts4 limF false tgt4 chkM5 2379 c2379.S = true := by heavy_decide
theorem m6_ok : walkT c2331 cuts4 limF false tgt4 chkM6 2331 c2331.S = true := by heavy_decide
theorem m7_ok : walkT c2336 cuts4 limF false tgt4 chkM7 2336 c2336.S = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build.Back
