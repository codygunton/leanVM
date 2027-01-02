module

public import ProverAsm.Layout.X64.Build.S3.PadCuts
public meta import ProverAsm.Layout.X64.Build.S3.PadCuts
public meta import ProverAsm.Layout.X64.Build.T.Kit
import ProverAsm.Heavy

/-!
# S3's end, 1790 to 1856 (x86-64): the walks
-/

namespace ProverAsm.Layout.X64.Build.S3

open ProverAsm.Layout.X64.Build.T

set_option Elab.async false

public section

theorem pad_ok : walkT c1790 cuts3 lim3 true tgtE chkP 1790 c1790.S = true := by heavy_decide

theorem padr_ok : walkT c1829 cuts3 lim3 true tgtE chkQ 1829 c1829.S = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build.S3
