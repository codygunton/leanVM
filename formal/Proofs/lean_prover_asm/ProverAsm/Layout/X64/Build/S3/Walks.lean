module

public import ProverAsm.Layout.X64.Build.S3.Cuts
public meta import ProverAsm.Layout.X64.Build.S3.Cuts
public meta import ProverAsm.Layout.X64.Build.T.Kit
import ProverAsm.Heavy

/-!
# The build's third segment (S3): the windows' walks (x86-64)
-/

namespace ProverAsm.Layout.X64.Build.S3

open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2

set_option Elab.async false

public section

theorem first_ok : walkT c1552 cuts3 lim3 true (tgtW 0) chkA c1552.i c1552.S = true := by heavy_decide

theorem loop_ok : ((List.range 49).all fun k ↦ walkT (c1781 k) cuts3 lim3 true (tgtW (k + 1)) (chkL k) 1781 (c1781 k).S)
    = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build.S3
