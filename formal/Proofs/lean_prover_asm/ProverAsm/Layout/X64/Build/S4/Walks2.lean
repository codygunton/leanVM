module

public import ProverAsm.Layout.X64.Build.S4.Cuts

/-!
# The tables' fills (S4) (x86-64): the walks of table 2 (`SET`)
-/

namespace ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

theorem h2_ok : walkS 2 (cH 2) := by unfold walkS; decide +kernel

theorem n2_ok : walkS 2 (cN 2) := by unfold walkS; decide +kernel

theorem p2_ok : walkS 2 (cPd 2) := by unfold walkS; decide +kernel

theorem f2_ok : walkS 2 (cFl 2) := by unfold walkS; decide +kernel

theorem r2_ok : walkS 2 (cRf 2) := by unfold walkS; decide +kernel

end

end ProverAsm.Layout.X64.Build.S4
