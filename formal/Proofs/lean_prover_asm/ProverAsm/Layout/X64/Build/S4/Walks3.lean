module

public import ProverAsm.Layout.X64.Build.S4.Cuts

/-!
# The tables' fills (S4) (x86-64): the walks of table 3 (`DEREF`)
-/

namespace ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

theorem h3_ok : walkS 3 (cH 3) := by unfold walkS; decide +kernel

theorem n3_ok : walkS 3 (cN 3) := by unfold walkS; decide +kernel

theorem p3_ok : walkS 3 (cPd 3) := by unfold walkS; decide +kernel

theorem f3_ok : walkS 3 (cFl 3) := by unfold walkS; decide +kernel

theorem r3_ok : walkS 3 (cRf 3) := by unfold walkS; decide +kernel

end

end ProverAsm.Layout.X64.Build.S4
