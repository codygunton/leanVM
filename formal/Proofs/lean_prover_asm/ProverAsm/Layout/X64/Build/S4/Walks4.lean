module

public import ProverAsm.Layout.X64.Build.S4.Cuts

/-!
# The tables' fills (S4) (x86-64): the walks of table 4 (`JUMP`)
-/

namespace ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

theorem h4_ok : walkS 4 (cH 4) := by unfold walkS; decide +kernel

theorem n4_ok : walkS 4 (cN 4) := by unfold walkS; decide +kernel

theorem p4_ok : walkS 4 (cPd 4) := by unfold walkS; decide +kernel

theorem f4_ok : walkS 4 (cFl 4) := by unfold walkS; decide +kernel

theorem r4_ok : walkS 4 (cRf 4) := by unfold walkS; decide +kernel

end

end ProverAsm.Layout.X64.Build.S4
