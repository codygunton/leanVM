module

public import ProverAsm.Layout.X64.Build.S4.Cuts

/-!
# The tables' fills (S4) (x86-64): the walks of table 1 (`MUL`)
-/

namespace ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

theorem h1_ok : walkS 1 (cH 1) := by unfold walkS; decide +kernel

theorem n1_ok : walkS 1 (cN 1) := by unfold walkS; decide +kernel

theorem p1_ok : walkS 1 (cPd 1) := by unfold walkS; decide +kernel

theorem f1_ok : walkS 1 (cFl 1) := by unfold walkS; decide +kernel

theorem r1_ok : walkS 1 (cRf 1) := by unfold walkS; decide +kernel

end

end ProverAsm.Layout.X64.Build.S4
