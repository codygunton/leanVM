module

public import ProverAsm.Layout.X64.Build.S4.Cuts

/-!
# The tables' fills (S4) (x86-64): the walks of table 0 (`XOR`)
-/

namespace ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

theorem h0_ok : walkS 0 (cH 0) := by unfold walkS; decide +kernel

theorem n0_ok : walkS 0 (cN 0) := by unfold walkS; decide +kernel

theorem p0_ok : walkS 0 (cPd 0) := by unfold walkS; decide +kernel

theorem f0_ok : walkS 0 (cFl 0) := by unfold walkS; decide +kernel

theorem r0_ok : walkS 0 (cRf 0) := by unfold walkS; decide +kernel

end

end ProverAsm.Layout.X64.Build.S4
