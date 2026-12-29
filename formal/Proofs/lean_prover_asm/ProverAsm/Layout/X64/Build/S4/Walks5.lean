module

public import ProverAsm.Layout.X64.Build.S4.Cuts

/-!
# The tables' fills (S4) (x86-64): the walks of table 5 (`KECCAK`)
-/

namespace ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

theorem h5_ok : walkS 5 (cH 5) := by unfold walkS; decide +kernel

theorem n5_ok : walkS 5 (cN 5) := by unfold walkS; decide +kernel

theorem p5_ok : walkS 5 (cPd 5) := by unfold walkS; decide +kernel

theorem f5_ok : walkS 5 (cFl 5) := by unfold walkS; decide +kernel

theorem r5_ok : walkS 5 (cRf 5) := by unfold walkS; decide +kernel

end

end ProverAsm.Layout.X64.Build.S4
