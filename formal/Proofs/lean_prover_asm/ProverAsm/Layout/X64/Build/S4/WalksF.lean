module

public import ProverAsm.Layout.X64.Build.S4.Cuts

/-!
# The tables' fills (S4), 2009 to 2060 (x86-64): the walks up to the loop
-/

namespace ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

theorem c2009_ok : walkF c2009 := by unfold walkF; decide +kernel

theorem cF1_ok : walkF cF1 := by unfold walkF; decide +kernel

theorem cF2_ok : walkF cF2 := by unfold walkF; decide +kernel

end

end ProverAsm.Layout.X64.Build.S4
