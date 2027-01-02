module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Cuts
import ProverAsm.Heavy

/-!
# From the table sumcheck to the Keccak reduction: the walks, by the kernel
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open ProverX64V3Clmul.Shim.ProveJoin.BusTables

set_option Elab.async false
set_option maxRecDepth 100000

public section

theorem okIn0 : walkOkJ jumps dropCuts cIn0 eIn0 = true := by decide +kernel
theorem okIn : ∀ j < 11, walkOkJ jumps dropCuts (cIn j) (eIn j) = true := by decide +kernel
theorem okArray : walkOkJ jumps dropCuts cArray eArray = true := by decide +kernel
theorem okMove : walkOkJ jumps dropCuts cMove eMove = true := by decide +kernel
theorem okEmpty : walkOkJ jumps dropCuts cEmpty eEmpty = true := by decide +kernel
theorem okHead : ∀ b, walkOkJ jumps dropCuts (cHead b) (eHead b) = true := by decide +kernel
theorem okNext : ∀ b, walkOkJ jumps dropCuts (cNext b) (eNext b) = true := by decide +kernel
theorem okOuterA : walkOkJ jumps dropCuts cOuterA eOuterA = true := by decide +kernel
theorem okTest : walkOkJ jumps dropCuts cTest eTest = true := by decide +kernel
theorem okOuterB : walkOkJ jumps dropCuts cOuterB eOuterB = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
