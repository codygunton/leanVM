module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubCuts
public meta import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubCuts
import ProverAsm.Heavy

/-!
# The public input's claims, the slots and the call: the walks have the leaves of the templates
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open ProverX64V3Clmul.Shim.ProveJoin.BusTables

set_option maxRecDepth 20000

public section

theorem okKap : walkOkJ pubJ pubCuts cKap eKap = true := by decide +kernel
theorem okKapN : walkOkJ pubJ pubCuts cKapN eKapN = true := by decide +kernel
theorem okZeros : walkOkJ pubJ pubCuts cZeros eZeros = true := by decide +kernel
theorem okZeroed : walkOkJ pubJ pubCuts cZeroed eZeroed = true := by decide +kernel
theorem okLast : walkOkJ pubJ pubCuts cLast eLast = true := by decide +kernel
theorem okFst : walkOkJ pubJ pubCuts cFst eFst = true := by decide +kernel
theorem okClA : walkOkJ pubJ pubCuts cClA eClA = true := by decide +kernel
theorem okClB : walkOkJ pubJ pubCuts cClB eClB = true := by decide +kernel
theorem okClC : walkOkJ pubJ pubCuts cClC eClC = true := by decide +kernel
theorem okMv : walkOkJ pubJ pubCuts cMv eMv = true := by decide +kernel
theorem okApp : walkOkJ pubJ pubCuts cApp eApp = true := by decide +kernel
theorem okSlot : walkOkJ pubJ pubCuts cSlot eSlot = true := by decide +kernel
theorem okOwn : walkOkJ pubJ pubCuts cOwn eOwn = true := by decide +kernel
theorem okSlotB : walkOkJ pubJ pubCuts cSlotB eSlotB = true := by decide +kernel
theorem okSlotC : walkOkJ pubJ pubCuts cSlotC eSlotC = true := by decide +kernel
theorem okCount : walkOkJ pubJ pubCuts cCount eCount = true := by decide +kernel
theorem okArgs : walkOkJ pubJ pubCuts cArgs eArgs = true := by decide +kernel
theorem okBuf : ∀ j < 3, walkOkJ pubJ pubCuts (cBuf j) (eBuf j) = true := by decide +kernel
theorem okCpy : ∀ j < 3, walkOkJ pubJ pubCuts (cCpy j) (eCpy j) = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
