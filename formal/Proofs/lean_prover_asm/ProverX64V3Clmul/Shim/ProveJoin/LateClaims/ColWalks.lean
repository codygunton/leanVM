module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.ColCuts
public meta import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.ColCuts
import ProverAsm.Heavy

/-!
# The tables' columns become claims: the walks have the leaves of the templates
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open ProverX64V3Clmul.Shim.ProveJoin.BusTables

set_option maxRecDepth 20000

public section

theorem okRoom204 : walkOkJ colJ colCuts cRoom204 eRoom204 = true := by decide +kernel
theorem okRoomR : walkOkJ colJ colCuts cRoomR eRoomR = true := by decide +kernel
theorem okTabs : walkOkJ colJ colCuts cTabs eTabs = true := by decide +kernel
theorem okNum : ∀ t < 6, walkOkJ colJ colCuts (cNum t) (eNum t) = true := by decide +kernel
theorem okFirstCol : ∀ t < 6, walkOkJ colJ colCuts (cFirstCol t) (eFirstCol t) = true := by decide +kernel
theorem okNextTab : ∀ t < 6, walkOkJ colJ colCuts (cNextTab t) (eNextTab t) = true := by decide +kernel
theorem okColHead : walkOkJ colJ colCuts cColHead eColHead = true := by decide +kernel
theorem okPtBuf : walkOkJ colJ colCuts cPtBuf ePtBuf = true := by decide +kernel
theorem okPtCopy : walkOkJ colJ colCuts cPtCopy ePtCopy = true := by decide +kernel
theorem okCopied : walkOkJ colJ colCuts cCopied eCopied = true := by decide +kernel
theorem okVals : walkOkJ colJ colCuts cVals eVals = true := by decide +kernel
theorem okValue : walkOkJ colJ colCuts cValue eValue = true := by decide +kernel
theorem okWrite : walkOkJ colJ colCuts cWrite eWrite = true := by decide +kernel
theorem okNextCol : walkOkJ colJ colCuts cNextCol eNextCol = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
