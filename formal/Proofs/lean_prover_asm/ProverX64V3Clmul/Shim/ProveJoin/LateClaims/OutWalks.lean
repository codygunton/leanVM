module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutCuts
public meta import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutCuts
import ProverAsm.Heavy

/-!
# The output claim's point and weights: the walks have the leaves of the templates
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open ProverX64V3Clmul.Shim.ProveJoin.BusTables

set_option maxRecDepth 20000

public section

theorem okPt : walkOkJ jumps outCuts cPt ePt = true := by decide +kernel
theorem okPtN : walkOkJ jumps outCuts cPtN ePtN = true := by decide +kernel
theorem okPtM : walkOkJ jumps outCuts cPtM ePtM = true := by decide +kernel
theorem okPtJ : walkOkJ jumps outCuts cPtJ ePtJ = true := by decide +kernel
theorem okW36 : walkOkJ jumps outCuts cW36 eW36 = true := by decide +kernel
theorem okW36N : walkOkJ jumps outCuts cW36N eW36N = true := by decide +kernel
theorem okCopy : walkOkJ jumps outCuts cCopy eCopy = true := by decide +kernel
theorem okOutW : walkOkJ jumps outCuts cOutW eOutW = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
