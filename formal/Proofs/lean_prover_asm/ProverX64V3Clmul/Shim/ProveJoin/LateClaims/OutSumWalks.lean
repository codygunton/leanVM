module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumCuts
public meta import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumCuts
import ProverAsm.Heavy

/-!
# The output claim's sum and the input words' weights: the walks have the leaves of the templates
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open ProverX64V3Clmul.Shim.ProveJoin.BusTables

set_option maxRecDepth 20000

public section

theorem okZero : walkOkJ jumps sumCuts cZero eZero = true := by decide +kernel
theorem okTurn : walkOkJ jumps sumCuts cTurn eTurn = true := by decide +kernel
theorem okW27 : walkOkJ jumps sumCuts cW27 eW27 = true := by decide +kernel
theorem okW27N : walkOkJ jumps sumCuts cW27N eW27N = true := by decide +kernel
theorem okCopyI : walkOkJ jumps sumCuts cCopyI eCopyI = true := by decide +kernel
theorem okInW : walkOkJ jumps sumCuts cInW eInW = true := by decide +kernel
theorem okClaim : walkOkJ jumps sumCuts cClaim eClaim = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
