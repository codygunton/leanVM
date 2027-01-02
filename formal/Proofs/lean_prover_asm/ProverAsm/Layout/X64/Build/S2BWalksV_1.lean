module

public import ProverAsm.Layout.X64.Build.S2BChkW
public meta import ProverAsm.Layout.X64.Build.S2BChkW
public meta import ProverAsm.Layout.X64.Build.S2BCuts
import ProverAsm.Heavy

/-!
# `split_stack` (S2), the windows' vectorized loop, turns 4 to 7: the walk checks with the leaves' checks

`wWinV4_ok`, `wWinV5_ok`, `wWinV6_ok`, `wWinV7_ok` by the kernel (`walkOkBG`), a few turns to a module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wWinV4_ok : walkOkBG (cWinV 4) (tgtWinV 4) (fWinV 4) = true := by
  heavy_decide
theorem wWinV5_ok : walkOkBG (cWinV 5) (tgtWinV 5) (fWinV 5) = true := by
  heavy_decide
theorem wWinV6_ok : walkOkBG (cWinV 6) (tgtWinV 6) (fWinV 6) = true := by
  heavy_decide
theorem wWinV7_ok : walkOkBG (cWinV 7) (tgtWinV 7) (fWinV 7) = true := by
  heavy_decide

end

end ProverAsm.Layout.X64.Build
