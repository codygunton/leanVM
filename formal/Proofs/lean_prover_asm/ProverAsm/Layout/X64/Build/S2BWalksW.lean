module

public import ProverAsm.Layout.X64.Build.S2BChkW
public meta import ProverAsm.Layout.X64.Build.S2BChkW
public meta import ProverAsm.Layout.X64.Build.S2BCuts
import ProverAsm.Heavy

/-!
# `split_stack` (S2), its windows' allocation and the placement loop's head: the walk checks with the leaves' checks

`w907G_ok`, `w916G_ok`, `w919G_ok`, `wL2G_ok` by the kernel (`walkOkBG`), one heavy walk check to a module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem w907G_ok : walkOkBG c907 tgt907 f907 = true := by
  heavy_decide
theorem w916G_ok : walkOkBG c916 tgt916 f916 = true := by
  heavy_decide
theorem w919G_ok : walkOkBG c919 tgt919 f919 = true := by
  heavy_decide
theorem wL2G_ok : walkOkBG cL2 tgtL2 fL2 = true := by
  heavy_decide

end

end ProverAsm.Layout.X64.Build
