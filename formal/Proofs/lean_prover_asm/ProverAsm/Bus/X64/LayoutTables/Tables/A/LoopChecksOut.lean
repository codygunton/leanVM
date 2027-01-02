module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Fmt
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Fmt

/-!
# `tables`' phase A: the checks of the `out_` loop

The kernel decides each check for all names of the loop at once, so the checks of `A/Loops` are in three modules.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

public section

theorem chkF2_ok : ∀ j < 36, chkLit (aF2 j) (aF2R j) tmplOut j = true := by heavy_decide

theorem chkF2P_ok : ∀ j < 36, chkPush (aF2R j) (nxtF 36 aF2 (aF3 0) j) (43 + j) 1416 = true := by heavy_decide

end

end ProverAsm.Bus.X64.LayoutTables.Tables
