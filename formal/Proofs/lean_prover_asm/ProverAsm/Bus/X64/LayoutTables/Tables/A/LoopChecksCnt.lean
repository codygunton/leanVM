module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Fmt
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Fmt

/-!
# `tables`' phase A: the checks of the pushes of the `inw_` loop, and the `cnt_` loop

The kernel decides each check for all names of the loop at once, so the checks of `A/Loops` are in three modules.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

public section

theorem chkF3P_ok : ∀ j < 27, chkPush (aF3R j) (nxtF 27 aF3 (aF4 0) j) (79 + j) 1416 = true := by heavy_decide

theorem chkF4_ok : ∀ j < 30, chkLit (aF4 j) (aF4' j) tmplCnt j = true := by heavy_decide

theorem chkF4P_ok : ∀ j < 29, chkPush (aF4' j) (nxtF 29 aF4 (aF4 29) j) (106 + j) 1416 = true := by heavy_decide

end

end ProverAsm.Bus.X64.LayoutTables.Tables
