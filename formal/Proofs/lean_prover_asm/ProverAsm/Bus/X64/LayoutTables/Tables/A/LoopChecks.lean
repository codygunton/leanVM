module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Fmt
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Fmt
import ProverAsm.Heavy

/-!
# `tables`' phase A: the checks of the `in_` loop, and the calls of the `inw_` loop

The kernel decides each check for all names of the loop at once, so the checks of `A/Loops` are in three modules.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

public section

theorem chkF1_ok : ∀ j < 25, chkPair (aF1 j) (aF1R j) j = true := by heavy_decide

theorem chkF1P_ok : ∀ j < 25, chkPush (aF1R j) (nxtF 25 aF1 (aF2 0) j) (18 + j) 88 = true := by heavy_decide

theorem chkF3_ok : ∀ j < 27, chkLit (aF3 j) (aF3R j) tmplInw j = true := by heavy_decide

end

end ProverAsm.Bus.X64.LayoutTables.Tables
