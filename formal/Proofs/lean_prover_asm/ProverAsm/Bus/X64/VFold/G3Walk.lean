module

public import ProverAsm.Bus.X64.VFold.G3
public import ProverAsm.Bus.X64.VFold.Fast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.G3
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy

/-!
# `vertical::fold`'s task: `g2`'s walk and its edges' checks
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wG2 := run code jumpTargets cuts g2.i g2.S

theorem g2_rw : edgeOk2 σG3R g2 rw3 15 wG2.S0 dirtyB = true ∧
    (g2.dirty ++ dirtyB).all (covered σG3R [] g2 rw3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 47) (by decide +kernel), by decide +kernel⟩

theorem g2_past : edgeOk2 (onesσ 600) g2 fo 15 wG2.S1 dirtyB = true ∧
    (g2.dirty ++ dirtyB).all (covered (onesσ 600) [] g2 fo) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 600) (by decide +kernel), by decide +kernel⟩

theorem g2_cpy : callOk2 [] [] (resS 7168 600) g2 fo 15 wG2.S2 dirtyC [(8, 7168, 7168 + 1536)] [] = true ∧
    (g2.dirty ++ dirtyB ++ [(8, 7168, 7168 + 1536)]).all (covered [] (exOf [] (resS 7168 600)) g2 fo) = true :=
  ⟨callOk2_of_callOkF (k0 := 1000) (by decide +kernel), by decide +kernel⟩

theorem g2_last : edgeOk2 σG3F g2 f3 15 wG2.S3 dirtyB = true ∧
    (g2.dirty ++ dirtyB).all (covered σG3F [] g2 f3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 38) (by decide +kernel), by decide +kernel⟩

theorem g2_probe : edgeOk2 σG3P g2 p3 15 wG2.S4 dirtyB = true ∧
    (g2.dirty ++ dirtyB).all (covered σG3P [] g2 p3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 38) (by decide +kernel), by decide +kernel⟩

theorem g2_regs : wG2.S2.reg .rdi = some (.ptr 8 7168) ∧ wG2.S2.reg .rdx = some (.lit 1536) ∧
    wG2.S2.reg .rsp = some (.ptr 8 (-8)) ∧ wG2.S2.reg .rsi = some (grpS y1) := by
  heavy_decide

end

end ProverAsm.Bus.X64.VFold
