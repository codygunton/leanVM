module

public import ProverAsm.Bus.X64.VFold.G3Walk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.G3Walk
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy

/-!
# `vertical::fold`'s task: the second input group's walks and their edges' checks

The search (`p3`, `f3`, `e3`) and the rows' paths (`rw3`, `rf3`, `pd3`). Every edge carries the
first input group staged (192 words), so the checks are `EdgeFast`'s and `Fast`'s.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wP3 := run code jumpTargets cuts p3.i p3.S
sym_walk wF3 := run code jumpTargets cuts f3.i f3.S
sym_walk wE3 := run code jumpTargets cuts e3.i e3.S
sym_walk wRw3 := run code jumpTargets cuts rw3.i rw3.S
sym_walk wRf3 := run code jumpTargets cuts rf3.i rf3.S
sym_walk wPd3 := run code jumpTargets cuts pd3.i pd3.S

/-- The edge from `rw3` to `rf3`: the group's rows, `3072 g + 2896` past the table less 1360. -/
def σRf3 : List (Nat × Sym) := [(44, .bin .sub .W64 (.bin .add .W64 (.var 35) (.var 48)) (.lit 1360))]

theorem p3_again_ok : edgeOk2 σP1 p3 p3 15 wP3.S0 dirtyB = true ∧
    (p3.dirty ++ dirtyB).all (covered σP1 [] p3 p3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 39) (by decide +kernel), by decide +kernel⟩

theorem p3_last_ok : edgeOk2 σP2 p3 f3 15 wP3.S1 dirtyB = true ∧
    (p3.dirty ++ dirtyB).all (covered σP2 [] p3 f3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 39) (by decide +kernel), by decide +kernel⟩

theorem f3_rw : edgeOk2 σRw f3 rw3 15 wF3.S0 dirtyB = true ∧
    (f3.dirty ++ dirtyB).all (covered σRw [] f3 rw3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 48) (by decide +kernel), by decide +kernel⟩

theorem f3_past : edgeOk2 (onesσ 600) f3 fo 15 wF3.S1 dirtyB = true ∧
    (f3.dirty ++ dirtyB).all (covered (onesσ 600) [] f3 fo) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 600) (by decide +kernel), by decide +kernel⟩

theorem f3_cpy : callOk2 [] [] (resS 7168 600) f3 fo 15 wF3.S2 dirtyC [(8, 7168, 7168 + 1536)] [] = true ∧
    (f3.dirty ++ dirtyB ++ [(8, 7168, 7168 + 1536)]).all (covered [] (exOf [] (resS 7168 600)) f3 fo) = true :=
  ⟨callOk2_of_callOkF (k0 := 1000) (by decide +kernel), by decide +kernel⟩

theorem f3_end : edgeOk2 σE f3 e3 15 wF3.S3 dirtyB = true ∧
    (f3.dirty ++ dirtyB).all (covered σE [] f3 e3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 38) (by decide +kernel), by decide +kernel⟩

theorem e3_ones : edgeOk2 (onesσ 600) e3 fo 15 wE3.S0 dirtyB = true ∧
    (e3.dirty ++ dirtyB).all (covered (onesσ 600) [] e3 fo) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 600) (by decide +kernel), by decide +kernel⟩

theorem e3_rw : edgeOk2 σRw e3 rw3 15 wE3.S1 dirtyB = true ∧
    (e3.dirty ++ dirtyB).all (covered σRw [] e3 rw3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 48) (by decide +kernel), by decide +kernel⟩

theorem e3_past : edgeOk2 (onesσ 600) e3 fo 15 wE3.S2 dirtyB = true ∧
    (e3.dirty ++ dirtyB).all (covered (onesσ 600) [] e3 fo) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 600) (by decide +kernel), by decide +kernel⟩

theorem e3_cpy : callOk2 [] [] (resS 7168 600) e3 fo 15 wE3.S3 dirtyC [(8, 7168, 7168 + 1536)] [] = true ∧
    (e3.dirty ++ dirtyB ++ [(8, 7168, 7168 + 1536)]).all (covered [] (exOf [] (resS 7168 600)) e3 fo) = true :=
  ⟨callOk2_of_callOkF (k0 := 1000) (by decide +kernel), by decide +kernel⟩

/-- The search's copies' registers: `memcpy` to 7168 of input group `2 g + 1` (ghost 47). -/
theorem f3e3_regs : wF3.S2.reg .rdi = some (.ptr 8 7168) ∧ wF3.S2.reg .rdx = some (.lit 1536) ∧
    wF3.S2.reg .rsp = some (.ptr 8 (-8)) ∧ wF3.S2.reg .rsi = some (grpS (.var 47)) ∧
    wE3.S3.reg .rdi = some (.ptr 8 7168) ∧ wE3.S3.reg .rdx = some (.lit 1536) ∧
    wE3.S3.reg .rsp = some (.ptr 8 (-8)) ∧ wE3.S3.reg .rsi = some (grpS (.var 47)) := by
  heavy_decide

theorem rw3_pd_ok : callOk2 [] [] [] rw3 pd3 15 wRw3.S1 dirtyC [(8, 4096, 4096 + 1536)] [] = true ∧
    (rw3.dirty ++ dirtyB ++ [(8, 4096, 4096 + 1536)]).all (covered [] (exOf [] []) rw3 pd3) = true ∧
    padW wRw3.S1 = true :=
  ⟨callOk2_of_callOkF (k0 := 1000) (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem rw3_regs : wRw3.S1.reg .rdi = some (.ptr 8 4096) ∧ wRw3.S1.reg .rsp = some (.ptr 8 (-8)) ∧
    wRw3.S1.reg .rdx = some (rdxS (minS (.bin .shl .W64 (.var 47) (.lit 6)))) ∧
    wRw3.S1.reg .rsi = some (rsiS (minS (.bin .shl .W64 (.var 47) (.lit 6)))) := by
  heavy_decide

theorem rw3_rf_ok : edgeOk2 σRf3 rw3 rf3 15 wRw3.S2 dirtyB = true ∧
    (rw3.dirty ++ dirtyB).all (covered σRf3 [] rw3 rf3) = true :=
  ⟨edgeOk2_of_edgeOkF (k0 := 44) (by decide +kernel), by decide +kernel⟩

theorem rf3_ok : callOk2 [] [] (resS 7168 600) rf3 fo 15 wRf3.S0 dirtyC [(8, 7168, 7168 + 1536)] [] = true ∧
    (rf3.dirty ++ dirtyB ++ [(8, 7168, 7168 + 1536)]).all (covered [] (exOf [] (resS 7168 600)) rf3 fo) = true ∧
    rowsW 15 0 wRf3.S0 = true :=
  ⟨callOk2_of_callOkF (k0 := 1000) (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem pd3_ok : callOk2 [] [] (resS 7168 600) pd3 fo 15 wPd3.S0 dirtyC [(8, 7168, 7168 + 1536)] [] = true ∧
    (pd3.dirty ++ dirtyB ++ [(8, 7168, 7168 + 1536)]).all (covered [] (exOf [] (resS 7168 600)) pd3 fo) = true ∧
    rowsW 8 4096 wPd3.S0 = true :=
  ⟨callOk2_of_callOkF (k0 := 1000) (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem rp3_regs : wRf3.S0.reg .rdi = some (.ptr 8 7168) ∧ wRf3.S0.reg .rdx = some (.lit 1536) ∧
    wRf3.S0.reg .rsp = some (.ptr 8 (-8)) ∧ wRf3.S0.reg .rsi = some (.ptr 8 1664) ∧
    wPd3.S0.reg .rdi = some (.ptr 8 7168) ∧ wPd3.S0.reg .rdx = some (.lit 1536) ∧
    wPd3.S0.reg .rsp = some (.ptr 8 (-8)) ∧ wPd3.S0.reg .rsi = some (.ptr 8 1664) := by
  heavy_decide

end

end ProverAsm.Bus.X64.VFold
