module

public import ProverAsm.Bus.X64.Table.F.CutsG
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.F.CutsG
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `table_sumcheck::prove`, phase `F`: the walks of the edges and the degrees
-/

namespace ProverAsm.Bus.X64.Table.F

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve

set_option Elab.async false

@[expose] public section

sym_walk wEh := run code jumpTargets stopsEG eh.i eh.S
sym_walk wEf := run code jumpTargets stopsEG ef.i ef.S
sym_walk wEs := run code jumpTargets stopsEG es.i es.S
sym_walk wEg := run code jumpTargets stopsEG eg.i eg.S
sym_walk wRp := run code jumpTargets stopsEG rp.i rp.S
sym_walk wRo1 := run code jumpTargets stopsEG ro1.i ro1.S
sym_walk wRc := run code jumpTargets stopsEG rc.i rc.S
sym_walk wRcc := run code jumpTargets stopsEG rcc.i rcc.S
sym_walk wG0 := run code jumpTargets stopsEG g0.i g0.S
sym_walk wGc := run code jumpTargets stopsEG gc.i gc.S
sym_walk wDl := run code jumpTargets stopsEG dl.i dl.S
sym_walk wDs1 := run code jumpTargets stopsEG ds1.i ds1.S
sym_walk wDs2 := run code jumpTargets stopsEG ds2.i ds2.S
sym_walk wD0 := run code jumpTargets stopsEG d0.i d0.S
sym_walk wAv := run code jumpTargets stopsEG av.i av.S
sym_walk wAsc := run code jumpTargets stopsEG asc.i asc.S

/-! ## The leaves -/

theorem okEh : walkOk calleeF stopsEG eh [es, ef, eg] (run code jumpTargets stopsEG eh.i eh.S) = true := by
  rw [wEh]; decide +kernel
theorem okEf : walkOk calleeF stopsEG ef [es, ef, eh, ez, rp, ro1, eg] (run code jumpTargets stopsEG ef.i ef.S) = true := by
  rw [wEf]; decide +kernel
theorem okEs : walkOk calleeF stopsEG es [ez, rp, ro1, eh] (run code jumpTargets stopsEG es.i es.S) = true := by
  rw [wEs]; decide +kernel
theorem okEg : walkOk calleeF stopsEG eg [es] (run code jumpTargets stopsEG eg.i eg.S) = true := by
  rw [wEg]; decide +kernel
theorem okRp : walkOk calleeF stopsEG rp [g0, u0, rc, rp, ro1] (run code jumpTargets stopsEG rp.i rp.S) = true := by
  rw [wRp]; decide +kernel
theorem okRo1 : walkOk calleeF stopsEG ro1 [g0, u0, rc] (run code jumpTargets stopsEG ro1.i ro1.S) = true := by
  rw [wRo1]; decide +kernel
theorem okRc : walkOk calleeF stopsEG rc [g0, u0, rc, rcc] (run code jumpTargets stopsEG rc.i rc.S) = true := by
  rw [wRc]; decide +kernel
theorem okRcc : walkOk calleeF stopsEG rcc [g0, u0, rc] (run code jumpTargets stopsEG rcc.i rcc.S) = true := by
  rw [wRcc]; decide +kernel
theorem okG0 : walkOk calleeF stopsEG g0 [gc] (run code jumpTargets stopsEG g0.i g0.S) = true := by
  rw [wG0]; decide +kernel
theorem okGc : walkOk calleeF stopsEG gc [dl] (run code jumpTargets stopsEG gc.i gc.S) = true := by
  rw [wGc]; decide +kernel
theorem okDl : walkOk calleeF stopsEG dl [ds1] (run code jumpTargets stopsEG dl.i dl.S) = true := by
  rw [wDl]; decide +kernel
theorem okDs1 : walkOk calleeF stopsEG ds1 [ds2] (run code jumpTargets stopsEG ds1.i ds1.S) = true := by
  rw [wDs1]; decide +kernel
theorem okDs2 : walkOk calleeF stopsEG ds2 [dl, d0, ag] (run code jumpTargets stopsEG ds2.i ds2.S) = true := by
  rw [wDs2]; decide +kernel
theorem okD0 : walkOk calleeF stopsEG d0 [asc] (run code jumpTargets stopsEG d0.i d0.S) = true := by
  rw [wD0]; decide +kernel
theorem okAv : walkOk calleeF stopsEG av [asc, ag] (run code jumpTargets stopsEG av.i av.S) = true := by
  rw [wAv]; decide +kernel
theorem okAsc : walkOk calleeF stopsEG asc [asc, ag] (run code jumpTargets stopsEG asc.i asc.S) = true := by
  rw [wAsc]; decide +kernel

/-- `d0`'s leaf at the vector loop: the lanes from column 0's degree, the columns from `0` and
`.LCPI336_0`'s `1, 2, 3, 4`. -/
theorem okD0Av : edgeOk2 (σV d0 av wD0.S0) d0 av 24 wD0.S0 [] = true := by decide +kernel

/-- The vector loop back to its head. -/
theorem okAvAv : edgeOk2 (σV av av wAv.S0) av av 24 wAv.S0 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Table.F
