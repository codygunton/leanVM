module

public import ProverAsm.Bus.X64.Products.RL.E.Cuts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.E.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s part e's walks, the serial fold and the slots

Per cut `c`, the walk `w<c>` (stopping at `stopsE`) and the check of its leaves (`walkOk`):
every leaf at a cut of `eTgts` passes `edgeOk2`, every call returning to one `callOk2` with
its callee's results and ranges (`callee`), every other leaf is at the call of a stop entry
(`eStops`); decided on the compiled walk. The states are shared (`sym_walk_shared`).
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared wVe := run code jumpTargets stopsE (CD.ve).i (CD.ve).S
sym_walk_shared wSl := run code jumpTargets stopsE (sl).i (sl).S
sym_walk_shared wSf := run code jumpTargets stopsE (sf).i (sf).S
sym_walk_shared wTi0 := run code jumpTargets stopsE (ti0).i (ti0).S
sym_walk_shared wTq := run code jumpTargets stopsE (tq).i (tq).S
sym_walk_shared wPm := run code jumpTargets stopsE (pm).i (pm).S
sym_walk_shared wZs := run code jumpTargets stopsE (zs).i (zs).S
sym_walk_shared wZ4 := run code jumpTargets stopsE (z4).i (z4).S
sym_walk_shared wZ1 := run code jumpTargets stopsE (z1).i (z1).S
sym_walk_shared wZj := run code jumpTargets stopsE (zj).i (zj).S
sym_walk_shared wTi8535 := run code jumpTargets stopsE (ti 8535).i (ti 8535).S
sym_walk_shared wTi8539 := run code jumpTargets stopsE (ti 8539).i (ti 8539).S
sym_walk_shared wC944 := run code jumpTargets stopsE (c944).i (c944).S
sym_walk_shared wC967 := run code jumpTargets stopsE (c967).i (c967).S
sym_walk_shared wC947 := run code jumpTargets stopsE (c947).i (c947).S
sym_walk_shared wPb := run code jumpTargets stopsE (pb).i (pb).S

theorem okVe : walkOk callee eStops (CD.ve) eTgts (run code jumpTargets stopsE (CD.ve).i (CD.ve).S) = true := by
  heavy_decide

theorem okSl : walkOk callee eStops (sl) eTgts (run code jumpTargets stopsE (sl).i (sl).S) = true := by
  heavy_decide

theorem okSf : walkOk callee eStops (sf) eTgts (run code jumpTargets stopsE (sf).i (sf).S) = true := by
  heavy_decide

theorem okTi0 : walkOk callee eStops (ti0) eTgts (run code jumpTargets stopsE (ti0).i (ti0).S) = true := by
  heavy_decide

theorem okTq : walkOk callee eStops (tq) eTgts (run code jumpTargets stopsE (tq).i (tq).S) = true := by
  heavy_decide

theorem okPm : walkOk callee eStops (pm) eTgts (run code jumpTargets stopsE (pm).i (pm).S) = true := by
  heavy_decide

theorem okZs : walkOk callee eStops (zs) eTgts (run code jumpTargets stopsE (zs).i (zs).S) = true := by
  heavy_decide

theorem okZ4 : walkOk callee eStops (z4) eTgts (run code jumpTargets stopsE (z4).i (z4).S) = true := by
  heavy_decide

theorem okZ1 : walkOk callee eStops (z1) eTgts (run code jumpTargets stopsE (z1).i (z1).S) = true := by
  heavy_decide

theorem okZj : walkOk callee eStops (zj) eTgts (run code jumpTargets stopsE (zj).i (zj).S) = true := by
  heavy_decide

theorem okTi8535 : walkOk callee eStops (ti 8535) eTgts (run code jumpTargets stopsE (ti 8535).i (ti 8535).S) = true := by
  heavy_decide

theorem okTi8539 : walkOk callee eStops (ti 8539) eTgts (run code jumpTargets stopsE (ti 8539).i (ti 8539).S) = true := by
  heavy_decide

theorem okC944 : walkOk callee eStops (c944) eTgts (run code jumpTargets stopsE (c944).i (c944).S) = true := by
  heavy_decide

theorem okC967 : walkOk callee eStops (c967) eTgts (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  heavy_decide

theorem okC947 : walkOk callee eStops (c947) eTgts (run code jumpTargets stopsE (c947).i (c947).S) = true := by
  heavy_decide

theorem okPb : walkOk callee eStops (pb) eTgts (run code jumpTargets stopsE (pb).i (pb).S) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.E
