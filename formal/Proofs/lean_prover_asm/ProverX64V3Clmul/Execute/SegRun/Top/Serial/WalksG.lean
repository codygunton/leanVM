module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): `predict`'s ratio after `F64::inv` (895 to 975)

The walks from `F64::inv`'s return through the two products by the inverse (895 to 922, 922 to
975), each value's term built once per distinct subterm (`sym_walk_shared`): their own module,
for their size.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk_shared wRtInv := run code jt stops rtInv.i rtInv.S
sym_walk_shared wRtM := run code jt stops rtM.i rtM.S

theorem okRtInv : ((run code jt stops rtInv.i rtInv.S).getD []).all (leafOk rtInv) = true := by
  rw [wRtInv]; decide +kernel

theorem okRtM : ((run code jt stops rtM.i rtM.S).getD []).all (leafOk rtM) = true := by
  rw [wRtM]; decide +kernel

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
