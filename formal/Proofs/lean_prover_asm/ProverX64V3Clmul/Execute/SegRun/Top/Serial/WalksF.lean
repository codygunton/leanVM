module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): `predict`'s ratio to `F64::inv` (798 to 894)

The walk through `predict`'s inline `F192` norm of `c1`'s word before `F64::inv`, each value's
term built once per distinct subterm (`sym_walk_shared`): its own module, for its size
(`WalksG` the products after it).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk_shared wRt := run code jt stops rt.i rt.S

/-! ## The leaves at their cuts (`leafOk`) -/

theorem okRt : ((run code jt stops rt.i rt.S).getD []).all (leafOk rt) = true := by
  rw [wRt]; decide +kernel

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
