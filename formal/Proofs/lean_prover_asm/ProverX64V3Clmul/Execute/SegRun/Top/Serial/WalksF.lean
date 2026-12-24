module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): `predict`'s ratio (798 to 975)

The two walks through `predict`'s inline `F192` arithmetic (the norm of `c1`'s word before
`F64::inv`, the product by the inverse after it), each value's term built once per distinct
subterm (`sym_walk_shared`): their own module, for their size.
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
