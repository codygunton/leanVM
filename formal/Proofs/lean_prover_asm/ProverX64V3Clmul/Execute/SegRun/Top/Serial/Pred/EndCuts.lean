module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): `predict`'s end, the walks

From `predict`'s end (989) to the drop of iteration 1's cursors (`sf`), the prediction put together (`sq`, `sv'`), and
its qualification.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- The templates with their calls' return addresses. -/
def pe' : Cut2 := { pe with ret := 1049 }
def sq' : Cut2 := { sq with ret := 1677 }

end

set_option Elab.async false

sym_walk wEPe := run code jt stops pe'.i pe'.S
sym_walk wESf := run code jt stops sf.i sf.S
sym_walk wESq := run code jt stops sq'.i sq'.S
sym_walk wESv := run code jt stops sv'.i sv'.S

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
