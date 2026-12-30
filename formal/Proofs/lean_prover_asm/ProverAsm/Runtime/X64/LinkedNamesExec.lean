module

public import ProverAsm.Runtime.X64.LinkedNames
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Heavy

/-!
# The names of the executor's own objects are apart from Prove's image

`execOnly_names`: `ObjectNames proveImage execOnly`, the condition of `objects_of_layout` for `ExecOnlyAt`.
-/

namespace ProverAsm.Runtime.X64

open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce

public section

/-- **No object of `execOnly` has the name of a GOT slot, of a static or of a `tls_index` of Prove's image.** -/
theorem execOnly_names : ObjectNames proveImage execOnly := objectNames_of_check (by decide +kernel)

end

#guard_axioms execOnly_names

end ProverAsm.Runtime.X64
