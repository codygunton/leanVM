module

public import ProverAsm.Bus.X64.VFold.G3
public import ProverAsm.Bus.X64.VFold.Fast
public meta import ProverAsm.Bus.X64.VFold.G3
public meta import ProverAsm.Bus.X64.VFold.Fast

/-!
# `vertical::fold`'s task: the second input group's walks and their edges' checks: what its walks start from

The definitions and facts of `G3Walks` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- The edge from `rw3` to `rf3`: the group's rows, `3072 g + 2896` past the table less 1360. -/
def σRf3 : List (Nat × Sym) := [(44, .bin .sub .W64 (.bin .add .W64 (.var 35) (.var 48)) (.lit 1360))]

end

end ProverAsm.Bus.X64.VFold
