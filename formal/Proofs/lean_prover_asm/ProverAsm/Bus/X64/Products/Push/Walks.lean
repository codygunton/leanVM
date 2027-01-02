module

public import ProverAsm.Bus.X64.Products.Push.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Push.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# An inlined `ps.add_scalar(x)`: the walks of its copies (x86-64)
-/

namespace ProverAsm.Bus.X64.Products.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

public section

theorem root_ok : ∀ j < 2, (root j).ok = true := by decide +kernel

theorem node_ok : ∀ j < 6, (node j).ok = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Push
