module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 17, from `c16` to `c17` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w17 := run code jt [c17.i] c16.i c16.S

public section

theorem edge17 : edgeOk2 (σAt w17.S0 c17 712) c16 c17 9 w17.S0 dirtyB = true := by heavy_decide

theorem facts17 : factsOk Rz (σAt w17.S0 c17 712) F16 F17 (mulSumSpec Rz formulaA) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
