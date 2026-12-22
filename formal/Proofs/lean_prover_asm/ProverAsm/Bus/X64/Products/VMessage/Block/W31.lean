module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 31, from `c30` to `c31` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w31 := run code jt [c31.i] c30.i c30.S

public section

theorem edge31 : edgeOk2 (σAt w31.S0 c31 1036) c30 c31 9 w31.S0 dirtyB = true := by heavy_decide

theorem facts31 : factsOk Rz (σAt w31.S0 c31 1036) F30 F31 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
