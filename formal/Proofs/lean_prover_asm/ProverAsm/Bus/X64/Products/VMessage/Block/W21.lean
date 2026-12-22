module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 21, from `c20` to `c21` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w21 := run code jt [c21.i] c20.i c20.S

public section

theorem edge21 : edgeOk2 (σAt w21.S0 c21 856) c20 c21 9 w21.S0 dirtyB = true := by heavy_decide

theorem facts21 : factsOk Rz (σAt w21.S0 c21 856) F20 F21 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
