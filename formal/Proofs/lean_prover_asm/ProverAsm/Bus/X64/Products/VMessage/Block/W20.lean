module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 20, from `c19` to `c20` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w20 := run code jt [c20.i] c19.i c19.S

public section

theorem edge20 : edgeOk2 (σAt w20.S0 c20 844) c19 c20 9 w20.S0 dirtyB = true := by heavy_decide

theorem facts20 : factsOk Rz (σAt w20.S0 c20 844) F19 F20 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
