module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 12, from `c11` to `c12` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w12 := run code jt [c12.i] c11.i c11.S

public section

theorem edge12 : edgeOk2 (σAt w12.S0 c12 628) c11 c12 9 w12.S0 dirtyB = true := by heavy_decide

theorem facts12 : factsOk Rz (σAt w12.S0 c12 628) F11 F12 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
