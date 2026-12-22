module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 32, from `c31` to `c32` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w32 := run code jt [c32.i] c31.i c31.S

public section

theorem edge32 : edgeOk2 (σAt w32.S0 c32 1060) c31 c32 9 w32.S0 dirtyB = true := by heavy_decide

theorem facts32 : factsOk Rz (σAt w32.S0 c32 1060) F31 F32 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
