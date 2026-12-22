module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 2, from `c1` to `c2` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w2 := run code jt [c2.i] c1.i c1.S

public section

theorem edge2 : edgeOk2 (σAt w2.S0 c2 448) c1 c2 9 w2.S0 dirtyB = true := by heavy_decide

theorem facts2 : factsOk Rz (σAt w2.S0 c2 448) F1 F2 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
