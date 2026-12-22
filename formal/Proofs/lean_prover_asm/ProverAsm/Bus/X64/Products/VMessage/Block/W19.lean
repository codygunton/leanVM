module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 19, from `c18` to `c19` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w19 := run code jt [c19.i] c18.i c18.S

public section

theorem edge19 : edgeOk2 (σAt w19.S0 c19 820) c18 c19 9 w19.S0 dirtyB = true := by heavy_decide

theorem facts19 : factsOk Rz (σAt w19.S0 c19 820) F18 F19 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
