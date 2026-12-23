module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 7, from `c720` to `c736` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w7 := run code jumpTargets [c736.i] c720.i c720.S

public section

theorem edge7 : edgeOk2 (σAt w7.S0 c736 301) c720 c736 19 w7.S0 limM = true := by heavy_decide

theorem facts7 : factsOk MX (σAt w7.S0 c736 301) Fc720 Fc736 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
