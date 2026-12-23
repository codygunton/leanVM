module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 1o, from `b501o` to `c566o` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w1o := run code jumpTargets [c566o.i] b501o.i b501o.S

public section

theorem edge1o : edgeOk2 (σAt w1o.S0 c566o 200) b501o c566o 19 w1o.S0 limM = true := by heavy_decide

theorem facts1o : factsOk MXo (σAt w1o.S0 c566o 200) Fb501 Fc566o (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
