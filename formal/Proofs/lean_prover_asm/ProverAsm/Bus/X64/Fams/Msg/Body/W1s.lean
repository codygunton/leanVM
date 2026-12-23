module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 1s, from `b501s` to `c566s` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w1s := run code jumpTargets [c566s.i] b501s.i b501s.S

public section

theorem edge1s : edgeOk2 (σAt w1s.S0 c566s 200) b501s c566s 20 w1s.S0 limM = true := by heavy_decide

theorem facts1s : factsOk MXs (σAt w1s.S0 c566s 200) Fb501 Fc566s (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
