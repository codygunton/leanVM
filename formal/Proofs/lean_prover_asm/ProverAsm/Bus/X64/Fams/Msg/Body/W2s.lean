module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 2s, from `c566s` to `c603s` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w2s := run code jumpTargets [c603s.i] c566s.i c566s.S

public section

theorem edge2s : edgeOk2 (σAt w2s.S0 c603s 231) c566s c603s 20 w2s.S0 limM = true := by heavy_decide

theorem facts2s : factsOk MXs (σAt w2s.S0 c603s 231) Fc566s Fc603s (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
