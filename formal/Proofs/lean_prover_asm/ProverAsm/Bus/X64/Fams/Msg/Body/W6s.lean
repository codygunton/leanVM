module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 6s, from `c676s` to `c720` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w6s := run code jumpTargets [c720.i] c676s.i c676s.S

public section

theorem edge6s : edgeOk2 (σAt w6s.S0 c720 285) c676s c720 19 w6s.S0 limM = true := by heavy_decide

theorem facts6s : factsOk MXs (σAt w6s.S0 c720 285) Fc676s Fc720 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
