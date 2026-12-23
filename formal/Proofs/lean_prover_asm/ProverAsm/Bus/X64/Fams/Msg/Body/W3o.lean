module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 3o, from `c603o` to `c625o` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w3o := run code jumpTargets [c625o.i] c603o.i c603o.S

public section

theorem edge3o : edgeOk2 (σAt w3o.S0 c625o 247) c603o c625o 19 w3o.S0 limM = true := by heavy_decide

theorem facts3o : factsOk MXo (σAt w3o.S0 c625o 247) Fc603o Fc625o (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
