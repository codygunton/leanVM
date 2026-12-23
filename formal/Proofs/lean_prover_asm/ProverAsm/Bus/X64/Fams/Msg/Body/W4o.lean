module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 4o, from `c625o` to `c656o` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w4o := run code jumpTargets [c656o.i] c625o.i c625o.S

public section

theorem edge4o : edgeOk2 (σAt w4o.S0 c656o 261) c625o c656o 19 w4o.S0 limM = true := by heavy_decide

theorem facts4o : factsOk MXo (σAt w4o.S0 c656o 261) Fc625o Fc656o (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
