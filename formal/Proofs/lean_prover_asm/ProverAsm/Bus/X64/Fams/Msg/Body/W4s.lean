module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 4s, from `c625s` to `c656s` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w4s := run code jumpTargets [c656s.i] c625s.i c625s.S

public section

theorem edge4s : edgeOk2 (σAt w4s.S0 c656s 261) c625s c656s 20 w4s.S0 limM = true := by heavy_decide

theorem facts4s : factsOk MXs (σAt w4s.S0 c656s 261) Fc625s Fc656s (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
