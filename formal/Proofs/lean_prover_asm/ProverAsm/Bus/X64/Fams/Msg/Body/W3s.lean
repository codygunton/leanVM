module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 3s, from `c603s` to `c625s` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w3s := run code jumpTargets [c625s.i] c603s.i c603s.S

public section

theorem edge3s : edgeOk2 (σAt w3s.S0 c625s 247) c603s c625s 20 w3s.S0 limM = true := by heavy_decide

theorem facts3s : factsOk MXs (σAt w3s.S0 c625s 247) Fc603s Fc625s (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
