module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 5s, from `c656s` to `c676s` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w5s := run code jumpTargets [c676s.i] c656s.i c656s.S

public section

theorem edge5s : edgeOk2 (σAt w5s.S0 c676s 273) c656s c676s 20 w5s.S0 limM = true := by heavy_decide

theorem facts5s : factsOk MXs (σAt w5s.S0 c676s 273) Fc656s Fc676s (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
