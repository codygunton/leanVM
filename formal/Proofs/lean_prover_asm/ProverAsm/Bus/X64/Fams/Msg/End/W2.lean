module

public import ProverAsm.Bus.X64.Fams.Msg.End.Defs
public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.End.Defs
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the block's end, walk 2, from `c1153` to `c1194` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (σE redOk Fh0 Fx802 Fk142e Ftot)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk we2 := run code jumpTargets [c1194.i] c1153.i c1153.S

public section

theorem edgeE2 : edgeOk2 (σE we2.S0 c1194 18 340) c1153 c1194 18 we2.S0 limM = true := by heavy_decide

theorem factsE2 : factsOk EX (σE we2.S0 c1194 18 340) Fc1153 Fc1194 (fun _ _ _ => []) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Fams
