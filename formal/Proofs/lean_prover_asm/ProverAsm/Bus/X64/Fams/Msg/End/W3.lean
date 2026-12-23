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

/-! # `fold_and_message_scalar`'s task: the block's end, walk 3, from `c1194` to the next block (`k459`), the next run (`r427`) or the final store -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (σE redOk Fh0 Fx802 Fk142e Ftot)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk we3 := run code jumpTargets [k459.i, r427.i, f1243.i] c1194.i c1194.S

public section

theorem edgeE3k : edgeOk2 (σE we3.S0 k459 17 34) c1194 k459 17 we3.S0 limM = true := by heavy_decide

theorem factsE3k : factsOk EX (σE we3.S0 k459 17 34) Fc1194 Fk142e (fun _ _ _ => []) = true := by
  heavy_decide

theorem edgeE3f : edgeOk2 (σE we3.S1 f1243 17 34) c1194 f1243 17 we3.S1 limM = true := by heavy_decide

theorem factsE3f : factsOk EX (σE we3.S1 f1243 17 34) Fc1194 Ftot (fun _ _ _ => []) = true := by
  heavy_decide

theorem edgeE3r : edgeOk2 (σE we3.S1 r427 17 34) c1194 r427 17 we3.S1 limM = true := by heavy_decide

theorem factsE3r : factsOk EX (σE we3.S1 r427 17 34) Fc1194 Ftot (fun _ _ _ => []) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Fams
