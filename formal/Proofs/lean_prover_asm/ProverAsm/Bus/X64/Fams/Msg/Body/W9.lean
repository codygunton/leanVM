module

public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Bus.X64.Rms.Ctl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.Rms.Ctl

/-! # `fold_and_message_scalar`'s task: the pair's body, walk 9, from `c759` to the next pair's head (`h994`) or the block's end (`e1034`) -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (Fh0 accSpec lkAll keeps)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk w9 := run code jumpTargets [h994.i, e1034.i] c759.i c759.S

public section

theorem edge9e : edgeOk2 (σAt w9.S0 e1034 54) c759 e1034 17 w9.S0 limM = true := by heavy_decide

theorem facts9e : factsOk MX (σAt w9.S0 e1034 54) Fc759 Fh0 (accSpec MX) = true := by heavy_decide

theorem edge9 : edgeOk2 (σAt w9.S0 h994 54) c759 h994 17 w9.S0 limM = true := by heavy_decide

theorem facts9 : factsOk MX (σAt w9.S0 h994 54) Fc759 Fh0 (accSpec MX) = true := by heavy_decide

theorem t759_h : lkAll (σAt w9.S0 h994 54) [(54, .bin .add .W64 (.var 54) (.lit 1)), (61, .bin .add .W64 (.lit 8) (.var 61)),
    (62, .bin .add .W64 (.lit 2) (.var 62)), (63, .bin .add .W64 (.lit 192) (.var 63))] &&
    keeps (σAt w9.S0 h994 54) loopG = true := by heavy_decide

theorem t759_e : keeps (σAt w9.S0 e1034 54) loopG = true := by heavy_decide

theorem new759 : Fh0.all (fun q => ((σAt w9.S0 h994 54).lookup q.1).isSome) = true := by heavy_decide

theorem new759e : Fh0.all (fun q => ((σAt w9.S0 e1034 54).lookup q.1).isSome) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
