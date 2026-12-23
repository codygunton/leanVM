module

public import ProverAsm.Bus.X64.Fams.Msg.End.Defs
public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Bus.X64.Rms.Ctl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.End.Defs
public meta import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: the block's end, walk 1, from `e1034` to `hi`'s panic or the sums reduced (`x1121`), then to `c1153` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (σE redOk Fh0 Fx802 Fk142e Ftot lkAll keeps)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk we0 := run code jumpTargets [x1121.i, p1358.i] e1034.i e1034.S
sym_walk we1 := run code jumpTargets [c1153.i] x1121.i x1121.S

public section

theorem edgeE0p : edgeOk2 (σE we0.S0 p1358 17 150) e1034 p1358 17 we0.S0 limM = true := by decide +kernel

theorem edgeE0 : edgeOk2 (σE we0.S1 x1121 17 150) e1034 x1121 17 we0.S1 limM = true := by decide +kernel

/-- Each of `Rms.redAt`'s lanes a reduction of its accumulator's words. -/
theorem redE0 : redOk (σE we0.S1 x1121 17 150) Fh0 = true := by decide +kernel

/-- The edge to the panic: the ghosts kept, the dirty ranges covered. -/
theorem f1034_p : fOk (σE we0.S0 p1358 17 150) e1034 p1358 = true := by decide +kernel

/-- The edge to `x1121`: `hi[block]` at `hiAt`, the loops' ghosts kept. -/
theorem t1034_x : lkAll (σE we0.S1 x1121 17 150) [(105, hiAt)] && keeps (σE we0.S1 x1121 17 150) loopG &&
    fOk (σE we0.S1 x1121 17 150) e1034 x1121 = true := by decide +kernel

theorem edgeE1 : edgeOk2 (σE we1.S0 c1153 18 300) x1121 c1153 18 we1.S0 limM = true := by decide +kernel

theorem factsE1 : factsOk EX (σE we1.S0 c1153 18 300) Fx802 Fc1153 (fun _ _ _ => []) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Fams
