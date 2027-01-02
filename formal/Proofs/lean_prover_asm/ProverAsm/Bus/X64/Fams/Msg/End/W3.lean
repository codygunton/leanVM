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
import ProverAsm.Heavy

/-! # `fold_and_message_scalar`'s task: the block's end, walk 3, from `c1194` to the next block (`k459`), the next run (`r427`) or the final store -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (σE redOk Fh0 Fx802 Fk142e Ftot lkAll keeps advS totG)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk we3 := run code jumpTargets [k459.i, r427.i, f1243.i] c1194.i c1194.S

public section

/-- The next block's edge: the pair the block's end. -/
theorem t1194_k : lkAll (σE we3.S0 k459 17 34) [(54, .var 52)] && keeps (σE we3.S0 k459 17 34) (lfG ++ runKG ++ totG) &&
    fOk (σE we3.S0 k459 17 34) c1194 k459 = true := by heavy_decide

/-- The final store's edge: the output's word. -/
theorem t1194_f : lkAll (σE we3.S1 f1243 17 34) [(106, .load 2 56 8)] && keeps (σE we3.S1 f1243 17 34) lfG &&
    fOk (σE we3.S1 f1243 17 34) c1194 f1243 = true := by heavy_decide

/-- The next run's edge: the iterator past the run, its flag set, the position the run's end. -/
theorem t1194_r : lkAll (σE we3.S1 r427 17 34) [(103, .var 38), (100, advS (.var 43) (.var 48) (.var 37)),
    (102, .var 42), (101, .un .trunc .W32 (.bin .merge .W8 (.var 304) (.lit 1)))] &&
    keeps (σE we3.S1 r427 17 34) lfG && fOk (σE we3.S1 r427 17 34) c1194 r427 = true := by heavy_decide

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
