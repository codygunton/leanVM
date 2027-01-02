module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast

/-! # `vertical::fold`'s task: the `add_message` block's walk 30, from `c29` to `c30` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w30 := run code jumpTargets [c30.i] c29.i c29.S

public section

theorem edge30 : edgeOkF 1024 (σAt w30.S0 c30 1024) c29 c30 16 w30.S0 dirtyB = true := by heavy_decide

theorem facts30 : factsOk Rz (σAt w30.S0 c30 1024) F29 F30 (fun _ _ _ => []) = true := by heavy_decide

theorem keep30 : accKeep (σAt w30.S0 c30 1024) F29 F30 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 30**, a step of the block keeping the accumulators. -/
theorem bs30 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c29 c30 F29 F30 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w30 rfl edge30 facts30 keep30

end

end ProverAsm.Bus.X64.VFold.Add
