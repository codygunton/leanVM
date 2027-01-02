module

public import ProverAsm.Bus.X64.VFold.Add.DefsB
public meta import ProverAsm.Bus.X64.VFold.Add.DefsB
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
public meta import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy

/-! # `vertical::fold`'s task: the `add_message` block's walk 16, from `c15` to `c16` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w16 := run code jumpTargets [c16.i] c15.i c15.S

public section

theorem edge16 : edgeOkF 700 (σAt w16.S0 c16 700) c15 c16 16 w16.S0 dirtyB = true := by heavy_decide

theorem facts16 : factsOk Rz (σAt w16.S0 c16 700) F15 F16 (fun _ _ _ => []) = true := by heavy_decide

theorem keep16 : accKeep (σAt w16.S0 c16 700) F15 F16 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 16**, a step of the block keeping the accumulators. -/
theorem bs16 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c15 c16 F15 F16 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w16 rfl edge16 facts16 keep16

end

end ProverAsm.Bus.X64.VFold.Add
