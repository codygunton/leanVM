module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.DefsB
public meta import ProverAsm.Bus.X64.VFold.Add.DefsB
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 23, from `c22` to `c23` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w23 := run code jumpTargets [c23.i] c22.i c22.S

public section

theorem edge23 : edgeOkF 892 (σAt w23.S0 c23 892) c22 c23 16 w23.S0 dirtyB = true := by decide +kernel

theorem facts23 : factsOk Rz (σAt w23.S0 c23 892) F22 F23 (fun _ _ _ => []) = true := by decide +kernel

theorem keep23 : accKeep (σAt w23.S0 c23 892) F22 F23 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 23**, a step of the block keeping the accumulators. -/
theorem bs23 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c22 c23 F22 F23 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w23 rfl edge23 facts23 keep23

end

end ProverAsm.Bus.X64.VFold.Add
