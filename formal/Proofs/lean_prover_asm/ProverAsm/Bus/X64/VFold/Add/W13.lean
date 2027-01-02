module

public import ProverAsm.Bus.X64.VFold.Add.DefsB
public meta import ProverAsm.Bus.X64.VFold.Add.DefsB
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 13, from `c12` to `c13` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w13 := run code jumpTargets [c13.i] c12.i c12.S

public section

theorem edge13 : edgeOkF 640 (σAt w13.S0 c13 640) c12 c13 16 w13.S0 dirtyB = true := by decide +kernel

theorem facts13 : factsOk Rz (σAt w13.S0 c13 640) F12 F13 (fun _ _ _ => []) = true := by decide +kernel

theorem keep13 : accKeep (σAt w13.S0 c13 640) F12 F13 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 13**, a step of the block keeping the accumulators. -/
theorem bs13 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c12 c13 F12 F13 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w13 rfl edge13 facts13 keep13

end

end ProverAsm.Bus.X64.VFold.Add
