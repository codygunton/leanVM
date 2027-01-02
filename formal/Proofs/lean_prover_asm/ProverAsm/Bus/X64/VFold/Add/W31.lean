module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 31, from `c30` to `c31` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w31 := run code jumpTargets [c31.i] c30.i c30.S

public section

theorem edge31 : edgeOkF 1036 (σAt w31.S0 c31 1036) c30 c31 16 w31.S0 dirtyB = true := by decide +kernel

theorem facts31 : factsOk Rz (σAt w31.S0 c31 1036) F30 F31 (fun _ _ _ => []) = true := by decide +kernel

theorem keep31 : accKeep (σAt w31.S0 c31 1036) F30 F31 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 31**, a step of the block keeping the accumulators. -/
theorem bs31 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c30 c31 F30 F31 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w31 rfl edge31 facts31 keep31

end

end ProverAsm.Bus.X64.VFold.Add
