module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 25, from `c24` to `c25` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w25 := run code jumpTargets [c25.i] c24.i c24.S

public section

theorem edge25 : edgeOkF 928 (σAt w25.S0 c25 928) c24 c25 16 w25.S0 dirtyB = true := by decide +kernel

theorem facts25 : factsOk Rz (σAt w25.S0 c25 928) F24 F25 (fun _ _ _ => []) = true := by decide +kernel

theorem keep25 : accKeep (σAt w25.S0 c25 928) F24 F25 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 25**, a step of the block keeping the accumulators. -/
theorem bs25 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c24 c25 F24 F25 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w25 rfl edge25 facts25 keep25

end

end ProverAsm.Bus.X64.VFold.Add
