module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 29, from `c28` to `c29` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w29 := run code jumpTargets [c29.i] c28.i c28.S

public section

theorem edge29 : edgeOkF 1000 (σAt w29.S0 c29 1000) c28 c29 16 w29.S0 dirtyB = true := by decide +kernel

theorem facts29 : factsOk Rz (σAt w29.S0 c29 1000) F28 F29 (fun _ _ _ => []) = true := by decide +kernel

theorem keep29 : accKeep (σAt w29.S0 c29 1000) F28 F29 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 29**, a step of the block keeping the accumulators. -/
theorem bs29 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c28 c29 F28 F29 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w29 rfl edge29 facts29 keep29

end

end ProverAsm.Bus.X64.VFold.Add
