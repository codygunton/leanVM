module

public import ProverAsm.Bus.X64.VFold.Add.DefsB
public meta import ProverAsm.Bus.X64.VFold.Add.DefsB
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 15, from `c14` to `c15` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w15 := run code jumpTargets [c15.i] c14.i c14.S

public section

theorem edge15 : edgeOkF 676 (σAt w15.S0 c15 676) c14 c15 16 w15.S0 dirtyB = true := by decide +kernel

theorem facts15 : factsOk Rz (σAt w15.S0 c15 676) F14 F15 (fun _ _ _ => []) = true := by decide +kernel

theorem keep15 : accKeep (σAt w15.S0 c15 676) F14 F15 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 15**, a step of the block keeping the accumulators. -/
theorem bs15 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c14 c15 F14 F15 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w15 rfl edge15 facts15 keep15

end

end ProverAsm.Bus.X64.VFold.Add
