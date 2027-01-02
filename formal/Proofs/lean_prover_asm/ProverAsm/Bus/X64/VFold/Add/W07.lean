module

public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 7, from `c6` to `c7` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w7 := run code jumpTargets [c7.i] c6.i c6.S

public section

theorem edge7 : edgeOkF 532 (σAt w7.S0 c7 532) c6 c7 16 w7.S0 dirtyB = true := by decide +kernel

theorem facts7 : factsOk Rz (σAt w7.S0 c7 532) F6 F7 (fun _ _ _ => []) = true := by decide +kernel

theorem keep7 : accKeep (σAt w7.S0 c7 532) F6 F7 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 7**, a step of the block keeping the accumulators. -/
theorem bs7 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c6 c7 F6 F7 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w7 rfl edge7 facts7 keep7

end

end ProverAsm.Bus.X64.VFold.Add
