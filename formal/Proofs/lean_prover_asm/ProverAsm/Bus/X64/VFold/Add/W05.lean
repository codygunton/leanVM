module

public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 5, from `c4` to `c5` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w5 := run code jumpTargets [c5.i] c4.i c4.S

public section

theorem edge5 : edgeOkF 496 (σAt w5.S0 c5 496) c4 c5 16 w5.S0 dirtyB = true := by decide +kernel

theorem facts5 : factsOk Rz (σAt w5.S0 c5 496) F4 F5 (fun _ _ _ => []) = true := by decide +kernel

theorem keep5 : accKeep (σAt w5.S0 c5 496) F4 F5 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 5**, a step of the block keeping the accumulators. -/
theorem bs5 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c4 c5 F4 F5 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w5 rfl edge5 facts5 keep5

end

end ProverAsm.Bus.X64.VFold.Add
