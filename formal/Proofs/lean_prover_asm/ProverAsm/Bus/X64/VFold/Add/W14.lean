module

public import ProverAsm.Bus.X64.VFold.Add.DefsB
public meta import ProverAsm.Bus.X64.VFold.Add.DefsB
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast

/-! # `vertical::fold`'s task: the `add_message` block's walk 14, from `c13` to `c14` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w14 := run code jumpTargets [c14.i] c13.i c13.S

public section

theorem edge14 : edgeOkF 664 (σAt w14.S0 c14 664) c13 c14 16 w14.S0 dirtyB = true := by heavy_decide

theorem facts14 : factsOk Rz (σAt w14.S0 c14 664) F13 F14 (fun _ _ _ => []) = true := by heavy_decide

theorem keep14 : accKeep (σAt w14.S0 c14 664) F13 F14 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 14**, a step of the block keeping the accumulators. -/
theorem bs14 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c13 c14 F13 F14 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w14 rfl edge14 facts14 keep14

end

end ProverAsm.Bus.X64.VFold.Add
