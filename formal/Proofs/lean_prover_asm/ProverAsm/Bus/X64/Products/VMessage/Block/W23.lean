module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 23, from `c22` to `c23` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w23 := run code jt [c23.i] c22.i c22.S

public section

theorem edge23 : edgeOk2 (σAt w23.S0 c23 892) c22 c23 9 w23.S0 dirtyB = true := by heavy_decide

theorem facts23 : factsOk Rz (σAt w23.S0 c23 892) F22 F23 (fun _ _ _ => []) = true := by heavy_decide

theorem keep23 : accKeep (σAt w23.S0 c23 892) F22 F23 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 23**, a step of the block keeping the accumulators. -/
theorem bs23 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c22 c23 F22 F23 S S :=
  bstepK (A := c22) (B := c23) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w23 rfl edge23 facts23
    keep23

end

end ProverAsm.Bus.X64.Products.VMessage
