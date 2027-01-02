module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 21, from `c20` to `c21` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w21 := run code jt [c21.i] c20.i c20.S

public section

theorem edge21 : edgeOk2 (σAt w21.S0 c21 856) c20 c21 9 w21.S0 dirtyB = true := by heavy_decide

theorem facts21 : factsOk Rz (σAt w21.S0 c21 856) F20 F21 (fun _ _ _ => []) = true := by heavy_decide

theorem keep21 : accKeep (σAt w21.S0 c21 856) F20 F21 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 21**, a step of the block keeping the accumulators. -/
theorem bs21 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c20 c21 F20 F21 S S :=
  bstepK (A := c20) (B := c21) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w21 rfl edge21 facts21
    keep21

end

end ProverAsm.Bus.X64.Products.VMessage
