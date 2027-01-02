module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 20, from `c19` to `c20` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w20 := run code jt [c20.i] c19.i c19.S

public section

theorem edge20 : edgeOk2 (σAt w20.S0 c20 844) c19 c20 9 w20.S0 dirtyB = true := by heavy_decide

theorem facts20 : factsOk Rz (σAt w20.S0 c20 844) F19 F20 (fun _ _ _ => []) = true := by heavy_decide

theorem keep20 : accKeep (σAt w20.S0 c20 844) F19 F20 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 20**, a step of the block keeping the accumulators. -/
theorem bs20 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c19 c20 F19 F20 S S :=
  bstepK (A := c19) (B := c20) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w20 rfl edge20 facts20
    keep20

end

end ProverAsm.Bus.X64.Products.VMessage
