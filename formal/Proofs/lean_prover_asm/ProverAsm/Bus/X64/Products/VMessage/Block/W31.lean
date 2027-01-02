module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 31, from `c30` to `c31` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w31 := run code jt [c31.i] c30.i c30.S

public section

theorem edge31 : edgeOk2 (σAt w31.S0 c31 1036) c30 c31 9 w31.S0 dirtyB = true := by heavy_decide

theorem facts31 : factsOk Rz (σAt w31.S0 c31 1036) F30 F31 (fun _ _ _ => []) = true := by heavy_decide

theorem keep31 : accKeep (σAt w31.S0 c31 1036) F30 F31 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 31**, a step of the block keeping the accumulators. -/
theorem bs31 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c30 c31 F30 F31 S S :=
  bstepK (A := c30) (B := c31) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w31 rfl edge31 facts31
    keep31

end

end ProverAsm.Bus.X64.Products.VMessage
