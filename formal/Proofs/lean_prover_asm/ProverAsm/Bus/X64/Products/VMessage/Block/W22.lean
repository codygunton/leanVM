module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 22, from `c21` to `c22` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w22 := run code jt [c22.i] c21.i c21.S

public section

theorem edge22 : edgeOk2 (σAt w22.S0 c22 880) c21 c22 9 w22.S0 dirtyB = true := by heavy_decide

theorem facts22 : factsOk Rz (σAt w22.S0 c22 880) F21 F22 (fun _ _ _ => []) = true := by heavy_decide

theorem keep22 : accKeep (σAt w22.S0 c22 880) F21 F22 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 22**, a step of the block keeping the accumulators. -/
theorem bs22 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c21 c22 F21 F22 S S :=
  bstepK (A := c21) (B := c22) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w22 rfl edge22 facts22
    keep22

end

end ProverAsm.Bus.X64.Products.VMessage
