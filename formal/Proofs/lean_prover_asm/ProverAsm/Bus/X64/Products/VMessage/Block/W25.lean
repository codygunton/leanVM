module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 25, from `c24` to `c25` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w25 := run code jt [c25.i] c24.i c24.S

public section

theorem edge25 : edgeOk2 (σAt w25.S0 c25 928) c24 c25 9 w25.S0 dirtyB = true := by heavy_decide

theorem facts25 : factsOk Rz (σAt w25.S0 c25 928) F24 F25 (fun _ _ _ => []) = true := by heavy_decide

theorem keep25 : accKeep (σAt w25.S0 c25 928) F24 F25 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 25**, a step of the block keeping the accumulators. -/
theorem bs25 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c24 c25 F24 F25 S S :=
  bstepK (A := c24) (B := c25) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w25 rfl edge25 facts25
    keep25

end

end ProverAsm.Bus.X64.Products.VMessage
