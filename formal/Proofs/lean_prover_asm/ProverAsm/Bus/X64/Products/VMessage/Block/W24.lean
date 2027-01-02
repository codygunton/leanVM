module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 24, from `c23` to `c24` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w24 := run code jt [c24.i] c23.i c23.S

public section

theorem edge24 : edgeOk2 (σAt w24.S0 c24 916) c23 c24 9 w24.S0 dirtyB = true := by heavy_decide

theorem facts24 : factsOk Rz (σAt w24.S0 c24 916) F23 F24 (fun _ _ _ => []) = true := by heavy_decide

theorem keep24 : accKeep (σAt w24.S0 c24 916) F23 F24 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 24**, a step of the block keeping the accumulators. -/
theorem bs24 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c23 c24 F23 F24 S S :=
  bstepK (A := c23) (B := c24) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w24 rfl edge24 facts24
    keep24

end

end ProverAsm.Bus.X64.Products.VMessage
