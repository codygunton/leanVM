module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 3, from `c2` to `c3` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w3 := run code jt [c3.i] c2.i c2.S

public section

theorem edge3 : edgeOk2 (σAt w3.S0 c3 460) c2 c3 9 w3.S0 dirtyB = true := by heavy_decide

theorem facts3 : factsOk Rz (σAt w3.S0 c3 460) F2 F3 (fun _ _ _ => []) = true := by heavy_decide

theorem keep3 : accKeep (σAt w3.S0 c3 460) F2 F3 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 3**, a step of the block keeping the accumulators. -/
theorem bs3 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c2 c3 F2 F3 S S :=
  bstepK (A := c2) (B := c3) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w3 rfl edge3 facts3
    keep3

end

end ProverAsm.Bus.X64.Products.VMessage
