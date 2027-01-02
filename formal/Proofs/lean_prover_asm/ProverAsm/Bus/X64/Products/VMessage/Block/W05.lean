module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 5, from `c4` to `c5` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w5 := run code jt [c5.i] c4.i c4.S

public section

theorem edge5 : edgeOk2 (σAt w5.S0 c5 496) c4 c5 9 w5.S0 dirtyB = true := by heavy_decide

theorem facts5 : factsOk Rz (σAt w5.S0 c5 496) F4 F5 (fun _ _ _ => []) = true := by heavy_decide

theorem keep5 : accKeep (σAt w5.S0 c5 496) F4 F5 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 5**, a step of the block keeping the accumulators. -/
theorem bs5 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c4 c5 F4 F5 S S :=
  bstepK (A := c4) (B := c5) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w5 rfl edge5 facts5
    keep5

end

end ProverAsm.Bus.X64.Products.VMessage
