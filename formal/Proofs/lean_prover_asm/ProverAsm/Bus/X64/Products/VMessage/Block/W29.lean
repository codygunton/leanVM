module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 29, from `c28` to `c29` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w29 := run code jt [c29.i] c28.i c28.S

public section

theorem edge29 : edgeOk2 (σAt w29.S0 c29 1000) c28 c29 9 w29.S0 dirtyB = true := by heavy_decide

theorem facts29 : factsOk Rz (σAt w29.S0 c29 1000) F28 F29 (fun _ _ _ => []) = true := by heavy_decide

theorem keep29 : accKeep (σAt w29.S0 c29 1000) F28 F29 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 29**, a step of the block keeping the accumulators. -/
theorem bs29 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c28 c29 F28 F29 S S :=
  bstepK (A := c28) (B := c29) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w29 rfl edge29 facts29
    keep29

end

end ProverAsm.Bus.X64.Products.VMessage
