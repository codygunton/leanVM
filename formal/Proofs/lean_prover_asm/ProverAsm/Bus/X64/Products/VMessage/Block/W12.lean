module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 12, from `c11` to `c12` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w12 := run code jt [c12.i] c11.i c11.S

public section

theorem edge12 : edgeOk2 (σAt w12.S0 c12 628) c11 c12 9 w12.S0 dirtyB = true := by heavy_decide

theorem facts12 : factsOk Rz (σAt w12.S0 c12 628) F11 F12 (fun _ _ _ => []) = true := by heavy_decide

theorem keep12 : accKeep (σAt w12.S0 c12 628) F11 F12 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 12**, a step of the block keeping the accumulators. -/
theorem bs12 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c11 c12 F11 F12 S S :=
  bstepK (A := c11) (B := c12) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w12 rfl edge12 facts12
    keep12

end

end ProverAsm.Bus.X64.Products.VMessage
