module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 14, from `c13` to `c14` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w14 := run code jt [c14.i] c13.i c13.S

public section

theorem edge14 : edgeOk2 (σAt w14.S0 c14 664) c13 c14 9 w14.S0 dirtyB = true := by heavy_decide

theorem facts14 : factsOk Rz (σAt w14.S0 c14 664) F13 F14 (fun _ _ _ => []) = true := by heavy_decide

theorem keep14 : accKeep (σAt w14.S0 c14 664) F13 F14 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 14**, a step of the block keeping the accumulators. -/
theorem bs14 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c13 c14 F13 F14 S S :=
  bstepK (A := c13) (B := c14) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w14 rfl edge14 facts14
    keep14

end

end ProverAsm.Bus.X64.Products.VMessage
