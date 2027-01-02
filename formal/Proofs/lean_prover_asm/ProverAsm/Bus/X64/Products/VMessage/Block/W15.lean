module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 15, from `c14` to `c15` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w15 := run code jt [c15.i] c14.i c14.S

public section

theorem edge15 : edgeOk2 (σAt w15.S0 c15 676) c14 c15 9 w15.S0 dirtyB = true := by heavy_decide

theorem facts15 : factsOk Rz (σAt w15.S0 c15 676) F14 F15 (fun _ _ _ => []) = true := by heavy_decide

theorem keep15 : accKeep (σAt w15.S0 c15 676) F14 F15 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 15**, a step of the block keeping the accumulators. -/
theorem bs15 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c14 c15 F14 F15 S S :=
  bstepK (A := c14) (B := c15) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w15 rfl edge15 facts15
    keep15

end

end ProverAsm.Bus.X64.Products.VMessage
