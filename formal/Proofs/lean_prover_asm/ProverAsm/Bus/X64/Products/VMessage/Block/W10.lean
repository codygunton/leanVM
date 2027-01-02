module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 10, from `c9` to `c10` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w10 := run code jt [c10.i] c9.i c9.S

public section

theorem edge10 : edgeOk2 (σAt w10.S0 c10 592) c9 c10 9 w10.S0 dirtyB = true := by heavy_decide

theorem facts10 : factsOk Rz (σAt w10.S0 c10 592) F9 F10 (fun _ _ _ => []) = true := by heavy_decide

theorem keep10 : accKeep (σAt w10.S0 c10 592) F9 F10 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 10**, a step of the block keeping the accumulators. -/
theorem bs10 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c9 c10 F9 F10 S S :=
  bstepK (A := c9) (B := c10) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w10 rfl edge10 facts10
    keep10

end

end ProverAsm.Bus.X64.Products.VMessage
