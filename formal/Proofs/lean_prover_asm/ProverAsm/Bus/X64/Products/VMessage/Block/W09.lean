module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 9, from `c8` to `c9` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w9 := run code jt [c9.i] c8.i c8.S

public section

theorem edge9 : edgeOk2 (σAt w9.S0 c9 568) c8 c9 9 w9.S0 dirtyB = true := by heavy_decide

theorem facts9 : factsOk Rz (σAt w9.S0 c9 568) F8 F9 (fun _ _ _ => []) = true := by heavy_decide

theorem keep9 : accKeep (σAt w9.S0 c9 568) F8 F9 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 9**, a step of the block keeping the accumulators. -/
theorem bs9 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c8 c9 F8 F9 S S :=
  bstepK (A := c8) (B := c9) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w9 rfl edge9 facts9
    keep9

end

end ProverAsm.Bus.X64.Products.VMessage
