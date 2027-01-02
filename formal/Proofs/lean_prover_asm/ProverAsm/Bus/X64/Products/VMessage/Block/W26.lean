module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 26, from `c25` to `c26` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w26 := run code jt [c26.i] c25.i c25.S

public section

theorem edge26 : edgeOk2 (σAt w26.S0 c26 952) c25 c26 9 w26.S0 dirtyB = true := by heavy_decide

theorem facts26 : factsOk Rz (σAt w26.S0 c26 952) F25 F26 (fun _ _ _ => []) = true := by heavy_decide

theorem keep26 : accKeep (σAt w26.S0 c26 952) F25 F26 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 26**, a step of the block keeping the accumulators. -/
theorem bs26 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c25 c26 F25 F26 S S :=
  bstepK (A := c25) (B := c26) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w26 rfl edge26 facts26
    keep26

end

end ProverAsm.Bus.X64.Products.VMessage
