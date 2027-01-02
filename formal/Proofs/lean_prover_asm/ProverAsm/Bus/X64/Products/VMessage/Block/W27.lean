module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 27, from `c26` to `c27` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w27 := run code jt [c27.i] c26.i c26.S

public section

theorem edge27 : edgeOk2 (σAt w27.S0 c27 964) c26 c27 9 w27.S0 dirtyB = true := by heavy_decide

theorem facts27 : factsOk Rz (σAt w27.S0 c27 964) F26 F27 (fun _ _ _ => []) = true := by heavy_decide

theorem keep27 : accKeep (σAt w27.S0 c27 964) F26 F27 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 27**, a step of the block keeping the accumulators. -/
theorem bs27 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c26 c27 F26 F27 S S :=
  bstepK (A := c26) (B := c27) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w27 rfl edge27 facts27
    keep27

end

end ProverAsm.Bus.X64.Products.VMessage
