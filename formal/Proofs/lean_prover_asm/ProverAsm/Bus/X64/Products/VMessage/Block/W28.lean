module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 28, from `c27` to `c28` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w28 := run code jt [c28.i] c27.i c27.S

public section

theorem edge28 : edgeOk2 (σAt w28.S0 c28 988) c27 c28 9 w28.S0 dirtyB = true := by heavy_decide

theorem facts28 : factsOk Rz (σAt w28.S0 c28 988) F27 F28 (fun _ _ _ => []) = true := by heavy_decide

theorem keep28 : accKeep (σAt w28.S0 c28 988) F27 F28 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 28**, a step of the block keeping the accumulators. -/
theorem bs28 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c27 c28 F27 F28 S S :=
  bstepK (A := c27) (B := c28) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w28 rfl edge28 facts28
    keep28

end

end ProverAsm.Bus.X64.Products.VMessage
