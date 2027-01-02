module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 32, from `c31` to `c32` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w32 := run code jt [c32.i] c31.i c31.S

public section

theorem edge32 : edgeOk2 (σAt w32.S0 c32 1060) c31 c32 9 w32.S0 dirtyB = true := by heavy_decide

theorem facts32 : factsOk Rz (σAt w32.S0 c32 1060) F31 F32 (fun _ _ _ => []) = true := by heavy_decide

theorem keep32 : accKeep (σAt w32.S0 c32 1060) F31 F32 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 32**, a step of the block keeping the accumulators. -/
theorem bs32 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c31 c32 F31 F32 S S :=
  bstepK (A := c31) (B := c32) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w32 rfl edge32 facts32
    keep32

end

end ProverAsm.Bus.X64.Products.VMessage
