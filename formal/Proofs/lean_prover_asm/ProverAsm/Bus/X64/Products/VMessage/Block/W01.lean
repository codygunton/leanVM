module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 1, from `k0` to `c1` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w1 := run code jt [c1.i] k0.i k0.S

public section

theorem edge1 : edgeOk2 (σAt w1.S0 c1 400) k0 c1 9 w1.S0 dirtyB = true := by heavy_decide

theorem facts1 : factsOk Rz (σAt w1.S0 c1 400) F0 F1 (fun _ _ _ => []) = true := by heavy_decide

theorem keep1 : accKeep (σAt w1.S0 c1 400) F0 F1 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 1**, a step of the block keeping the accumulators. -/
theorem bs1 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e k0 c1 F0 F1 S S :=
  bstepK (A := k0) (B := c1) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w1 rfl edge1 facts1
    keep1

end

end ProverAsm.Bus.X64.Products.VMessage
