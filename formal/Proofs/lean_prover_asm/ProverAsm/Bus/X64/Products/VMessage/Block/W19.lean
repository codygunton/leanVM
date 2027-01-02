module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 19, from `c18` to `c19` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w19 := run code jt [c19.i] c18.i c18.S

public section

theorem edge19 : edgeOk2 (σAt w19.S0 c19 820) c18 c19 9 w19.S0 dirtyB = true := by heavy_decide

theorem facts19 : factsOk Rz (σAt w19.S0 c19 820) F18 F19 (fun _ _ _ => []) = true := by heavy_decide

theorem keep19 : accKeep (σAt w19.S0 c19 820) F18 F19 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 19**, a step of the block keeping the accumulators. -/
theorem bs19 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c18 c19 F18 F19 S S :=
  bstepK (A := c18) (B := c19) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w19 rfl edge19 facts19
    keep19

end

end ProverAsm.Bus.X64.Products.VMessage
