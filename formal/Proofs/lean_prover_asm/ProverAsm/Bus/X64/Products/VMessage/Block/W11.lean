module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsA
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-! # `vertical::message`'s task: the `add_message` block's walk 11, from `c10` to `c11` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w11 := run code jt [c11.i] c10.i c10.S

public section

theorem edge11 : edgeOk2 (σAt w11.S0 c11 604) c10 c11 9 w11.S0 dirtyB = true := by heavy_decide

theorem facts11 : factsOk Rz (σAt w11.S0 c11 604) F10 F11 (fun _ _ _ => []) = true := by heavy_decide

theorem keep11 : accKeep (σAt w11.S0 c11 604) F10 F11 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 11**, a step of the block keeping the accumulators. -/
theorem bs11 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c10 c11 F10 F11 S S :=
  bstepK (A := c10) (B := c11) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w11 rfl edge11 facts11
    keep11

end

end ProverAsm.Bus.X64.Products.VMessage
