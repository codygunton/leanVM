module

public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast

/-! # `vertical::fold`'s task: the `add_message` block's walk 6, from `c5` to `c6` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w6 := run code jumpTargets [c6.i] c5.i c5.S

public section

theorem edge6 : edgeOkF 520 (σAt w6.S0 c6 520) c5 c6 16 w6.S0 dirtyB = true := by heavy_decide

theorem facts6 : factsOk Rz (σAt w6.S0 c6 520) F5 F6 (fun _ _ _ => []) = true := by heavy_decide

theorem keep6 : accKeep (σAt w6.S0 c6 520) F5 F6 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 6**, a step of the block keeping the accumulators. -/
theorem bs6 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c5 c6 F5 F6 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w6 rfl edge6 facts6 keep6

end

end ProverAsm.Bus.X64.VFold.Add
