module

public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
public meta import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy

/-! # `vertical::fold`'s task: the `add_message` block's walk 10, from `c9` to `c10` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w10 := run code jumpTargets [c10.i] c9.i c9.S

public section

theorem edge10 : edgeOkF 592 (σAt w10.S0 c10 592) c9 c10 16 w10.S0 dirtyB = true := by heavy_decide

theorem facts10 : factsOk Rz (σAt w10.S0 c10 592) F9 F10 (fun _ _ _ => []) = true := by heavy_decide

theorem keep10 : accKeep (σAt w10.S0 c10 592) F9 F10 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 10**, a step of the block keeping the accumulators. -/
theorem bs10 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c9 c10 F9 F10 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w10 rfl edge10 facts10 keep10

end

end ProverAsm.Bus.X64.VFold.Add
