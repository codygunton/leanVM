module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
public meta import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy

/-! # `vertical::fold`'s task: the `add_message` block's walk 32, from `c31` to `c32` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w32 := run code jumpTargets [c32.i] c31.i c31.S

public section

theorem edge32 : edgeOkF 1060 (σAt w32.S0 c32 1060) c31 c32 16 w32.S0 dirtyB = true := by heavy_decide

theorem facts32 : factsOk Rz (σAt w32.S0 c32 1060) F31 F32 (fun _ _ _ => []) = true := by heavy_decide

theorem keep32 : accKeep (σAt w32.S0 c32 1060) F31 F32 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 32**, a step of the block keeping the accumulators. -/
theorem bs32 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c31 c32 F31 F32 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w32 rfl edge32 facts32 keep32

end

end ProverAsm.Bus.X64.VFold.Add
