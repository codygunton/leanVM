module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
public meta import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy

/-! # `vertical::fold`'s task: the `add_message` block's walk 26, from `c25` to `c26` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w26 := run code jumpTargets [c26.i] c25.i c25.S

public section

theorem edge26 : edgeOkF 952 (σAt w26.S0 c26 952) c25 c26 16 w26.S0 dirtyB = true := by heavy_decide

theorem facts26 : factsOk Rz (σAt w26.S0 c26 952) F25 F26 (fun _ _ _ => []) = true := by heavy_decide

theorem keep26 : accKeep (σAt w26.S0 c26 952) F25 F26 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 26**, a step of the block keeping the accumulators. -/
theorem bs26 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c25 c26 F25 F26 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w26 rfl edge26 facts26 keep26

end

end ProverAsm.Bus.X64.VFold.Add
