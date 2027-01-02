module

public import ProverAsm.Bus.X64.VFold.Add.DefsB
public meta import ProverAsm.Bus.X64.VFold.Add.DefsB
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast

/-! # `vertical::fold`'s task: the `add_message` block's walk 18, from `c17` to `c18` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w18 := run code jumpTargets [c18.i] c17.i c17.S

public section

theorem edge18 : edgeOkF 808 (σAt w18.S0 c18 808) c17 c18 16 w18.S0 dirtyB = true := by heavy_decide

theorem facts18 : factsOk Rz (σAt w18.S0 c18 808) F17 F18 (fun _ _ _ => []) = true := by heavy_decide

theorem keep18 : accKeep (σAt w18.S0 c18 808) F17 F18 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 18**, a step of the block keeping the accumulators. -/
theorem bs18 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c17 c18 F17 F18 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w18 rfl edge18 facts18 keep18

end

end ProverAsm.Bus.X64.VFold.Add
