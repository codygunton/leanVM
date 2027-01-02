module

public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
public meta import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy

/-! # `vertical::fold`'s task: the `add_message` block's walk 2, from `c1` to `c2` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w2 := run code jumpTargets [c2.i] c1.i c1.S

public section

theorem edge2 : edgeOkF 448 (σAt w2.S0 c2 448) c1 c2 16 w2.S0 dirtyB = true := by heavy_decide

theorem facts2 : factsOk Rz (σAt w2.S0 c2 448) F1 F2 (fun _ _ _ => []) = true := by heavy_decide

theorem keep2 : accKeep (σAt w2.S0 c2 448) F1 F2 = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 2**, a step of the block keeping the accumulators. -/
theorem bs2 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c1 c2 F1 F2 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w2 rfl edge2 facts2 keep2

end

end ProverAsm.Bus.X64.VFold.Add
