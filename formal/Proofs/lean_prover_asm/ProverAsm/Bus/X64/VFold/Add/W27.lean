module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 27, from `c26` to `c27` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w27 := run code jumpTargets [c27.i] c26.i c26.S

public section

theorem edge27 : edgeOkF 964 (σAt w27.S0 c27 964) c26 c27 16 w27.S0 dirtyB = true := by decide +kernel

theorem facts27 : factsOk Rz (σAt w27.S0 c27 964) F26 F27 (fun _ _ _ => []) = true := by decide +kernel

theorem keep27 : accKeep (σAt w27.S0 c27 964) F26 F27 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 27**, a step of the block keeping the accumulators. -/
theorem bs27 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c26 c27 F26 F27 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w27 rfl edge27 facts27 keep27

end

end ProverAsm.Bus.X64.VFold.Add
