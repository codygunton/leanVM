module

public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 9, from `c8` to `c9` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w9 := run code jumpTargets [c9.i] c8.i c8.S

public section

theorem edge9 : edgeOkF 568 (σAt w9.S0 c9 568) c8 c9 16 w9.S0 dirtyB = true := by decide +kernel

theorem facts9 : factsOk Rz (σAt w9.S0 c9 568) F8 F9 (fun _ _ _ => []) = true := by decide +kernel

theorem keep9 : accKeep (σAt w9.S0 c9 568) F8 F9 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 9**, a step of the block keeping the accumulators. -/
theorem bs9 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c8 c9 F8 F9 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w9 rfl edge9 facts9 keep9

end

end ProverAsm.Bus.X64.VFold.Add
