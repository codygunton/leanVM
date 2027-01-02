module

public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 11, from `c10` to `c11` -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaA)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w11 := run code jumpTargets [c11.i] c10.i c10.S

public section

theorem edge11 : edgeOkF 604 (σAt w11.S0 c11 604) c10 c11 16 w11.S0 dirtyB = true := by decide +kernel

theorem facts11 : factsOk Rz (σAt w11.S0 c11 604) F10 F11 (fun _ _ _ => []) = true := by decide +kernel

theorem keep11 : accKeep (σAt w11.S0 c11 604) F10 F11 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 11**, a step of the block keeping the accumulators. -/
theorem bs11 (hp : Placed code k) (hQ : QKeepG (blkCtx (k := k)) Q)
    (hload : LoadsOkG (blkCtx (k := k)) Q (arith 15 G e)) :
    BStepV C k m0 Out W Q G e c10 c11 F10 F11 S S :=
  bsK hp hQ hload rfl rfl rfl rfl rfl rfl (by decide) w11 rfl edge11 facts11 keep11

end

end ProverAsm.Bus.X64.VFold.Add
