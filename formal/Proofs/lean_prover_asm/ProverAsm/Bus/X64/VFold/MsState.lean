module

public import ProverAsm.Bus.X64.VFold.Out
public import ProverAsm.Bus.X64.VFold.Msg
public import ProverAsm.Bus.X64.VFold.Add.DefsA
public meta import ProverAsm.Bus.X64.VFold.Add.DefsA
public import ProverAsm.Bus.X64.VFold.Add.Step
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Bus.X64.VFold.Add.DefsB
public meta import ProverAsm.Bus.X64.VFold.Add.DefsB
public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC

/-!
# `vertical::fold`'s task: the `add_message` block's exit to `ms`: what its walks start from

The definitions and facts of `Ms` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith arith_ok formulaB)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- At `ms`: `Ph`, the group not covered by the tree's runs, ghost 50 its output's address. -/
structure Pms [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  ht : (task inputs i).1 < 3
  nc : Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (16 * (g 31).toNat + 16) = false
  out : g 50 = off (dst ⟨(task inputs i).1, ht⟩) (1536 * (g 31).toNat)

end

public section

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

end

end

end ProverAsm.Bus.X64.VFold
