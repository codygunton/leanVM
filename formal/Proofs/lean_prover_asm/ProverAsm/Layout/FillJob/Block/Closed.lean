module

public import ProverAsm.Layout.FillJob.Block.Arith.Spec
public import ProverAsm.Layout.FillJob.Block.Deref.Spec
public import ProverAsm.Layout.FillJob.Block.Set.Spec
public import ProverAsm.Layout.X64.GPowInit.Closed
import ProverAsm.Heavy

/-!
# `Arith`'s, `DEREF`'s and `SET`'s block closures' contracts from the placed code and the runtime's contracts

`arithBlockSpec`, `derefBlockSpec` and `setBlockSpec` take `clmul`'s contract and `TABLES`' initializer's as
hypotheses. `fillBlocks_closed` takes both from their placed code (`clmul_spec`, `gpow_init_closed`) and the end
statements' `RuntimeContracts`. What stays a hypothesis is `DfKept`, as in `gpow_init_closed`.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Layout.X64.GPowInit (gpowInitStack gpow_init_closed)

public section

/-- **`Arith`'s, `DEREF`'s and `SET`'s block closures' contracts**, with `clmul` (`kM`) and `TABLES`' initializer's
functions placed, under the runtime's contracts at the budget `S0`: `S` holds the initializer's stack and a return
address. -/
theorem fillBlocks_closed [Host] {kI kC kF kM kR kG : Nat}
    (hpI : Placed ProverX64V3Clmul.Isa.FieldKClosure0.code kI)
    (hpC : Placed ProverX64V3Clmul.Isa.FieldKClosure05.code kC)
    (hpF : Placed ProverX64V3Clmul.Isa.FieldKFromIter.code kF)
    (hpM : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kM)
    (hpR : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code kR)
    (hpG : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kG) (hdk : DfKept)
    {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off)
    (hS : gpowInitStack S0 + 8 ≤ S) :
    FillJobArith.ArithBlockSpec rt S ∧ FillJobDeref.DerefBlockSpec rt S ∧ FillJobSet.SetBlockSpec rt S := by
  have hgi := gpow_init_closed hpI hpC hpF hpM hpR hpG hdk hC
  have hcl := ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hpM (Nat.le_refl 48)
  have hSc : 48 + 8 ≤ S := by
    unfold gpowInitStack at hS
    omega
  exact ⟨Arith.arithBlockSpec hgi hcl hS hSc, Deref.derefBlockSpec hgi hcl hS hSc,
    Set.setBlockSpec hgi hcl hS hSc⟩

end

#guard_axioms fillBlocks_closed

end ProverAsm.Layout.FillJob.Block
