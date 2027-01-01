module

public import ProverAsm.Witness.BusEntry
public import ProverAsm.Contract.Bus.Rows.Products
public import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Heavy

/-!
# The entries of the bus's rows hold of a state

`ProductsCall` and `TableCall` hold of the entry states of `BusEntry.lean`, one thread, three trees of depth 4 and six small tables. So the premises on the state of C8.04, C8.05, C8.09 and C8.10 do not contradict each
other.

**`BalanceCall` has no such example.** Its premise `HonestBus` asks for the layout and the columns of the witness of an execution, and `BusEntry.lean`'s layout `Lb` has five empty columns. All its other parts hold of that
state (`balance_call_of`). The columns of the smallest execution do not fit a state that the kernel can check. The states of two recorded runs at this call have the layout and the columns of their witnesses
(`RealRun/Rows/C8State.lean`), which is a comparison by a program and no theorem.
-/

namespace ProverAsm.Witness.BusRows

open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.Balance ProverAsm.Witness.BusEntry

public section

theorem few_one : FewThreads 1 := by unfold FewThreads; decide

/-- **The entry of `prove_products_with` holds** of three trees of sixteen ones. -/
theorem products_call : ProductsCall rt 0 σE 1 0x4000 0x5000 (scr.tbs 0) 0x6000 scr aP sP :=
  ⟨products_pre, rfl, rfl, few_one, by decide⟩

/-- **The entry of `table_sumcheck::prove` holds** of six small tables. -/
theorem table_call : TableCall rt 0 σE 1 0x4000 0x5000 (scr.tbs 0) 0x6000 scr aT sT :=
  ⟨table_pre, rfl, few_one, by decide⟩

end

#guard_axioms products_call
#guard_axioms table_call

end ProverAsm.Witness.BusRows
