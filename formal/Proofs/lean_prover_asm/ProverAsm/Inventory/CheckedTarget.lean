import ProverAsm.Inventory.Checked
import ProverAsm.Heavy

/-!
# P.01: the statement of `inventory_checked`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
The module needs the generated modules of `Parsed/`, as `ProverAsm.Inventory.Checked` does.
-/

namespace Deployment.P01.Target

section

open ProverAsm ProverAsm.Inventory
open NativeRustcX64 ProverAsm.Statement.X64

/-- **P.01: the inventory of the pinned prover.** The text was not fixed in advance: it repeats the landed statement.

The row says: "The two readers agree on the ordered function and table lists. The proof covers the entry points and instruction soundness. The readers
share inventory inputs. Completeness and linked placement are separate."

The statement covers this. That `Parsed.parsed` and `Parsed.tables` are what the second reader finds in the assembly is a check of the generator, not
a part of the statement. The contract P.01 asks more, which is not here: that the pinned compiler gives the same assembly again. -/
def inventory_checked : Prop :=
    InventoryChecked Parsed.parsed Parsed.tables

theorem inventory_checked_eq : Deployment.P01.Target.inventory_checked = type_of% @ProverAsm.Inventory.inventory_checked := rfl

theorem inventory_checked_holds : Deployment.P01.Target.inventory_checked := @ProverAsm.Inventory.inventory_checked

end

#guard_axioms inventory_checked_eq
#guard_axioms inventory_checked_holds

end Deployment.P01.Target
