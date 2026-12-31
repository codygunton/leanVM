module

public import ProverAsm.Inventory.Statement
import ProverAsm.Heavy

/-!
# The two entry points are among the pinned functions

`pinned_entries` is `PinnedEntries`, the first part of `InventoryChecked`, with main's own proof (`inventory_checked` in `ProverAsm/Inventory/Checked.lean`). It does not need the modules that `scripts/inventory-gen.py` writes, so the certificate does not depend on them:
the other parts of `inventory_checked` (the parsed lists, the symbolic executor) are about those generated lists and are not used here.
-/

namespace ProverAsm.P02CertSrc

open NativeRustcX64 ProverAsm.Statement.X64 ProverAsm.Inventory

/-- The function at place `b` of the directory at place `a`. -/
private theorem mem_proverFunctions {f : String × Program} {dir : List (String × Program)} (a b : Nat)
    (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some f) : f ∈ proverFunctions :=
  List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩

/-- **The two entry points are among the pinned functions**, each with the code of its own module. -/
public theorem pinned_entries : PinnedEntries :=
  ⟨mem_proverFunctions (dir := proveFns) 9 10 rfl rfl, mem_proverFunctions (dir := proveFns) 9 5 rfl rfl⟩

#guard_axioms pinned_entries

end ProverAsm.P02CertSrc
