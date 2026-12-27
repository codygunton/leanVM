module

public import ProverAsm.Whir.X64.FoldRows.Spec
public import ProverAsm.Contract.Whir.X64
public import ProverAsm.Heavy

/-!
# `fold_rows`' contract as the opening states it

`foldRows_contract`: `ProverAsm.Contract.Whir.FoldRowsSpec`, the field `foldRows` of `Contract.Whir.Theorems`, from
`foldRowsSpec`. The opening's precondition gives the one that the proof of `fold_rows` takes (`pre_of_contract`):
its table `.LCPI693_0` is in `foldRowsTables`, aligned to `tableAlign`'s `16`. The postconditions are the same text.
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat}

/-- **The opening's precondition of `fold_rows` gives the proof's.** -/
theorem pre_of_contract {σ : RtState} {rows : List E} {w : Nat} {r : E} {m : MachineData}
    (h : ProverAsm.Contract.Whir.FoldRowsPre rt S σ rows w r m) : FoldRowsPre rt S σ rows w r m := by
  obtain ⟨h1, h2, h3, ht, hown, hap, h5, h6, h7, h8, h9, hw, h10, h11⟩ := h
  have ht0 := ht _ List.mem_cons_self
  have hal : Statement.tableAlign ".LCPI693_0" = 16 := by decide
  have h16 : (Kraken.label! ".LCPI693_0").toBitVec.toNat % Statement.tableAlign ".LCPI693_0" = 0 := ht0.1.2
  rw [hal] at h16
  exact ⟨h1, h2, h3, ⟨ht0, h16, hap, fun i hi => hown _ (List.mem_map_of_mem List.mem_cons_self) i hi⟩,
    h5, h6, h7, h8, h9, hw, h10, h11⟩

/-- **`whir_lanes::fold_rows` meets the opening's contract** (`Contract.Whir.FoldRowsSpec`), with `malloc`'s
contract for `Sr` bytes of stack and `Sr + 176` bytes for `fold_rows`. -/
theorem foldRows_contract (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 176 ≤ S) :
    ProverAsm.Contract.Whir.FoldRowsSpec rt S :=
  fun σ rows w r m h => foldRowsSpec hp hmal hSr σ rows w r m (pre_of_contract h)

end

end ProverAsm.Whir.X64.FoldRows

#guard_axioms ProverAsm.Whir.X64.FoldRows.foldRows_contract
