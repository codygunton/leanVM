module

public import ProverAsm.Bus.X64.Products.FromCall
import ProverAsm.Bus.X64.Products.Round.LastCall
import ProverAsm.Bus.X64.Products.Round.ScalCall
import ProverAsm.Heavy

/-!
# The folds of the rounds from the vertical one

`folds_of_vertical`: the fold below 1024 rows and that of the last round hold for each call, so the fold with the vertical kernels is all that `FoldsHold` still asks for.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame

/-- **The fold with the vertical kernels holds for each call** (`FoldParts.vertical`). -/
@[expose] public def VerticalHolds [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed productsCode k → ∀ S σ T pool wp sc g m0, busStack S0 ≤ S + 2464 → rt.budget = S0 → sc.off = offS → 0 < g.D → ProductsCall rt S σ T pool wp tb cell sc g m0 →
    ∀ j r, 1024 ≤ 2 ^ (g.D - leftAt g.D j - r) → Part k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r) (At k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r))

/-- **The folds of all rounds** from that with the vertical kernels. -/
public theorem folds_of_vertical [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat} (h : VerticalHolds rt S0 Sw tb cell offS) : FoldsHold rt S0 Sw tb cell offS :=
  fun hB k hp S σ T pool wp sc g m0 hS hb ho h0 hC j r ↦ ⟨h hB k hp S σ T pool wp sc g m0 hS hb ho h0 hC j r, Round.scalar_call hB hp hS ho hC j r, Round.last_call hB hp hS ho hC j r⟩

end ProverAsm.Bus.X64.Products

#guard_axioms ProverAsm.Bus.X64.Products.folds_of_vertical
