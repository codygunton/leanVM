module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks

/-!
# `prove_balance`'s coordinates as `push_terms` reads them

`prove_balance`'s contract states a block's coordinates in the Balance model (`Balance.CoordAt`), `push_terms`'
in the leaf builder's (`Callees.TCoordAt`). The two layouts are the same: `coordAt_iff`, through `ofBalance`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance (CoordAt CoordsAt)
open ProverAsm.Contract.Bus.Callees (TCoordAt TCoordsAt)
open ProverAsm.Model.Bus.Leaves (ofBalance ofBalanceList ofBalanceList_eq BCoord)

@[expose] public section

theorem ofBalanceList_length (cs : List BCoord) : (ofBalanceList cs).length = cs.length := by
  rw [ofBalanceList_eq, List.length_map]

mutual

/-- **A coordinate at `a`** in the Balance model is its `ofBalance` in the leaf builder's. -/
theorem coordAt_iff (d : DataMem) : ∀ (a : BitVec 64) (c : BCoord), CoordAt d a c ↔ TCoordAt d a (ofBalance c)
  | _, .const _ => by simp only [CoordAt, ofBalance, TCoordAt]
  | _, .col _ => by simp only [CoordAt, ofBalance, TCoordAt]
  | _, .scaled _ _ => by simp only [CoordAt, ofBalance, TCoordAt]
  | _, .prod _ _ _ => by simp only [CoordAt, ofBalance, TCoordAt]
  | _, .index => by simp only [CoordAt, ofBalance, TCoordAt]
  | _, .publicCol _ => by simp only [CoordAt, ofBalance, TCoordAt]
  | _, .sum cs => by
    simp only [CoordAt, ofBalance, TCoordAt, ofBalanceList_length]
    exact and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ =>
      coordsAt_iff d p cs

/-- **Coordinates from `p`** in the Balance model are their `ofBalance`s in the leaf builder's. -/
theorem coordsAt_iff (d : DataMem) : ∀ (p : BitVec 64) (cs : List BCoord),
    CoordsAt d p cs ↔ TCoordsAt d p (ofBalanceList cs)
  | _, [] => by simp only [CoordsAt, ofBalanceList, TCoordsAt]
  | p, c :: cs => by
    simp only [CoordsAt, ofBalanceList, TCoordsAt]
    exact and_congr (coordAt_iff d p c) (coordsAt_iff d (off p 32) cs)

end

end

end ProverAsm.Bus.X64.Balance.Steps
