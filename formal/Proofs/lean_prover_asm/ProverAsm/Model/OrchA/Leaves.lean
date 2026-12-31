module

public import ProverAsm.Model.OrchA.Bus
public import ProverAsm.Model.OrchA.BusFollows.Sizes
public import ProverAsm.Model.Bus.Leaves.Witness
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks

/-!
# `build_leaves`' meaning

`leavesA`: `build_leaves`' three trees, each read to the push side's depth `D`: `2^D` leaves, a
leaf the tree does not hold being `1`. `leavesSpec_of_witness`: on a witness's layout and columns
they are the specification's leaf vectors (`LeavesSpec`). `build_leaves` holds `busFast`'s leaves
up to the tree's length and ones past it (`buildLeaves_busFast_witness`), and each of the
specification's vectors has exactly `2^D` leaves (`BusFollows.size_specLeaves`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The meaning -/

/-- A tree's leaves read to `2^D`: those `build_leaves` holds, `1` past them. -/
def treeLeaves (out : Bus.Leaves.TreeLeaves) (D : Nat) : Array E :=
  Array.ofFn (n := 2 ^ D) fun p ↦ ((out.values[p.1]?).join).getD 1

/-- **`build_leaves`' meaning** (`Leaves`): its trees on `sides` of the blocks, the fingerprint,
the columns and the stacked bytecode's columns, each read to the push side's depth. -/
def leavesA : Leaves := fun P Q R cols bc w β ↦
  let sides := Bus.Leaves.busSides (P.map Bus.Leaves.ofBalanceBlock)
    (Q.map Bus.Leaves.ofBalanceBlock) (R.map Bus.Leaves.ofBalanceBlock) w.toArray β
  let D := (sides.headD default).2.1.mu
  let tree := fun s ↦ treeLeaves (Bus.Leaves.buildLeaves sides cols (Bus.Leaves.publicCols bc) s) D
  (tree 0, tree 1, tree 2)

/-- A tree whose held leaves are `L`'s, with `L` one past them and of `2^D` leaves, reads as
`L`. -/
theorem treeLeaves_eq {out : Bus.Leaves.TreeLeaves} {L : Array E} {D : Nat}
    (hval : ∀ p < out.values.size, out.values[p]? = some (some (L.getD p 1)))
    (hpad : ∀ p, out.values.size ≤ p → L.getD p 1 = 1) (hsize : L.size = 2 ^ D) :
    treeLeaves out D = L := by
  apply Array.ext (by simp [treeLeaves, hsize])
  intro i h1 h2
  simp only [treeLeaves, Array.getElem_ofFn]
  have hL : L[i] = L.getD i 1 := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]
  rw [hL]
  by_cases hi : i < out.values.size
  · rw [hval i hi]; rfl
  · rw [Array.getElem?_eq_none (by omega), hpad i (by omega)]; rfl

/-! ## On a witness -/

/-- **`build_leaves`' meaning on a witness is the specification's** (`LeavesSpec`): each tree
holds `busFast`'s leaves and ones past them, read to the push side's depth, the depth of the
specification's vectors. -/
theorem leavesSpec_of_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : LeavesSpec leavesA W.layout W.cols := by
  obtain ⟨-, -, -, hB, -⟩ := Layout.buildLayout_some (buildLayout_of_witness hW)
  unfold LeavesSpec leavesA
  funext w β
  dsimp only
  rw [Bus.Leaves.balance_sides_witness hW w β]
  -- the push side's depth is the specification's
  have hD : ((Bus.Leaves.balanceSides W.layout (Bus.Leaves.tableBlocks W.layout.push)
      (Bus.Leaves.tableBlocks W.layout.pull) (Bus.Leaves.tableBlocks W.layout.count) w β).headD
        default).2.1.mu =
      (busLayout [0, W.layout.logMemory, W.layout.logBytecode] W.layout.push).depth := by
    show (stackOffsets _).2 = (stackOffsets _).2
    congr 2
    simp [Bus.Leaves.pushFramework, Bus.Leaves.stateBlock, Bus.Leaves.memBlock,
      Bus.Leaves.bytecodeBlock, Bus.Leaves.tableBlocks, Bus.Leaves.ofLayoutBlock,
      ProverAsm.Model.Layout.blockOf]
  rw [hD]
  obtain ⟨h0, h1, h2⟩ := BusFollows.size_specLeaves W.layout ⟨_, _, hB⟩ W.cols w β
  -- each tree reads as its vector
  have side : ∀ s (hs : s < 3), ((Bus.Leaves.busLeaves W.layout W.cols w β).getD s #[]).size =
      2 ^ (busLayout [0, W.layout.logMemory, W.layout.logBytecode] W.layout.push).depth →
      treeLeaves (Bus.Leaves.buildLeaves (Bus.Leaves.balanceSides W.layout
        (Bus.Leaves.tableBlocks W.layout.push) (Bus.Leaves.tableBlocks W.layout.pull)
        (Bus.Leaves.tableBlocks W.layout.count) w β) W.cols
          (Bus.Leaves.publicCols W.layout.bytecode.toArray) s)
        (busLayout [0, W.layout.logMemory, W.layout.logBytecode] W.layout.push).depth =
      (Bus.Leaves.busLeaves W.layout W.cols w β).getD s #[] := by
    intro s hs hsize
    obtain ⟨hval, hpad, -⟩ := Bus.Leaves.buildLeaves_busFast_witness hW w β hs
    exact treeLeaves_eq hval hpad hsize
  rw [Bus.Leaves.busLeaves_specLeaves] at side
  exact Prod.ext (side 0 (by decide) h0) (Prod.ext (side 1 (by decide) h1) (side 2 (by decide) h2))

end

end ProverAsm.Model.OrchA
