module

public import ProverAsm.Model.OrchA.Layout
public import ProverAsm.Model.End.Prove

/-!
# `prove_execution`'s `mu` is the stack log-size of the run's sizes

`mu_stackLog`: the stack log-size of `layout_of`'s layout of the run (`layoutOfRun`) is
`placementsOf`'s at the execution's sizes and the tables' log-heights of its row counts, with no
witness: `layout_of`'s placements are `stackedPlacementsRs`, which is `placementsOf` on every size
(`stackedPlacementsRs_eq`). This is B's `MuIsStackLog C program exec prog t steps`
(`End/Bytes.lean`, `cody/prover-fv/b-orch-bytes` 8cc74a06b3) at `rows := countsOf steps`, whose
`stackLogOf` unfolds to the right-hand side.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Model.Orch ProverAsm.Model.End

@[expose] public section

variable {T : Types}

/-- **`prove_execution`'s `mu` is `placementsOf`'s stack log-size** of the run's sizes: the
orchestration's `layout_of` being lane A's model, and the bytecode's and the memory's log-sizes
and the six row counts the executor's. -/
theorem mu_stackLog (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) {program : T.Program} {exec : Orch.Execution T}
    {prog : LeanIsaProgram} {t : LeanVM.Semantics.Execution prog} {rows : List Nat}
    (hlb : C.logBytecode program = prog.logSize) (hlm : C.logMemLen exec.mem = t.logMemorySize)
    (hrows : C.rowCounts exec.trace = rows) (hlen : rows.length = 6) :
    (layoutOfRun C program exec).shape.mu =
      (placementsOf (columnKappas t.logMemorySize prog.logSize
        (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors))).2.1 := by
  have hheights : (Vector.ofFn fun i : Fin 6 ↦
      (Layout.tableLogHeightsRs (rowsVec rows).toList).getD i 0).toList =
      List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors := by
    rw [toList_rowsVec hlen, Layout.tableLogHeightsRs_eq]
    have hl : (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows
        tableLogFloors).length = 6 := by simp [hlen, tableLogFloors]
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  unfold layoutOfRun
  rw [hlayout, hlb, hlm, hrows]
  dsimp only [layoutOfA, layoutOfRs, Layout.layoutOf]
  rw [hheights, Layout.stackedPlacementsRs_eq]

end

end ProverAsm.Model.OrchA
