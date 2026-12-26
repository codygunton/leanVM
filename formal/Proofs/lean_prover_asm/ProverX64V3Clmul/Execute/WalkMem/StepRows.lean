module

public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverAsm.Model.Trace.CountRows
import ProverAsm.Heavy

/-!
# A run's rows by table, from its rows in order

`stepRows j es es'`, what the `RowSet` holds of the steps `es'` on table `j`, is the part on table `j` of
the steps' rows in order (`countRows`), each with its fields (`cntFields`). So a list of rows that is the
steps' (`segsCountRows_reach` with `reachRows_count`, for a dispatch) gives `stepRows`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (Emit CountRow countRows cntAdd cntBump esCnt esBc esCnt_append readCountsN
  rowCounts countsOf)

@[expose] public section

/-- A row's fields, its counts by position, zero past its reads (`rowFields` with `rowCounts`). -/
def cntFields (r : CountRow) : List (Nat × Nat × Nat) :=
  rowFields r.emit ((List.range (countsOf r.emit.ins)).map fun j ↦ r.reads.getD j 0) r.br

end

public section

/-- **The steps' rows on table `j`** are the rows in order on it. -/
theorem stepRows_eq (j : Nat) : ∀ es es' : List Emit,
    stepRows j es es' = ((countRows es' (esCnt es) (esBc es)).filter fun r ↦ tableOf r.emit.ins = j).map
      cntFields
  | _, [] => rfl
  | es, e :: es' => by
    have h1 : cntAdd (esCnt es) e.cells = esCnt (es ++ [e]) := by
      funext c
      rw [esCnt_append]
      rfl
    have h2 : cntBump (esBc es) e.pc.toNat = esBc (es ++ [e]) := by
      funext i
      unfold cntBump esBc
      rw [List.countP_append, List.countP_singleton]
      by_cases hi : i = e.pc.toNat
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    unfold stepRows countRows
    rw [stepRows_eq j (es ++ [e]) es', h1, h2, List.filter_cons]
    by_cases ht : tableOf e.ins = j
    · simp only [ht, decide_true, ↓reduceIte, List.map_cons, List.singleton_append]
      rfl
    · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]

/-- **The same for rows that are the steps'**, from the counts of the steps `es` before. -/
theorem stepRows_of_rows {es : List Emit} {rows : List CountRow}
    (h : rows = countRows (rows.map (·.emit)) (esCnt es) (esBc es)) (j : Nat) :
    stepRows j es (rows.map (·.emit)) =
      (rows.filter fun r ↦ tableOf r.emit.ins = j).map cntFields := by
  rw [stepRows_eq, ← h]

end

#guard_axioms stepRows_eq
#guard_axioms stepRows_of_rows

end ProverX64V3Clmul.Execute.WalkMem
