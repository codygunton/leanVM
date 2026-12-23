module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Cuts
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler, the cells: the model one cell at a time

`cellsE fp offs` (`Keccak/Model.lean`) is `mapM` of `cellE` over `0..17` (`cellsE_eq`); cell `c`
is `fp + offset + step` when both sums are below `MAX_CELLS` (`cellE_ok`), else `OutOfMemory`
(`cellE_err1`, `cellE_err2`). `mapM_range_ok` and `mapM_range_error` take the cells in turn.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open ProverAsm.Model.Execute (cellAt maxCells Fault)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt cellAt_of_ge)

@[expose] public section

/-- Cell `c`: `at(at(fp, offset)?, step)?` of `cell_parts`' operand `cellOp c` and step. -/
def cellE (offs : List Nat) (fp c : Nat) : Except Fault Nat :=
  (cellAt fp (offs.getD (cellOp c) 0)).bind fun b ↦ cellAt b (cellStep c)

end

public section

theorem cellsE_eq (fp : Nat) (offs : List Nat) :
    cellsE fp offs = (List.range 17).mapM (cellE offs fp) := by
  unfold cellsE
  congr 1

theorem cellE_ok {offs : List Nat} {fp c : Nat} (h1 : fp + offs.getD (cellOp c) 0 < maxCells)
    (h2 : fp + offs.getD (cellOp c) 0 + cellStep c < maxCells) :
    cellE offs fp c = .ok (fp + offs.getD (cellOp c) 0 + cellStep c) := by
  rw [cellE, cellAt_of_lt h1]
  exact cellAt_of_lt h2

theorem cellE_err1 {offs : List Nat} {fp c : Nat} (h : maxCells ≤ fp + offs.getD (cellOp c) 0) :
    cellE offs fp c = .error .outOfMemory := by
  rw [cellE, cellAt_of_ge h]
  rfl

theorem cellE_err2 {offs : List Nat} {fp c : Nat} (h1 : fp + offs.getD (cellOp c) 0 < maxCells)
    (h : maxCells ≤ fp + offs.getD (cellOp c) 0 + cellStep c) :
    cellE offs fp c = .error .outOfMemory := by
  rw [cellE, cellAt_of_lt h1]
  exact cellAt_of_ge h

/-- **`mapM` over `0..n` succeeds** when each element does. -/
theorem mapM_range_ok {ε α : Type} (f : Nat → Except ε α) (g : Nat → α) :
    ∀ n, (∀ c < n, f c = .ok (g c)) → (List.range n).mapM f = .ok ((List.range n).map g)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append, mapM_range_ok f g n fun c hc ↦ h c (by omega),
      List.mapM_cons, List.mapM_nil, h n (by omega)]
    simp [List.map_append]

/-- **`mapM` over `0..n` fails at the first failing element** `c0`. -/
theorem mapM_range_error {ε α : Type} (f : Nat → Except ε α) (g : Nat → α) (c0 : Nat) (e : ε)
    (hok : ∀ c < c0, f c = .ok (g c)) (he : f c0 = .error e) :
    ∀ n, c0 < n → (List.range n).mapM f = .error e
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append]
    by_cases hn : c0 < n
    · rw [mapM_range_error f g c0 e hok he n hn]; rfl
    · have : c0 = n := by omega
      subst this
      rw [mapM_range_ok f g c0 hok, List.mapM_cons, he]
      rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
