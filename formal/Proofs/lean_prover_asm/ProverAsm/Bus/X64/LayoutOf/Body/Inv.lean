module

public import ProverAsm.Bus.X64.LayoutOf.Body.Cuts
public import ProverAsm.Contract.Bus.Callees

/-!
# `layout_of`'s body: what the model has built at each segment cut

The model's values (`ProverAsm.Model.Layout.layoutOf`) that the segments of `Body.Cuts` hand on, named once so
that the segments' invariants state the same terms:

- `heightsOf`, `tausOf`: `table_log_heights` and `taus`, from `cB` on (segment A computes them);
- `tablesStep`, `blocksOf`: the tables' loop over `(count_columns, flushes)` (segment C), from the framework's
  blocks to `push`, `pull` and `count`, complete at `cD`; `blocksOf_eq` ties them to `layoutOf`'s;
- `placedOf`: `stacked_placements`' result (segments D to F), whose placements, `mu` and lane count the result
  holds at the end (`layoutOf`'s, by its definition).

`AtCut` is what every segment cut states of the frame: the arguments' slots, `taus` and the `Layout`'s address,
as the entry gave them.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 ProverAsm.Model.Layout LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Contract.Bus.Callees (Words6At)

@[expose] public section

/-- `table_log_heights` of the row counts. -/
def heightsOf (rows : Vector Nat 6) : List Nat := tableLogHeightsRs rows.toList

/-- `taus`: table `t`'s height. -/
def tausOf (rows : Vector Nat 6) : Vector Nat 6 := Vector.ofFn fun t ↦ (heightsOf rows).getD t 0

/-- One step of the tables' loop: table `x.2`'s `count_columns` and flushes `x.1`, its blocks appended. -/
def tablesStep (rows : Vector Nat 6) (acc : List Block × List Block × List Block)
    (x : (List Nat × List (List Coord) × List (List Coord)) × Nat) : List Block × List Block × List Block :=
  let base := globalColumnBases.getD x.2 0
  let block := fun coords : List Coord ↦
    ({ kappa := (tausOf rows).toList.getD x.2 0, rows := rows.toList.getD x.2 0,
       coords := coords.map (offsetCoord base) } : Block)
  (acc.1 ++ x.1.2.1.map block, acc.2.1 ++ x.1.2.2.map block, acc.2.2 ++ x.1.1.map fun c ↦ block [.col c])

/-- `push`, `pull` and `count` after the first `n` tables (segment C's loop, `n ≤ 6`). -/
def blocksAfter (logBytecode logMem : Nat) (rows : Vector Nat 6) (n : Nat) :
    List Block × List Block × List Block :=
  (((countColumnsRs.zip flushesRs).zipIdx).take n).foldl (tablesStep rows)
    (frameworkPush logBytecode logMem, frameworkPull logBytecode logMem, [])

/-- `push`, `pull` and `count` after the tables' loop (at `cD`). -/
def blocksOf (logBytecode logMem : Nat) (rows : Vector Nat 6) : List Block × List Block × List Block :=
  blocksAfter logBytecode logMem rows 6

/-- `stacked_placements(log_mem, log_bytecode, taus)`. -/
def placedOf (logBytecode logMem : Nat) (rows : Vector Nat 6) : List (Option Placement) × Nat × Nat :=
  stackedPlacementsRs logMem logBytecode (tausOf rows).toList

theorem length_zip_tables : ((countColumnsRs.zip flushesRs).zipIdx).length = 6 := by decide +kernel

/-- **The tables' loop gives `layoutOf`'s blocks.** -/
theorem blocksOf_eq (logBytecode logMem : Nat) (rows : Vector Nat 6) :
    blocksOf logBytecode logMem rows = ((layoutOf logBytecode logMem rows).push,
      (layoutOf logBytecode logMem rows).pull, (layoutOf logBytecode logMem rows).count) := by
  have ht : ((countColumnsRs.zip flushesRs).zipIdx).take 6 = (countColumnsRs.zip flushesRs).zipIdx :=
    List.take_of_length_le (by rw [length_zip_tables])
  simp only [blocksOf, blocksAfter, ht, layoutOf]
  rfl

/-- **What every segment cut states of the frame** at `d`, the body's RSP `sp`: `log_bytecode` at `8(%rsp)`,
`log_mem` at `528(%rsp)`, the `Layout`'s address `out` at `760(%rsp)`, the row counts' address `rc` at
`320(%rsp)` (holding `rows`), `taus` at `768(%rsp)`. -/
def AtCut (d : DataMem) (sp out rc : BitVec 64) (logBytecode logMem : Nat) (rows : Vector Nat 6) : Prop :=
  UsizeAt d (off sp 8) logBytecode ∧ UsizeAt d (off sp 528) logMem ∧ UsizeAt d (off sp 760) out.toNat ∧
    UsizeAt d (off sp 320) rc.toNat ∧ Words6At d rc rows ∧ Words6At d (off sp 768) (tausOf rows)

end

end ProverAsm.Bus.X64.LayoutOf.Body
