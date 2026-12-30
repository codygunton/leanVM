module

public import ProverAsm.Model.Witness.Columns.Equiv
import ProverAsm.Heavy

/-!
# When the witness build has a result

`build_isSome`: at the verifier's layout of the rows' sizes, for a run and a tables' fill that agree with the rows, the
build has a result at every chunk size (from `build_eq`). Without these premises it can have none:

- `build_none_mu`: the stack has fewer than `2^6` words, so it has no lanes;
- `build_none_blocks`: the number of `KECCAK` steps' states is not the number of `KECCAK` rows.

The contract `BuildPre` (`Contract/Layout/Build.lean`) excludes neither. Its arguments are any run and any layout that
memory holds.
-/

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover Bufs

public section

/-- **The build has a result** at the verifier's layout of an execution's sizes. -/
theorem build_isSome {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K} {L : Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L) (hmem : acc.mem.size = 2 ^ κ)
    (hbc : acc.bc.size = 2 ^ L.logBytecode) {r : Run} (hr : RunAgrees img acc r) {fill : Nat → Nat → Array K}
    (hfill : FillsTables acc L.tableLogHeights fill) {chunk : Nat} (hchunk : 0 < chunk) :
    (build chunk fill r (StackLayout.ofLayout L)).isSome := by
  obtain ⟨w, hw, -⟩ := build_eq img acc bytecode L hL hmem hbc r hr fill hfill chunk hchunk
  rw [hw]
  rfl

/-- **No result** for a stack of fewer than `2^6` words (`StackShape::committed_len`'s assertion). -/
theorem build_none_mu {chunk : Nat} {fill : Nat → Nat → Array K} {r : Run} {l : StackLayout} (h : l.mu < logBatch) :
    build chunk fill r l = none := by
  simp only [build, committedLen, Nat.not_le.mpr h, ↓reduceIte, bind, Option.bind_none]

/-- **No result** where the steps' states are not one a row (`Blocks::place`'s assertion). -/
theorem build_none_blocks {chunk : Nat} {fill : Nat → Nat → Array K} {r : Run} {l : StackLayout}
    (h : r.blocks.size ≠ r.keccakRows) : build chunk fill r l = none := by
  simp only [build, place, h, false_and, ↓reduceIte, bind]
  cases committedLen l.mu l.nLanes with
  | none => rfl
  | some q =>
    simp only [Option.bind_some]
    cases splitStack _ l.placements with
    | none => rfl
    | some p =>
      simp only [Option.bind_some, Option.bind_none]
      split <;> rfl

end

#guard_axioms build_isSome
#guard_axioms build_none_mu
#guard_axioms build_none_blocks

end ProverAsm.Model.Witness.Columns
