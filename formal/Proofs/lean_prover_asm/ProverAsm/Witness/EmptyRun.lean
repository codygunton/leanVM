module

public import ProverAsm.Contract.Prove.BuildRows
public import ProverAsm.Witness.LayoutEmpty
public import ProverAsm.Witness.EntryLoaded
import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# The build's arguments for a run with no step

The program is `wInput`'s: one instruction (`wProg`), so `logSize = 0`. The run has no step and two cells of memory, both `0` and never written.
`argsE bc inputs`: the build's arguments, the bytecode's counts in the buffer that the state chooses, the layout `L0`.

- `rows_of_empty`: arguments with no page, no row, no lanes are this run's, wherever their buffers are.
- `rows_empty`, `counters_empty`, `layout_empty`: **the arguments are this run's** (`RunRows`, `RunCounters`) and have its layout.
- `admitted_empty`: the layout is not too large. `taken_empty`: the arguments own no block.
-/

namespace ProverAsm.Witness.EmptyRun

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove
open ProverAsm.Model.Trace (insAt)
open ProverAsm.Model.Witness.Tables (entriesOf)
open ProverAsm.Model.Witness.Columns (RunAgrees)
open ProverAsm.Witness.LayoutBuild (argsB trace0)
open ProverAsm.Witness.LayoutHeap (L0 l0_eq l0_mu)
open ProverAsm.Witness.EntryLoaded (wProg)

@[expose] public section

/-- The memory of the run: two cells, `0`. -/
def img0 : MemoryImage 1 := fun _ ↦ 0

/-- **The arguments**: no page of memory, no row, no lanes, one count of the bytecode. -/
def argsE (inputs : BitVec 64 → Prop) : BuildArgs := { argsB with mem := ⟨#[], 2⟩, layout := L0, inputs := inputs }

end

public section

variable {inputs : BitVec 64 → Prop}

theorem rowCounts_empty : rowCounts wProg img0 #[] = Vector.replicate 6 0 := by
  have e : (rowsOf (powIndex 1) img0 wProg.logSize #[]).tabs = Array.replicate 6 #[] := by simp [rowsOf]
  apply Vector.ext
  intro i hi
  rw [rowCounts, Vector.getElem_ofFn, e, Vector.getElem_replicate]
  interval_cases i <;> rfl

theorem args_layout : (argsE inputs).layout = L0 := rfl

theorem layout_empty : (argsE inputs).layout = ProverAsm.Model.Layout.layoutOf wProg.logSize 1 (rowCounts wProg img0 #[]) := by
  rw [rowCounts_empty, args_layout, show wProg.logSize = 0 from rfl, l0_eq]

theorem admitted_empty : (argsE inputs).layout.shape.mu ≤ Parameters.Whir.maxLogStack := by
  rw [args_layout, l0_mu]
  decide

theorem counters_empty : RunCounters wProg.logSize (argsE inputs) where
  size := rfl
  below i hi := by
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact (by decide : 0 < 1)

theorem taken_empty : (argsE inputs).taken = [] := by simp [BuildArgs.taken, argsE, argsB]

/-- **Arguments with no page, no row, no lanes and one count of the bytecode are those of the run**, wherever their buffers are and whatever their layout is, if their program is `wProg`. -/
theorem rows_of_empty {a : BuildArgs} (hm : a.mem = ⟨#[], 2⟩) (ht : a.trace = trace0) (hb : a.bytecodeCount = #[0]) (hc : a.counts = 1) (hk : a.blocks = #[])
    (hp : a.prog.size = 1) (hi : ∀ n < 1, (a.prog.getD n default).toIns = insAt wProg n) : RunRows wProg img0 #[] a where
  logSize := by decide
  memGe := by decide
  memLe := by decide
  stepsLe := Nat.zero_le _
  size := hp
  code := hi
  trace := ⟨.new, ht, by
    have h : ∀ i < 6, (Array.replicate 6 (#[] : Array ProverAsm.Model.Witness.Tables.Entry)).getD i #[] = #[] := by decide
    simp only [ProverAsm.Model.Trace.RowSet.Records, entriesOf, Array.foldl_empty, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)]
    exact ⟨.nil, .nil, .nil, .nil, .nil, .nil⟩⟩
  agrees := by
    have hs : 0 < a.run.span := by
      show 0 < max (max a.memUsed a.prog.size) a.counts
      omega
    have hr : a.trace.keccak.size = 0 := by rw [ht]; rfl
    have cell : ∀ i, a.mem.cell i = ProverAsm.Model.Witness.Columns.Cell.unwritten := fun i ↦ by rw [hm]; rfl
    exact {
      memLen := by show a.mem.len = _; rw [hm]; rfl
      memWord := fun i ↦ by show (a.mem.cell i).word = _; rw [cell]; rfl
      memCount := fun i hi ↦ by
        show (a.mem.cell i).count < _ ∧ g ^ (a.mem.cell i).count = _
        rw [cell]
        refine ⟨hs, ?_⟩
        show g ^ 0 = (Array.replicate (2 ^ 1) 1).getD i 0
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi), Array.getElem_replicate, pow_zero]
        rfl
      bcCount := fun i hi ↦ by
        have hi : i < 1 := by simpa [rowsOf, wProg] using hi
        obtain rfl : i = 0 := by omega
        show a.bytecodeCount.getD 0 0 < _ ∧ g ^ a.bytecodeCount.getD 0 0 = _
        rw [hb]
        exact ⟨hs, by show g ^ 0 = (1 : K); exact pow_zero _⟩
      keccakRows := hr
      blocksSize := by show a.blocks.size = a.trace.keccak.size; rw [hk, hr]; rfl
      blocks := fun x hx ↦ absurd (hr ▸ hx : x < 0) (Nat.not_lt_zero _) }

/-- **The arguments are those of the run.** -/
theorem rows_empty : RunRows wProg img0 #[] (argsE inputs) :=
  rows_of_empty rfl rfl rfl rfl rfl rfl fun n hn ↦ by
    obtain rfl : n = 0 := by omega
    rfl

end

#guard_axioms rows_of_empty
#guard_axioms rows_empty
#guard_axioms layout_empty

end ProverAsm.Witness.EmptyRun
