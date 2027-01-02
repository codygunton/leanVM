module

public import ProverAsm.Witness.LayoutHeap
public import ProverAsm.Model.Layout.LayoutOf
import Mathlib.Data.List.Sort
import ProverAsm.Heavy
public meta import ProverAsm.Witness.LayoutHeap

/-!
# The layout of a run with no row, in a heap

`layoutOf` uses a merge sort and a recursion through `List.map`, which the kernel does not evaluate. `layoutK` is the same function with forms
that it evaluates (`layoutK_eq`, for all sizes). `L0` is the layout of a run with no row, one instruction and two cells of memory: its numbers are words (`l0_small`)
and its heap blocks take at most 100000 bytes (`l0_room`).
-/

namespace ProverAsm.Witness.LayoutHeap

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Model.Layout

@[expose] public section

/-! ## The layout, in a form for the kernel -/

mutual

/-- `offsetCoord`. -/
def offC (base : Nat) : Coord → Coord
  | .col i => .col (base + i)
  | .scaled i k => .scaled (base + i) k
  | .prod i j k => .prod (base + i) (base + j) k
  | .sum cs => .sum (offCs base cs)
  | .const c => .const c
  | .index => .index
  | .pub s => .pub s

/-- `offsetCoord` on each. -/
def offCs (base : Nat) : List Coord → List Coord
  | [] => []
  | c :: cs => offC base c :: offCs base cs

end

mutual

theorem offC_eq (base : Nat) : ∀ c, offsetCoord base c = offC base c
  | .col i | .scaled i k | .prod i j k | .const c | .index | .pub s => by simp only [offsetCoord, offC]
  | .sum cs => by simp only [offsetCoord, offC, offCs_eq base cs]

theorem offCs_eq (base : Nat) : ∀ cs : List Coord, cs.map (fun c ↦ offsetCoord base c) = offCs base cs
  | [] => rfl
  | c :: cs => by rw [List.map_cons, offC_eq base c, offCs_eq base cs, offCs]

end

/-- The order of the blocks. -/
def before (sizes : List Nat) (i j : Nat) : Prop := sizes.getD j 0 < sizes.getD i 0 ∨ sizes.getD i 0 = sizes.getD j 0 ∧ i ≤ j

instance (sizes : List Nat) : DecidableRel (before sizes) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- `x` into a sorted list. -/
def ins (sizes : List Nat) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if before sizes x y then x :: y :: l else y :: ins sizes x l

/-- The sorted list. -/
def isort (sizes : List Nat) : List Nat → List Nat
  | [] => []
  | x :: l => ins sizes x (isort sizes l)

theorem ins_eq (sizes : List Nat) (x : Nat) : ∀ l, l.orderedInsert (before sizes) x = ins sizes x l
  | [] => List.orderedInsert_nil _ _
  | y :: l => by rw [List.orderedInsert_cons, ins_eq sizes x l, ins]

theorem isort_eq (sizes : List Nat) : ∀ l, l.insertionSort (before sizes) = isort sizes l
  | [] => List.insertionSort_nil _
  | x :: l => by rw [List.insertionSort_cons, isort_eq sizes l, ins_eq, isort]

/-- `stackOffsetsRs`. -/
def stackOffsetsK (sizes : List Nat) : List Nat × Nat :=
  let order := isort sizes (List.range sizes.length)
  let (offsets, total) := order.foldl (fun (acc : List Nat × Nat) index ↦
    (acc.1.set index acc.2, acc.2 + 2 ^ sizes.getD index 0)) (List.replicate sizes.length 0, 0)
  (offsets, log2Ceil total)

theorem stackOffsetsK_eq (sizes : List Nat) : stackOffsetsRs sizes = stackOffsetsK sizes := by
  have : Std.Total (before sizes) := ⟨fun i j ↦ by unfold before; omega⟩
  have : IsTrans Nat (before sizes) := ⟨fun i j k ↦ by unfold before; omega⟩
  have : Std.Antisymm (before sizes) := ⟨fun i j ↦ by unfold before; omega⟩
  have e := List.mergeSort_eq_insertionSort (before sizes) (List.range sizes.length)
  unfold stackOffsetsRs stackOffsetsK
  rw [← isort_eq, ← e]
  rfl

/-- `stackedPlacementsRs`. -/
def stackedPlacementsK (logMemory logBytecode : Nat) (heights : List Nat) : List (Option Placement) × Nat × Nat :=
  let kappas := columnKappasRs logMemory logBytecode heights
  let blocks := stackedBlocksRs kappas.length
  let blockKappas := blocks.map fun c ↦ kappas.getD c 0
  let (blockOffsets, totalLog) := stackOffsetsK blockKappas
  let stackLog := max Whir.minLogStack totalLog
  let placed := (blockKappas.map fun k ↦ 2 ^ k).sum
  (kappas.zipIdx.map fun (vars, column) ↦
    ((blocks.zip blockOffsets).lookup column).map fun index ↦ ({ variableCount := vars, index } : Placement), stackLog, committedLanesRs placed stackLog)

theorem stackedPlacementsK_eq (logMemory logBytecode : Nat) (heights : List Nat) :
    stackedPlacementsRs logMemory logBytecode heights = stackedPlacementsK logMemory logBytecode heights := by
  simp only [stackedPlacementsRs, stackRs, stackOffsetsK_eq, stackedPlacementsK]

/-- `layoutOf`. -/
def layoutK (logBytecode logMem : Nat) (rows : Vector Nat 6) : LayoutRs :=
  let heights := tableLogHeightsRs rows.toList
  let taus : Vector Nat 6 := Vector.ofFn fun t ↦ heights.getD t 0
  let step := fun (acc : List Block × List Block × List Block)
      (x : (List Nat × List (List Coord) × List (List Coord)) × Nat) ↦
    let base := globalColumnBases.getD x.2 0
    let block := fun coords : List Coord ↦
      ({ kappa := taus.toList.getD x.2 0, rows := rows.toList.getD x.2 0, coords := offCs base coords } : Block)
    (acc.1 ++ x.1.2.1.map block, acc.2.1 ++ x.1.2.2.map block, acc.2.2 ++ x.1.1.map fun c ↦ block [.col c])
  let (push, pull, count) := (countColumnsRs.zip flushesRs).zipIdx.foldl step
    (frameworkPush logBytecode logMem, frameworkPull logBytecode logMem, [])
  let (placements, mu, nLanes) := stackedPlacementsK logMem logBytecode taus.toList
  ⟨push, pull, count, placements, ⟨mu, nLanes⟩, taus, rows⟩

theorem layoutK_eq (logBytecode logMem : Nat) (rows : Vector Nat 6) : layoutOf logBytecode logMem rows = layoutK logBytecode logMem rows := by
  have h : ∀ base (cs : List Coord), cs.map (offsetCoord base) = offCs base cs := offCs_eq
  simp only [layoutOf, layoutK, h, stackedPlacementsK_eq]

/-! ## The layout of a run with no row -/

/-- **The layout of a run with no row**: one instruction, two cells of memory. Irreducible, so that no unifier evaluates it. -/
@[irreducible] def L0 : LayoutRs := layoutK 0 1 (Vector.replicate 6 0)

theorem l0_eq : layoutOf 0 1 (Vector.replicate 6 0) = L0 := by
  unfold L0
  exact layoutK_eq _ _ _

theorem l0_small : LayoutSmall L0 = true := by heavy_decide

theorem l0_room : layoutR L0 ≤ 100000 := by heavy_decide

theorem l0_mu : L0.shape.mu = 16 := by heavy_decide

end

end ProverAsm.Witness.LayoutHeap
