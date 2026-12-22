module

public import ProverAsm.Model.OrchA.Aligned
public import ProverAsm.Model.OrchA.Bus
public import ProverAsm.Model.Bus.Leaves.Witness
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks
import ProverAsm.Heavy
import Common.Log2Ceil
public meta import Spec.Verifier.Layout

/-!
# `build_leaves`' meaning

`leavesA`: `build_leaves`' three trees, each read to the push side's depth `D`: `2^D` leaves, a
leaf the tree does not hold being `1`. `leavesSpec_of_witness`: on a witness's layout and columns
they are the specification's leaf vectors (`LeavesSpec`). `build_leaves` holds `busFast`'s leaves
up to the tree's length and ones past it (`buildLeaves_busFast_witness`), and each of the
specification's vectors has exactly `2^D` leaves (`specLeaves_size`): the pull side has the push
side's words and the count side at most as many (`busBlocks_words`).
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

/-! ## The specification's leaf vectors fill the cube -/

/-- The words of blocks of the given log-sizes. -/
def words (sizes : List Nat) : Nat := (sizes.map (2 ^ ·)).sum

theorem size_foldl_append {α : Type} (tab : α → Array E) : ∀ (l : List α) (acc : Array E),
    (l.foldl (fun acc b ↦ acc ++ tab b) acc).size = acc.size + (l.map fun b ↦ (tab b).size).sum
  | [], acc => by simp
  | b :: l, acc => by
    rw [List.foldl_cons, size_foldl_append tab l, Array.size_append, List.map_cons, List.sum_cons]
    omega

/-- **A side's leaves fill the cube** when its blocks' tables have their sizes and fit. -/
theorem size_stackA {sizes : List Nat} {tab : Nat → Array E} {D : Nat}
    (htab : ∀ b < sizes.length, (tab b).size = 2 ^ sizes.getD b 0) (hD : words sizes ≤ 2 ^ D) :
    (stackA sizes tab D).size = 2 ^ D := by
  have hperm : (blockOrder sizes).Perm (List.range sizes.length) := List.mergeSort_perm _ _
  have hbody : ((blockOrder sizes).foldl (fun acc b ↦ acc ++ tab b) #[]).size = words sizes := by
    rw [size_foldl_append, Array.size_empty, Nat.zero_add,
      List.map_congr_left fun b hb ↦ htab b (List.mem_range.1 (hperm.mem_iff.1 hb)),
      (hperm.map _).sum_eq, words]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  unfold stackA
  dsimp only
  rw [Array.size_append, Array.size_replicate, hbody]
  omega

/-- A side's words: the framework's, then the table blocks'. -/
theorem words_sideLogs (fw : List Nat) (bs : List BusBlock) :
    words (sideLogs fw bs) = words fw + (bs.map fun b ↦ 2 ^ b.logRows).sum := by
  simp only [words, sideLogs, List.map_append, List.sum_append, List.map_map]
  rfl

/-- A side's stack holds its words. -/
theorem words_le_depth (fw : List Nat) (bs : List BusBlock) :
    words (sideLogs fw bs) ≤ 2 ^ (busLayout fw bs).depth := by
  show words (sideLogs fw bs) ≤ 2 ^ (stackOffsets (fw ++ bs.map (·.logRows))).2
  rw [stackOffsets_snd, log2Ceil_eq_clog]
  exact Nat.le_pow_clog (by decide) _

/-- A table block's log-size on its side. -/
theorem getD_sideLogs_table (fw : List Nat) (bs : List BusBlock) {b : Nat} (hb : b < bs.length) :
    (sideLogs fw bs).getD (fw.length + b) 0 = (bs.getD b default).logRows := by
  rw [sideLogs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hb]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]

theorem size_tableTabA (cols : Array (Array K)) (β : E) (w : List E) (b : BusBlock) :
    (tableTabA cols β w b).size = 2 ^ b.logRows := by
  simp [tableTabA]

theorem size_pushTabA (cols : Array (Array K)) (L : Layout) (pows : Array E) (β : E)
    (w : List E) : ∀ b < (sideLogs [0, L.logMemory, L.logBytecode] L.push).length,
      (pushTabA cols L pows β w b).size =
        2 ^ (sideLogs [0, L.logMemory, L.logBytecode] L.push).getD b 0
  | 0, _ => rfl
  | 1, _ => by simp [pushTabA, memTabA, sideLogs]
  | 2, _ => by simp [pushTabA, bcTabA, sideLogs]
  | b + 3, hb => by
    have hb' : b < L.push.length := by simp [sideLogs] at hb; omega
    show (tableTabA cols β w (L.push.getD b default)).size = _
    rw [show b + 3 = [0, L.logMemory, L.logBytecode].length + b by simp; omega]
    rw [getD_sideLogs_table _ _ hb']
    exact size_tableTabA ..

theorem size_pullTabA (cols : Array (Array K)) (L : Layout) (pows : Array E) (β : E)
    (w : List E) : ∀ b < (sideLogs [0, L.logMemory, L.logBytecode] L.pull).length,
      (pullTabA cols L pows β w b).size =
        2 ^ (sideLogs [0, L.logMemory, L.logBytecode] L.pull).getD b 0
  | 0, _ => rfl
  | 1, _ => by simp [pullTabA, memTabA, sideLogs]
  | 2, _ => by simp [pullTabA, bcTabA, sideLogs]
  | b + 3, hb => by
    have hb' : b < L.pull.length := by simp [sideLogs] at hb; omega
    show (tableTabA cols β w (L.pull.getD b default)).size = _
    rw [show b + 3 = [0, L.logMemory, L.logBytecode].length + b by simp; omega]
    rw [getD_sideLogs_table _ _ hb']
    exact size_tableTabA ..

theorem size_countTabA (cols : Array (Array K)) (L : Layout) :
    ∀ b < (sideLogs [] L.count).length,
      (countTabA cols L b).size = 2 ^ (sideLogs [] L.count).getD b 0 := by
  intro b hb
  have hb' : b < L.count.length := by simpa [sideLogs] using hb
  have h := getD_sideLogs_table [] L.count hb'
  rw [List.length_nil, Nat.zero_add] at h
  rw [h]
  exact size_tableTabA ..

/-- The words of a list of blocks, block list by block list. -/
theorem words_flatMap {α : Type} (l : List α) (g : α → List BusBlock) :
    ((l.flatMap g).map fun b ↦ 2 ^ b.logRows).sum =
      (l.map fun x ↦ ((g x).map fun b ↦ 2 ^ b.logRows).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- Each table pulls as often as it pushes, and has at most as many count columns. -/
theorem tables_sides : ∀ t ∈ tables, t.flushes.pull.length = t.flushes.push.length ∧
    t.countColumns.length ≤ t.flushes.push.length := by
  have h : tables.all (fun t ↦ t.flushes.pull.length == t.flushes.push.length &&
      decide (t.countColumns.length ≤ t.flushes.push.length)) = true := by heavy_decide
  intro t ht
  simpa using List.all_eq_true.1 h t ht

/-- **The sides' words**: the pull side's table blocks have the push side's words, the count
side's at most as many. -/
theorem busBlocks_words (hs rows : List Nat) :
    ((busBlocks hs rows).2.1.map fun b ↦ 2 ^ b.logRows).sum =
        ((busBlocks hs rows).1.map fun b ↦ 2 ^ b.logRows).sum ∧
      ((busBlocks hs rows).2.2.map fun b ↦ 2 ^ b.logRows).sum ≤
        ((busBlocks hs rows).1.map fun b ↦ 2 ^ b.logRows).sum := by
  unfold busBlocks
  dsimp only
  rw [words_flatMap, words_flatMap, words_flatMap]
  have hmem : ∀ x ∈ List.zip tables (List.zip hs rows), x.1 ∈ tables :=
    fun x hx ↦ (List.of_mem_zip hx).1
  refine ⟨congrArg List.sum (List.map_congr_left fun x hx ↦ ?_), List.sum_le_sum fun x hx ↦ ?_⟩
  · obtain ⟨t, h, n⟩ := x
    simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
      (tables_sides t (hmem _ hx)).1]
  · obtain ⟨t, h, n⟩ := x
    simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (tables_sides t (hmem _ hx)).2

/-- **The specification's leaf vectors fill the cube** of the push side's depth. -/
theorem specLeaves_size {L : Layout} {hs rows : List Nat}
    (hB : busBlocks hs rows = (L.push, L.pull, L.count)) (cols : Array (Array K)) (w : List E)
    (β : E) :
    (Bus.Balance.specLeaves L cols w β).1.size =
        2 ^ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth ∧
      (Bus.Balance.specLeaves L cols w β).2.1.size =
        2 ^ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth ∧
      (Bus.Balance.specLeaves L cols w β).2.2.size =
        2 ^ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth := by
  obtain ⟨hpull, hcount⟩ := busBlocks_words hs rows
  rw [hB] at hpull hcount
  dsimp only at hpull hcount
  have hD := words_le_depth [0, L.logMemory, L.logBytecode] L.push
  unfold Bus.Balance.specLeaves
  dsimp only
  refine ⟨size_stackA (size_pushTabA _ _ _ _ _) hD, size_stackA (size_pullTabA _ _ _ _ _) ?_,
    size_stackA (size_countTabA _ _) ?_⟩
  · rw [words_sideLogs] at hD ⊢
    rw [hpull]; exact hD
  · rw [words_sideLogs] at hD ⊢
    simp only [words, List.map_nil, List.sum_nil, Nat.zero_add]
    omega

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
  obtain ⟨h0, h1, h2⟩ := specLeaves_size hB W.cols w β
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
