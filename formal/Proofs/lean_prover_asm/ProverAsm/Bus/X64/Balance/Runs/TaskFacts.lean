module

public import ProverAsm.Bus.X64.Balance.CutState
public import ProverAsm.Bus.X64.Balance.Bounded
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Model
import ProverAsm.Model.Bus.Leaves.Witness
import ProverAsm.Model.Bus.Leaves.Tasks
import ProverAsm.Heavy

/-!
# The shapes, the groups and the tasks of an honest call of `leaf::prove_balance`

- `shapesM_kappa`: each shape's log-height is from `4` to `30`. `shapesM_pos`: there is a shape, that of the memory's block.
- `groups_fine`: no group is empty, so the closure of the tasks' iterator does not panic (`¬ Bad`).
- `tasksM_small`, `tasksM_pos`: there are tasks, fewer than `2 ^ 40`.
- `rest_start`: the iterator that is at its start has all of them left.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance
open ProverAsm.Contract.Bus.BalanceCallees (TasksIt)
open ProverAsm.Bus.X64.Balance.Decompose (push pull count)
open ProverAsm.Bus.X64.BalanceCallees.TasksNext (Bad runs stepsOf tasks_cons)
open ProverAsm.Model.Bus.Stages (BusState)
open ProverAsm.Model.Bus.Leaves (LeafBlock dedupAdj tasks taskRows sortedOf)
open LeanVM.Parameters LeanVM.Protocol.Verifier

public section

/-! ## Lists -/

theorem mem_dedupAdj {x : Nat × Nat} : ∀ {l : List (Nat × Nat)}, x ∈ dedupAdj l ↔ x ∈ l
  | a :: b :: l => by
    unfold dedupAdj
    split
    · rename_i h
      rw [mem_dedupAdj, h]
      simp
    · rw [List.mem_cons, mem_dedupAdj, List.mem_cons (a := x) (b := a)]
  | [] => by simp [dedupAdj]
  | [_] => by simp [dedupAdj]

theorem dedupAdj_length : ∀ l : List (Nat × Nat), (dedupAdj l).length ≤ l.length
  | a :: b :: l => by
    have := dedupAdj_length (b :: l)
    unfold dedupAdj
    split
    · rw [List.length_cons]; omega
    · rw [List.length_cons, List.length_cons]; omega
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _

theorem mem_shapes {bs : List LeafBlock} {x : Nat × Nat} : x ∈ ProverAsm.Model.Bus.Leaves.shapes bs ↔ ∃ b ∈ bs, 4 ≤ b.kappa ∧ (b.kappa, b.rows) = x := by
  unfold ProverAsm.Model.Bus.Leaves.shapes
  rw [mem_dedupAdj, List.mem_mergeSort, List.mem_map]
  simp only [List.mem_filter, decide_eq_true_eq, and_assoc]

theorem shapes_length (bs : List LeafBlock) : (ProverAsm.Model.Bus.Leaves.shapes bs).length ≤ bs.length := by
  unfold ProverAsm.Model.Bus.Leaves.shapes
  refine (dedupAdj_length _).trans ?_
  rw [List.length_mergeSort, List.length_map]
  exact List.length_filter_le _ _

/-- The tasks of shapes of at most `2 ^ 30` rows. -/
theorem tasks_length_le : ∀ (shs : List (Nat × Nat)) (gs : List (List LeafBlock)), (∀ sh ∈ shs, 4 ≤ sh.1 ∧ sh.1 ≤ 30) → (tasks shs gs).length ≤ shs.length * 2 ^ 30
  | [], _, _ => by simp [tasks]
  | _ :: _, [], _ => by simp [tasks]
  | sh :: shs, g :: gs, h => by
    have h1 := tasks_length_le shs gs fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h2, h3⟩ := h sh List.mem_cons_self
    obtain ⟨ρ, e, -, h4⟩ := ProverAsm.Model.Bus.Leaves.taskRows_pow g.length sh.1 h2
    have h5 : stepsOf sh.1 (taskRows g.length sh.1) ≤ 2 ^ 30 := by
      rw [e, stepsOf, ProverAsm.Model.Bus.Leaves.div_ceil_pow _ _ h4]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [tasks_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul, runs, List.length_map, List.length_range]
    omega

theorem tasks_pos {sh : Nat × Nat} {shs : List (Nat × Nat)} {g : List LeafBlock} {gs : List (List LeafBlock)} (h : 4 ≤ sh.1) : 0 < (tasks (sh :: shs) (g :: gs)).length := by
  obtain ⟨ρ, e, -, h4⟩ := ProverAsm.Model.Bus.Leaves.taskRows_pow g.length sh.1 h
  have h5 : 0 < stepsOf sh.1 (taskRows g.length sh.1) := by
    rw [e, stepsOf, ProverAsm.Model.Bus.Leaves.div_ceil_pow _ _ h4]
    exact Nat.two_pow_pos _
  rw [tasks_cons, List.length_append, runs, List.length_map, List.length_range]
  omega

/-! ## The sides' blocks -/

section
variable {a : BalanceArgs} {s : BusState}

theorem mem_leafBlocks {sides : List ProverAsm.Model.Bus.Leaves.Side} {n : Nat} {b : LeafBlock} (h : b ∈ ProverAsm.Model.Bus.Leaves.leafBlocks sides n) : ∃ sd ∈ sides, ∃ x ∈ sd.1, b.kappa = x.kappa := by
  unfold ProverAsm.Model.Bus.Leaves.leafBlocks at h
  obtain ⟨⟨sd, i⟩, h1, h2⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨x, j⟩, h3, rfl⟩ := List.mem_map.mp h2
  exact ⟨sd, List.fst_mem_of_mem_zipIdx h1, x, List.fst_mem_of_mem_zipIdx h3, rfl⟩

theorem leafBlocks_mem {sides : List ProverAsm.Model.Bus.Leaves.Side} {n : Nat} {sd : ProverAsm.Model.Bus.Leaves.Side} {x : ProverAsm.Model.Bus.Leaves.Block} (h : sd ∈ sides) (hx : x ∈ sd.1) :
    ∃ b ∈ ProverAsm.Model.Bus.Leaves.leafBlocks sides n, b.kappa = x.kappa := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact ⟨_, List.mem_flatMap.mpr ⟨(sides[i], i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), List.mem_map.mpr ⟨(sides[i].1[j], j), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), rfl⟩⟩, rfl⟩

/-- The sides of the model are those of the layout. -/
theorem mem_sidesM {sd : ProverAsm.Model.Bus.Leaves.Side} (h : sd ∈ sidesM a s) : ∃ bs ∈ [(sidesOf a.L).1, (sidesOf a.L).2.1, (sidesOf a.L).2.2], sd.1 = bs.map ProverAsm.Model.Bus.Leaves.ofBalanceBlock := by
  have h' : sd.1 ∈ (sidesM a s).map (·.1) := List.mem_map_of_mem h
  have e : (sidesM a s).map (·.1) = [(push a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock, (pull a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock, (count a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock] := rfl
  rw [e] at h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with h' | h' | h'
  · exact ⟨_, List.mem_cons_self, h'⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h'⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h'⟩

theorem lbs_kappa (hb : LayoutBounded a.L) {b : LeafBlock} (h : b ∈ lbsOf a s) : b.kappa ≤ 30 := by
  obtain ⟨sd, h1, x, h2, e⟩ := mem_leafBlocks h
  obtain ⟨bs, h3, h4⟩ := mem_sidesM h1
  rw [h4] at h2
  obtain ⟨y, h5, rfl⟩ := List.mem_map.mp h2
  rw [e]
  exact (sides_small hb bs h3).1 y h5

theorem lbs_length (hb : LayoutBounded a.L) : (lbsOf a s).length ≤ 201 := by
  have hs := sides_small hb
  have h1 := (hs _ List.mem_cons_self).2
  have h2 := (hs _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
  have h3 := (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
  have e : ∀ (sides : List ProverAsm.Model.Bus.Leaves.Side) (n : Nat), (ProverAsm.Model.Bus.Leaves.leafBlocks sides n).length = (sides.map fun sd ↦ sd.1.length).sum := fun sides n ↦ by
    unfold ProverAsm.Model.Bus.Leaves.leafBlocks
    rw [List.length_flatMap]
    have : (sides.zipIdx.map fun sd ↦ (sd.1.1.zipIdx.map fun bb ↦ ProverAsm.Model.Bus.Leaves.leafBlock n sd.2 (sd.1.2.1.offsets.getD bb.2 0) sd.1.2.2.1 sd.1.2.2.2 bb.1).length) = (sides.zipIdx.map (·.1)).map fun sd ↦ sd.1.length := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp
    rw [this, List.zipIdx_map_fst]
  rw [lbsOf, e]
  have e' : ((sidesM a s).map fun sd ↦ sd.1.length) = [((push a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock).length, ((pull a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock).length, ((count a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock).length] := rfl
  rw [e']
  simp only [List.length_map, List.sum_cons, List.sum_nil]
  have k1 : (push a).length ≤ 67 := h1
  have k2 : (pull a).length ≤ 67 := h2
  have k3 : (count a).length ≤ 67 := h3
  omega

/-! ## The shapes and the groups -/

theorem shapesM_kappa (hb : LayoutBounded a.L) : ∀ sh ∈ shapesM a s, 4 ≤ sh.1 ∧ sh.1 ≤ 30 := fun sh h ↦ by
  obtain ⟨b, h1, h2, rfl⟩ := mem_shapes.mp h
  exact ⟨h2, lbs_kappa hb h1⟩

theorem groupsM_length : (groupsM a s).length = (shapesM a s).length := List.length_map _

/-- **The closure of the tasks' iterator does not panic.** -/
theorem groups_fine : ¬ Bad (shapesM a s) (groupsM a s) := by
  rintro (⟨sh, h1, h2⟩ | h)
  · obtain ⟨b, -, h3, rfl⟩ := mem_shapes.mp h1
    exact absurd h2 (Nat.not_lt.mpr h3)
  · obtain ⟨sh, h1, h2⟩ := List.mem_map.mp h
    obtain ⟨b, h3, -, h4⟩ := mem_shapes.mp h1
    have h5 := ProverAsm.Model.Bus.Leaves.mem_sortedOf.mpr ⟨h3, h4⟩
    rw [ProverAsm.Model.Bus.Leaves.group_eq] at h2
    split at h2
    · rename_i h6
      rw [h6] at h5
      cases h5
    · cases h2

/-- The Keccak table has a flush that pushes. -/
theorem keccak_pushes : (tables[5]'(by decide)).flushes.push ≠ [] ∧ 4 ≤ tableLogFloors[5]'(by decide) := by decide +kernel

/-- **There is a shape**: the Keccak table has at least sixteen rows, and it pushes. -/
theorem shapesM_pos (h : HonestBus a.L a.colsA) : 0 < (shapesM a s).length := by
  obtain ⟨prog, input, t, W, hW, hL, -⟩ := h
  obtain ⟨⟨logMemory, hl⟩, -⟩ := ProverAsm.Model.Bus.Leaves.witness_build hW
  obtain ⟨hlen, -, hh, hB, -⟩ := ProverAsm.Model.Layout.buildLayout_some hl
  rw [← hL] at hh hB
  have h6 : tables.length = 6 := rfl
  have h6' : tableLogFloors.length = 6 := rfl
  have hH : a.L.tableLogHeights.length = 6 := by rw [hh, List.length_zipWith, hlen, h6, h6']; rfl
  have hk : 4 ≤ a.L.tableLogHeights[5] := by
    simp only [hh, List.getElem_zipWith]
    exact Nat.le_trans keccak_pushes.2 (Nat.le_max_right _ _)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ keccak_pushes.1
  have h0 : (⟨a.L.tableLogHeights[5], W.rows[5]'(by omega), c, (tables[5]'(by decide)).opcode⟩ : BusBlock) ∈ a.L.push := by
    have e : a.L.push = (busBlocks a.L.tableLogHeights W.rows).1 := by rw [hB]
    rw [e]
    refine List.mem_flatMap.mpr ⟨(tables[5]'(by decide), a.L.tableLogHeights[5], W.rows[5]'(by omega)), ?_, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    have hi : 5 < (tables.zip (a.L.tableLogHeights.zip W.rows)).length := by rw [List.length_zip, List.length_zip, hH, hlen, h6]; decide
    have := List.getElem_mem hi
    rwa [List.getElem_zip, List.getElem_zip] at this
  have h1 : (push a).map ProverAsm.Model.Bus.Leaves.ofBalanceBlock ∈ (sidesM a s).map (·.1) := List.mem_cons_self
  obtain ⟨sd, h2, h3⟩ := List.mem_map.mp h1
  have h4 : tableBlock ⟨a.L.tableLogHeights[5], W.rows[5]'(by omega), c, (tables[5]'(by decide)).opcode⟩ ∈ push a := List.mem_append_right _ (List.mem_map_of_mem h0)
  have h5 := List.mem_map_of_mem (f := ProverAsm.Model.Bus.Leaves.ofBalanceBlock) h4
  rw [← h3] at h5
  obtain ⟨b, h6, h7⟩ := leafBlocks_mem (n := a.cols.length) h2 h5
  exact List.length_pos_of_mem (mem_shapes.mpr ⟨b, h6, by rw [h7]; exact hk, rfl⟩)

/-! ## The tasks -/

theorem tasksM_small (hb : LayoutBounded a.L) : (tasksM a s).length < 2 ^ 40 := by
  have h1 := tasks_length_le (shapesM a s) (groupsM a s) (shapesM_kappa hb)
  have h2 : (shapesM a s).length ≤ 201 := (shapes_length _).trans (lbs_length hb)
  have h3 := Nat.mul_le_mul_right (2 ^ 30) h2
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h3) (by decide)

theorem tasksM_pos (h : HonestBus a.L a.colsA) : 0 < (tasksM a s).length := by
  have h1 := shapesM_pos (s := s) h
  have h2 : ∀ sh ∈ shapesM a s, 4 ≤ sh.1 := fun sh h ↦ by
    obtain ⟨b, -, h3, rfl⟩ := mem_shapes.mp h
    exact h3
  have h3 := groupsM_length (a := a) (s := s)
  unfold tasksM
  generalize groupsM a s = gs at h3 ⊢
  generalize shapesM a s = shs at h1 h2 h3 ⊢
  match shs, gs, h1, h3 with
  | _ :: _, _ :: _, _, _ => exact tasks_pos (h2 _ List.mem_cons_self)
  | _ :: _, [], _, h3 => cases h3

theorem rest_start (sp gp : BitVec 64) : (⟨sp, gp, 0, none⟩ : TasksIt).rest (shapesM a s) (groupsM a s) = tasksM a s := by
  simp [TasksIt.rest, tasksM]

end

#guard_axioms shapesM_pos
#guard_axioms tasksM_small
#guard_axioms groups_fine

end

end ProverAsm.Bus.X64.Balance.CutState
