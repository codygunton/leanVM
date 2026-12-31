module

public import ProverAsm.Model.OrchA.BusFollows.Side
public import ProverAsm.Model.OrchA.BusFollows.Gkr
public import Common.Log2Ceil
public meta import Spec.Verifier.Layout
public import ProverAsm.Model.Layout.Stack
import ProverAsm.Model.Layout.LayoutOf

/-!
# The bus's sizes

Each side's leaves stack to `2^D` entries, `D` the push side's depth (`size_specLeaves`): the pull
side's blocks fill the push side's (each table pulls as often as it pushes, `flushCountsOK`) and
the count side's less (a table has no more count columns than pushes). So the Rust's pull layout
has the push side's depth (`mu_pull`), as `check_bus_shape` asserts.
-/

namespace ProverAsm.Model.OrchA.BusFollows

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Bus.Leaves (total kOf)

@[expose] public section

/-! ## The stack's total -/

theorem stackOffsets_snd (ks : List Nat) : (stackOffsets ks).2 = log2Ceil (total ks) := by
  change log2Ceil ((((List.range ks.length).mergeSort (Bus.Leaves.stackLe fun i ↦ ks.getD i 0)).foldl
    (Bus.Leaves.placeStep fun i ↦ 2 ^ kOf ks i) (List.replicate ks.length 0, 0)).2) = _
  rw [Bus.Leaves.mergeSort_range_stackLe, Bus.Leaves.placeFold_snd, zero_add]
  congr 1
  rw [← Bus.Leaves.pre_length]
  unfold Bus.Leaves.pre
  rw [List.take_of_length_le (Bus.Leaves.length_blockOrder ks).le]
  rfl

theorem le_two_pow_log2Ceil (n : Nat) : n ≤ 2 ^ log2Ceil n := by
  rw [LeanVM.log2Ceil_eq_clog]; exact Nat.le_pow_clog (by omega) n

/-- A stack of blocks of `2^k` entries fills `2^D` when they fit. -/
theorem size_stackA (ks : List Nat) (tab : Nat → Array E) (D : Nat)
    (hsz : ∀ b < ks.length, (tab b).size = 2 ^ kOf ks b) (hD : total ks ≤ 2 ^ D) :
    (stackA ks tab D).size = 2 ^ D := by
  unfold stackA
  dsimp only
  have hb : ((blockOrder ks).foldl (fun acc b ↦ acc ++ tab b) #[]).size = total ks := by
    rw [Bus.Leaves.size_foldl_append, ← Bus.Leaves.pre_length]
    unfold Bus.Leaves.pre
    rw [← Bus.Leaves.length_blockOrder, List.take_length]
    simp only [Array.size_empty, Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro b hb
    exact hsz b (Bus.Leaves.blockOrder_lt ks hb)
  rw [Array.size_append, Array.size_replicate, hb]
  omega

/-! ## The sides' totals -/

/-- Each table pulls as often as it pushes, and has no more count columns than pushes. -/
def flushCountsOK : Bool :=
  tables.all fun t ↦ t.flushes.pull.length == t.flushes.push.length &&
    decide (t.countColumns.length ≤ t.flushes.push.length)

private theorem all_zip_map {α β : Type} (f : α → β) (g : α × β → Bool) :
    ∀ l : List α, (l.zip (l.map f)).all g = l.all fun a ↦ g (a, f a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, List.all_cons, all_zip_map f g l]

theorem flushCountsOK_true : flushCountsOK = true := by
  -- the count columns' names are read by `simp` (`countColumnsRs_eq`), the rest by the kernel
  have hc : tables.map (fun t ↦ t.countColumns.length) =
      ProverAsm.Model.Layout.countColumnsRs.map List.length := by
    rw [ProverAsm.Model.Layout.countColumnsRs_eq, List.map_map]; rfl
  have h : (tables.zip (ProverAsm.Model.Layout.countColumnsRs.map List.length)).all (fun p ↦
      p.1.flushes.pull.length == p.1.flushes.push.length &&
        decide (p.2 ≤ p.1.flushes.push.length)) = true := by decide +kernel
  rw [← hc, all_zip_map] at h
  exact h

theorem total_append (a b : List Nat) : total (a ++ b) = total a + total b := by
  simp [total]

theorem sum_flatMap_side (rows : List (Table × Nat × Nat)) (side : Table → List (List Form)) :
    (((rows.flatMap fun p ↦ (side p.1).map fun c ↦ (⟨p.2.1, p.2.2, c, p.1.opcode⟩ : BusBlock)).map
      fun b ↦ 2 ^ b.logRows).sum) = (rows.map fun p ↦ (side p.1).length * 2 ^ p.2.1).sum := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    simp [List.flatMap_cons, ih, List.sum_append, Function.comp_def, List.map_const', List.sum_replicate]

theorem total_sideLogs (fw : List Nat) (bs : List BusBlock) :
    total (sideLogs fw bs) = total fw + (bs.map fun b ↦ 2 ^ b.logRows).sum := by
  unfold sideLogs
  rw [total_append]
  simp [total, Function.comp_def]

/-- The pull side's blocks fill the push side's. -/
theorem total_pull (fw hs rs : List Nat) :
    total (sideLogs fw (busBlocks hs rs).2.1) = total (sideLogs fw (busBlocks hs rs).1) := by
  rw [total_sideLogs, total_sideLogs]
  congr 1
  unfold busBlocks
  dsimp only
  rw [sum_flatMap_side _ (·.flushes.pull), sum_flatMap_side _ (·.flushes.push)]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hT := flushCountsOK_true
  unfold flushCountsOK at hT
  rw [List.all_eq_true] at hT
  have := hT p.1 (List.of_mem_zip hp).1
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1]

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

/-- The count side's blocks fit in the push side's. -/
theorem total_count_le (fw hs rs : List Nat) :
    total (sideLogs [] (busBlocks hs rs).2.2) ≤ total (sideLogs fw (busBlocks hs rs).1) := by
  rw [total_sideLogs, total_sideLogs]
  have hc : ((busBlocks hs rs).2.2.map fun b ↦ 2 ^ b.logRows).sum =
      ((List.zip tables (List.zip hs rs)).map fun p ↦ p.1.countColumns.length * 2 ^ p.2.1).sum := by
    unfold busBlocks
    dsimp only
    induction (List.zip tables (List.zip hs rs)) with
    | nil => rfl
    | cons p rows ih =>
      simp [List.flatMap_cons, ih, List.sum_append, Function.comp_def, List.map_const', List.sum_replicate]
  rw [hc]
  unfold busBlocks
  dsimp only
  rw [sum_flatMap_side _ (·.flushes.push)]
  simp only [total, List.map_nil, List.sum_nil, zero_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine sum_map_le _ _ _ fun p hp ↦ ?_
  have hT := flushCountsOK_true
  unfold flushCountsOK at hT
  rw [List.all_eq_true] at hT
  have := hT p.1 (List.of_mem_zip hp).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact Nat.mul_le_mul_right _ this.2

/-! ## The bus model's layouts -/

theorem kappas_side (lm lb : Nat) (bs : List BusBlock) :
    (Bus.Balance.frameworkPush lm lb ++ bs.map Bus.Balance.tableBlock).map (·.kappa) = sideLogs [0, lm, lb] bs ∧
    (Bus.Balance.frameworkPull lm lb ++ bs.map Bus.Balance.tableBlock).map (·.kappa) = sideLogs [0, lm, lb] bs ∧
    (bs.map Bus.Balance.tableBlock).map (·.kappa) = sideLogs [] bs := by
  simp [Bus.Balance.frameworkPush, Bus.Balance.frameworkPull, Bus.Balance.bytecodeBlock, Bus.Balance.Block.full,
    Bus.Balance.tableBlock, sideLogs, Function.comp_def]

theorem busLayout_depth (fw : List Nat) (bs : List BusBlock) :
    (busLayout fw bs).depth = log2Ceil (total (sideLogs fw bs)) := by
  rw [← stackOffsets_snd]; rfl

/-! ## The leaves' sizes -/

theorem size_pushTabA (L : Layout) (cols : Array (Array K)) (pows : Array E) (β : E) (w : List E) :
    ∀ b < (sideLogs [0, L.logMemory, L.logBytecode] L.push).length,
      (pushTabA cols L pows β w b).size = 2 ^ kOf (sideLogs [0, L.logMemory, L.logBytecode] L.push) b
  | 0, _ => by simp [pushTabA, stateTabA, sideLogs]
  | 1, _ => by simp [pushTabA, memTabA, sideLogs]
  | 2, _ => by simp [pushTabA, bcTabA, sideLogs]
  | b + 3, h => by
    have hb : b < L.push.length := by simp [sideLogs] at h; omega
    simp [pushTabA, tableTabA, sideLogs, List.getD_eq_getElem?_getD, hb]

theorem size_pullTabA (L : Layout) (cols : Array (Array K)) (pows : Array E) (β : E) (w : List E) :
    ∀ b < (sideLogs [0, L.logMemory, L.logBytecode] L.pull).length,
      (pullTabA cols L pows β w b).size = 2 ^ kOf (sideLogs [0, L.logMemory, L.logBytecode] L.pull) b
  | 0, _ => by simp [pullTabA, stateTabA, sideLogs]
  | 1, _ => by simp [pullTabA, memTabA, sideLogs]
  | 2, _ => by simp [pullTabA, bcTabA, sideLogs]
  | b + 3, h => by
    have hb : b < L.pull.length := by simp [sideLogs] at h; omega
    simp [pullTabA, tableTabA, sideLogs, List.getD_eq_getElem?_getD, hb]

theorem size_countTabA (L : Layout) (cols : Array (Array K)) :
    ∀ b < (sideLogs [] L.count).length,
      (countTabA cols L b).size = 2 ^ kOf (sideLogs [] L.count) b := by
  intro b h
  have hb : b < L.count.length := by simpa [sideLogs] using h
  simp [countTabA, tableTabA, sideLogs, List.getD_eq_getElem?_getD, hb]

/-- **The leaves' sizes**: each side's leaves fill `2^D`, `D` the push side's depth, for a layout
whose table blocks are `busBlocks`'. -/
theorem size_specLeaves (L : Layout) (hB : ∃ hs rs, busBlocks hs rs = (L.push, L.pull, L.count))
    (cols : Array (Array K)) (w : List E) (β : E) :
    (Bus.Balance.specLeaves L cols w β).1.size = 2 ^ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth ∧
    (Bus.Balance.specLeaves L cols w β).2.1.size = 2 ^ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth ∧
    (Bus.Balance.specLeaves L cols w β).2.2.size = 2 ^ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth := by
  obtain ⟨hs, rs, h⟩ := hB
  have hpush : L.push = (busBlocks hs rs).1 := by rw [h]
  have hpull : L.pull = (busBlocks hs rs).2.1 := by rw [h]
  have hcount : L.count = (busBlocks hs rs).2.2 := by rw [h]
  have hD : total (sideLogs [0, L.logMemory, L.logBytecode] L.push) ≤
      2 ^ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth := by
    rw [busLayout_depth]; exact le_two_pow_log2Ceil _
  unfold Bus.Balance.specLeaves
  refine ⟨size_stackA _ _ _ (size_pushTabA L cols _ _ _) hD,
    size_stackA _ _ _ (size_pullTabA L cols _ _ _) ?_, size_stackA _ _ _ (size_countTabA L cols) ?_⟩
  · rw [hpull, total_pull, ← hpush]; exact hD
  · rw [hcount]; refine le_trans (total_count_le [0, L.logMemory, L.logBytecode] hs rs) ?_
    rw [← hpush]; exact hD

/-! ## The selectors -/

theorem selBits_eq (sel n : Nat) : Bus.Balance.selBits sel n = selectorPoint sel n := by
  unfold Bus.Balance.selBits selectorPoint
  simp only [Nat.and_one_is_mod, eOfNat]

theorem length_tables_busLayout (fw : List Nat) (bs : List BusBlock) :
    (busLayout fw bs).tables.length = bs.length := by
  have := ProverAsm.Model.Layout.length_stackOffsets (fw ++ bs.map (·.logRows))
  simp [busLayout, this]

/-- **A table block's selector**: the verifier's `eqAbove` of the block's placement is the Rust's
`eq_hi` at the block's offset, on a point of `mu` coordinates. -/
theorem eqAbove_tables (fw : List Nat) (bs : List BusBlock) (point : List E) (k : Nat)
    (hk : k < bs.length) :
    ((busLayout fw bs).tables.map (·.eqAbove point)).getD k 0 =
      eqEval (Bus.Balance.selBits ((stackOffsets (sideLogs fw bs)).1.getD (fw.length + k) 0 >>>
        bs[k].logRows) (point.length - bs[k].logRows)) (point.drop bs[k].logRows) := by
  have hl := ProverAsm.Model.Layout.length_stackOffsets (fw ++ bs.map (·.logRows))
  have hi : fw.length + k < (stackOffsets (fw ++ bs.map (·.logRows))).1.length := by simp [hl, hk]
  rw [selBits_eq]
  simp only [busLayout, sideLogs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop,
    List.getElem?_zipWith, List.getElem?_eq_getElem hi]
  simp [hk, Placement.eqAbove]

end

end ProverAsm.Model.OrchA.BusFollows
